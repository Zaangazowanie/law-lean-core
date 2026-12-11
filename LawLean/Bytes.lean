import LawLean.Text
/-!
# What the arithmetic does to the bytes

`Text.has` and `Text.splice` work on numbers. This file proves they mean what they say on the bytes:
`has_digits` (the words really are at that place) and `splice_digits` (a splice keeps what came
before, puts the new words in, and keeps what came after the cut). It also adds `findFrom`/`contains`
(search for words anywhere) and `wf` (no stray bits beyond the stated length).

`digits` reads a text back as a list of byte values, first byte first.
From bw-lean (Botswana), merged into the shared core.
-/

namespace LawLean

/-- The first `n` bytes of a number, first byte first. -/
def dec : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, c => c % 256 :: dec n (c / 256)

@[simp] theorem dec_length : ∀ n c, (dec n c).length = n
  | 0, _ => rfl
  | n + 1, c => by simp [dec, dec_length n]

theorem dec_append : ∀ m n c, dec (m + n) c = dec m c ++ dec n (c / 256 ^ m)
  | 0, n, c => by simp [dec]
  | m + 1, n, c => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [dec, List.cons_append]
    rw [dec_append m n (c / 256), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ m) 256]

/-- Bytes beyond position `n` do not change the first `n`. -/
theorem dec_add_mul : ∀ n c d, dec n (c + 256 ^ n * d) = dec n c
  | 0, _, _ => rfl
  | n + 1, c, d => by
    have e : c + 256 ^ (n + 1) * d = c + 256 * (256 ^ n * d) := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mul_assoc]
    have h1 : (c + 256 * (256 ^ n * d)) % 256 = c % 256 := by omega
    have h2 : (c + 256 * (256 ^ n * d)) / 256 = c / 256 + 256 ^ n * d := by omega
    rw [e]; simp only [dec]; rw [h1, h2, dec_add_mul n]

theorem dec_mod (n c : Nat) : dec n (c % 256 ^ n) = dec n c := by
  have h := dec_add_mul n (c % 256 ^ n) (c / 256 ^ n)
  rw [Nat.mod_add_div] at h
  exact h.symm

namespace Text

/-- The bytes as numbers, first byte first. -/
def digits (t : Text) : List Nat := dec t.len t.code

/-- Canonical: nothing beyond the stated length. -/
def wf (t : Text) : Bool := Nat.blt t.code (256 ^ t.len)

theorem slice_digits {t : Text} {i n : Nat} (h : i + n ≤ t.len) :
    (t.slice i n).digits = (t.digits.drop i).take n := by
  obtain ⟨k, hk⟩ : ∃ k, t.len = i + (n + k) := ⟨t.len - (i + n), by omega⟩
  simp only [slice, digits, dec_mod]
  rw [hk, dec_append, dec_append n k]
  simp

/-- `has` means what it says: exactly those bytes, at that place. -/
theorem has_digits {t w : Text} {i : Nat} (h : t.has i w = true) :
    (t.digits.drop i).take w.len = w.digits := by
  have hs := has_sound h
  simp only [has, Bool.and_eq_true] at h
  rw [← slice_digits (Nat.le_of_ble_eq_true h.1), hs]

/-- `splice` keeps the bytes before `i`, inserts `w`, and keeps the bytes after the cut. -/
theorem splice_digits {t w : Text} {i n : Nat} (h : i + n ≤ t.len) (hw : w.code < 256 ^ w.len) :
    (t.splice i n w).digits = t.digits.take i ++ w.digits ++ t.digits.drop (i + n) := by
  obtain ⟨k, hk⟩ : ∃ k, t.len = i + (n + k) := ⟨t.len - (i + n), by omega⟩
  have hP : 0 < 256 ^ i := Nat.pow_pos (by decide)
  have hQ : 0 < 256 ^ w.len := Nat.pow_pos (by decide)
  have hA : t.code % 256 ^ i < 256 ^ i := Nat.mod_lt _ hP
  have hlen : t.len - n + w.len = i + (w.len + k) := by omega
  have hcode : t.code % 256 ^ i + w.code * 256 ^ i + t.code / 256 ^ (i + n) * 256 ^ (i + w.len)
      = t.code % 256 ^ i + 256 ^ i * (w.code + 256 ^ w.len * (t.code / 256 ^ (i + n))) := by
    generalize t.code / 256 ^ (i + n) = R
    rw [Nat.pow_add 256 i w.len, Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm w.code, Nat.mul_comm R,
      Nat.mul_assoc]
  have e1 : dec i (t.code % 256 ^ i + 256 ^ i * (w.code + 256 ^ w.len * (t.code / 256 ^ (i + n))))
      = dec i t.code := by rw [dec_add_mul, dec_mod]
  have e2 : (t.code % 256 ^ i + 256 ^ i * (w.code + 256 ^ w.len * (t.code / 256 ^ (i + n)))) / 256 ^ i
      = w.code + 256 ^ w.len * (t.code / 256 ^ (i + n)) := by
    rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hA, Nat.zero_add]
  have e3 : dec w.len (w.code + 256 ^ w.len * (t.code / 256 ^ (i + n))) = dec w.len w.code := by
    rw [dec_add_mul]
  have e4 : (w.code + 256 ^ w.len * (t.code / 256 ^ (i + n))) / 256 ^ w.len = t.code / 256 ^ (i + n) := by
    rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hw, Nat.zero_add]
  have lhs : (t.splice i n w).digits = dec i t.code ++ (dec w.len w.code ++ dec k (t.code / 256 ^ (i + n))) := by
    simp only [splice, digits]
    rw [hlen, hcode, dec_append, e1, e2, dec_append, e3, e4]
  have rhs : t.digits = dec i t.code ++ (dec n (t.code / 256 ^ i) ++ dec k (t.code / 256 ^ (i + n))) := by
    simp only [digits]
    rw [hk, dec_append, dec_append n k, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [lhs, rhs]
  have l1 : (dec i t.code).length = i := dec_length _ _
  have l2 : (dec n (t.code / 256 ^ i)).length = n := dec_length _ _
  have d : (dec i t.code ++ (dec n (t.code / 256 ^ i) ++ dec k (t.code / 256 ^ (i + n)))).drop (i + n)
      = dec k (t.code / 256 ^ (i + n)) := by
    rw [← List.append_assoc]; exact List.drop_left' (by simp [l1, l2])
  rw [List.take_left' l1, d]
  simp [digits]

/-- The first position at or after `i` where `w` occurs, looking at most `fuel` positions. -/
def findFrom (t w : Text) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i => if t.has i w then some i else findFrom t w fuel (i + 1)

/-- Does `t` contain `w` anywhere? -/
def contains (t w : Text) : Bool := (findFrom t w (t.len + 1) 0).isSome

end Text
end LawLean
