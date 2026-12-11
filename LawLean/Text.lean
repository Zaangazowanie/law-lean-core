import Lean
/-!
# Words of the law as numbers

A text is stored as its length in bytes and one natural number holding all its UTF-8 bytes
(byte `i` is the digit of `256 ^ i`). Lean's kernel does arithmetic on large numbers natively, so asking
"does this section contain these exact words at this place?" or "do these two texts agree?" is a few
divisions, and a proof by `decide` stays fast even for a whole schedule.

`law!"..."` turns a string literal into a `Text` while Lean reads the file, so the words stay readable in
the source. `key!"s36"` does the same for the short names of provisions and subsections.

The idea of packing the words into one number comes from Leanvidhan (Kuber, Apache-2.0); this code is our own.
-/

namespace LawLean

structure Text where
  /-- length in bytes -/
  len : Nat
  /-- the bytes, byte `i` being the digit of `256 ^ i` -/
  code : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Text

def empty : Text := ⟨0, 0⟩

/-- The `k` bytes that start at byte `i`. -/
def slice (t : Text) (i k : Nat) : Text := ⟨k, (t.code / 256 ^ i) % 256 ^ k⟩

/-- `t` has the words `w` starting at byte `i`. -/
def has (t : Text) (i : Nat) (w : Text) : Bool :=
  Nat.ble (i + w.len) t.len && Nat.beq ((t.code / 256 ^ i) % 256 ^ w.len) w.code

/-- Replace the `k` bytes at `i` by `w`. -/
def splice (t : Text) (i k : Nat) (w : Text) : Text :=
  ⟨t.len - k + w.len, t.code % 256 ^ i + w.code * 256 ^ i + (t.code / 256 ^ (i + k)) * 256 ^ (i + w.len)⟩

def append (a b : Text) : Text := ⟨a.len + b.len, a.code + b.code * 256 ^ a.len⟩

/-- Fast equality for the kernel. -/
def same (a b : Text) : Bool := Nat.beq a.len b.len && Nat.beq a.code b.code

theorem same_eq {a b : Text} (h : a.same b = true) : a = b := by
  cases a; cases b
  simp only [same, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1; subst h2; rfl

/-- If `has` says the words are there, the slice at that place is exactly those words. -/
theorem has_sound {t w : Text} {i : Nat} (h : t.has i w = true) : t.slice i w.len = w := by
  cases w with
  | mk len code =>
    simp only [has, Bool.and_eq_true, Nat.beq_eq] at h
    simp only [slice, h.2]

/-- The bytes of a text, first byte first. -/
def bytes (t : Text) : List UInt8 :=
  (List.range t.len).map fun i => ((t.code / 256 ^ i) % 256).toUInt8

def toString (t : Text) : String :=
  match String.fromUTF8? (ByteArray.mk t.bytes.toArray) with
  | some s => s
  | none => "<not UTF-8>"

instance : ToString Text := ⟨Text.toString⟩

/-- Encode a string: `(length in bytes, code)`. -/
def encode (s : String) : Nat × Nat :=
  let bs := s.toUTF8.toList
  (bs.length, bs.foldr (fun b acc => acc * 256 + b.toNat) 0)

def ofString (s : String) : Text := let (n, c) := encode s; ⟨n, c⟩

end Text

/-- A provision, subsection or chapter name packed into a number: `key!"s36"`, `key!"1.c"`. -/
abbrev Key := Nat

def Key.ofString (s : String) : Key := (Text.encode s).2
def Key.toString (k : Key) : String :=
  -- the length is not stored in a key; read bytes until the number runs out
  let rec go (n : Nat) (fuel : Nat) (acc : List UInt8) : List UInt8 :=
    match fuel with
    | 0 => acc.reverse
    | fuel + 1 => if n == 0 then acc.reverse else go (n / 256) fuel ((n % 256).toUInt8 :: acc)
  match String.fromUTF8? (ByteArray.mk (go k 64 []).toArray) with
  | some s => s
  | none => "?"

open Lean Elab Term Meta in
/-- `law!"words"` is the `Text` of those words, computed while the file is read. -/
elab:max "law!" s:str : term => do
  let (n, c) := Text.encode s.getString
  return mkApp2 (mkConst ``Text.mk) (mkRawNatLit n) (mkRawNatLit c)

open Lean Elab Term Meta in
/-- `key!"s36"` is the number for that name, computed while the file is read. -/
elab:max "key!" s:str : term => do
  return mkRawNatLit (Text.encode s.getString).2

end LawLean
