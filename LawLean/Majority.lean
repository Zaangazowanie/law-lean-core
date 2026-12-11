/-!
# Majorities

A threshold is a fraction of the members of a house ("at least 75 per cent of its members") or a count of
votes out of a fixed number ("at least six provinces" of nine). `needed t n` is the smallest number of
supporting votes that meets `t` in a house of `n` members, rounding up, because a fraction of a member
cannot vote.
-/

namespace LawLean

/-- At least `num / den` of the members. -/
structure Threshold where
  num : Nat
  den : Nat
  deriving Repr, DecidableEq

namespace Threshold

/-- Smallest number of votes `v` with `v / n ≥ num / den`, i.e. `v * den ≥ num * n`. -/
def needed (t : Threshold) (n : Nat) : Nat := (t.num * n + t.den - 1) / t.den

/-- `v` votes in a house of `n` meet the threshold. -/
def met (t : Threshold) (n v : Nat) : Bool := Nat.ble (t.num * n) (v * t.den)

/-- `a` is at least as demanding as `b`: whenever `a` is met, so is `b`. -/
def atLeast (a b : Threshold) : Bool := Nat.ble (b.num * a.den) (a.num * b.den)

def majority : Threshold := ⟨1, 2⟩
def twoThirds : Threshold := ⟨2, 3⟩
def sixtyPercent : Threshold := ⟨60, 100⟩
def seventyFivePercent : Threshold := ⟨75, 100⟩

theorem met_of_atLeast {a b : Threshold} (hab : a.atLeast b = true) (ha : 0 < a.den) (_hb : 0 < b.den)
    {n v : Nat} (h : a.met n v = true) : b.met n v = true := by
  simp only [met, atLeast, Nat.ble_eq] at *
  -- b.num * n * a.den ≤ a.num * b.den * n ≤ v * a.den * b.den
  have h1 : b.num * n * a.den ≤ v * b.den * a.den := by
    calc b.num * n * a.den = (b.num * a.den) * n := Nat.mul_right_comm _ _ _
      _ ≤ (a.num * b.den) * n := Nat.mul_le_mul_right n hab
      _ = (a.num * n) * b.den := Nat.mul_right_comm _ _ _
      _ ≤ (v * a.den) * b.den := Nat.mul_le_mul_right _ h
      _ = v * b.den * a.den := Nat.mul_right_comm _ _ _
  exact Nat.le_of_mul_le_mul_right h1 ha

end Threshold
end LawLean
