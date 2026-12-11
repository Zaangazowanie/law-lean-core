/-!
# Majorities

A threshold is a share of the members of a house: "at least 75 per cent of its members", "at least two
thirds", or "a majority", which means *more than* half. `needed t n` is the smallest number of votes that
meets `t` in a house of `n` members, since a fraction of a member cannot vote.
-/

namespace LawLean

/-- At least `num / den` of the members, or more than that if `strict`. -/
structure Threshold where
  num : Nat
  den : Nat
  strict : Bool := false
  deriving Repr, DecidableEq

namespace Threshold

/-- `v` votes in favour, in a house of `n` members, meet the threshold. -/
def met (t : Threshold) (n v : Nat) : Bool :=
  if t.strict then Nat.blt (t.num * n) (v * t.den) else Nat.ble (t.num * n) (v * t.den)

/-- The smallest number of votes that meets the threshold. -/
def needed (t : Threshold) (n : Nat) : Nat :=
  if t.strict then t.num * n / t.den + 1 else (t.num * n + t.den - 1) / t.den

/-- `a` asks for at least as large a share as `b`. -/
def atLeast (a b : Threshold) : Bool :=
  Nat.blt (b.num * a.den) (a.num * b.den) ||
    (Nat.beq (b.num * a.den) (a.num * b.den) && (a.strict || !b.strict))

/-- More than half. -/
def majority : Threshold := ⟨1, 2, true⟩
def twoThirds : Threshold := ⟨2, 3, false⟩
def sixtyPercent : Threshold := ⟨60, 100, false⟩
def seventyFivePercent : Threshold := ⟨75, 100, false⟩

/-- `needed` is the least number that works, checked for every house size up to `size`. -/
def neededIsLeast (t : Threshold) (size : Nat) : Bool :=
  (List.range (size + 1)).all fun n => t.met n (t.needed n) && (t.needed n == 0 || !t.met n (t.needed n - 1))

end Threshold
end LawLean
