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

namespace LawLean
namespace Threshold

/-- `needed` meets the threshold, in a house of any size (not just up to a bound). -/
theorem needed_met (t : Threshold) (n : Nat) (h : 0 < t.den) : t.met n (t.needed n) = true := by
  unfold met needed
  cases t.strict
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply Nat.ble_eq_true_of_le
    have := Nat.div_add_mod (t.num * n + t.den - 1) t.den
    have := Nat.mod_lt (t.num * n + t.den - 1) h
    rw [Nat.mul_comm (_ / _)] at *
    have := Nat.lt_mul_div_succ (t.num * n + t.den - 1) h
    omega
  · simp only [↓reduceIte]
    apply Nat.blt_eq.mpr
    have := Nat.lt_mul_div_succ (t.num * n) h
    rw [Nat.mul_comm]; exact this

/-- Nothing smaller than `needed` meets the threshold, in a house of any size. -/
theorem needed_least (t : Threshold) (n v : Nat) (h : 0 < t.den) (hv : v < t.needed n) :
    t.met n v = false := by
  unfold met needed at *
  cases t.strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at *
    apply Bool.eq_false_iff.mpr; intro hm
    have hle := Nat.le_of_ble_eq_true hm
    have : (t.num * n + t.den - 1) / t.den < v + 1 := by
      apply (Nat.div_lt_iff_lt_mul h).mpr
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  · simp only [↓reduceIte] at *
    apply Bool.eq_false_iff.mpr; intro hm
    have hlt := Nat.blt_eq.mp hm
    have : v ≤ t.num * n / t.den := by omega
    have := (Nat.le_div_iff_mul_le h).mp this
    omega

end Threshold

/-- What it takes to change a provision: a threshold in the house, a minimum gap between votes, and
whether the electors must approve it in a referendum (Botswana s 89(3)–(4); South Africa s 74 has none). -/
structure Requirement where
  threshold : Threshold
  monthsBetweenVotes : Nat := 0
  referendum : Bool := false
  deriving Repr, DecidableEq

/-- `a` asks at least as much as `b` on every count. -/
def Requirement.atLeast (a b : Requirement) : Bool :=
  a.threshold.atLeast b.threshold && Nat.ble b.monthsBetweenVotes a.monthsBetweenVotes && (a.referendum || !b.referendum)

end LawLean
