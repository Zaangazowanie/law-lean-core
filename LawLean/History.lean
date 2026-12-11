import LawLean.Code
/-!
# Amendments and the passage of time

Days are numbers written yyyymmdd (4 February 1997 is `19970204`), so comparing days is comparing numbers.

An `Amendment` is an Act of Parliament with its dates and the changes it makes. A `Change` names the
provision it touches and how. Where we hold the exact words, a change also carries `Edit`s: "at byte `pos`,
the words `old` become `new`". `replay` runs edits in order and fails if any edit does not find the words it
claims to replace, so a successful replay proves the amending Act fits the text it amends.
-/

namespace LawLean

abbrev Day := Nat

def Day.valid (d : Day) : Bool :=
  let m := d / 100 % 100
  let dd := d % 100
  Nat.ble 1 m && Nat.ble m 12 && Nat.ble 1 dd && Nat.ble dd 31 && Nat.ble 18000000 d

/-- One exact edit to the words of a provision. -/
structure Edit where
  pos : Nat
  old : Text
  new : Text
  deriving Repr, DecidableEq

def Edit.run (e : Edit) (t : Text) : Option Text :=
  if t.has e.pos e.old then some (t.splice e.pos e.old.len e.new) else none

def replay : List Edit → Text → Option Text
  | [], t => some t
  | e :: es, t => match e.run t with
    | some u => replay es u
    | none => none

/-- A replay that ends in the expected text, checked by fast kernel arithmetic. -/
def replaysTo (es : List Edit) (before after : Text) : Bool :=
  match replay es before with
  | some t => t.same after
  | none => false

theorem replaysTo_sound {es : List Edit} {before after : Text} (h : replaysTo es before after = true) :
    replay es before = some after := by
  unfold replaysTo at h
  split at h
  · rename_i t ht; rw [ht, Text.same_eq h]
  · cases h

inductive Op where
  | amend | substitute | insert | repeal | add | delete | renumber
  deriving Repr, DecidableEq

structure Change where
  /-- the provision changed -/
  target : Key
  op : Op
  /-- the section of the amending Act that makes the change -/
  actSection : Nat
  /-- the exact words, where we hold them -/
  edits : List Edit := []
  deriving Repr

structure Amendment where
  /-- 1 for the First Amendment Act, and so on -/
  n : Nat
  actNo : Nat
  year : Nat
  assent : Day
  /-- the day it took effect (for a split commencement, the day the main part took effect);
  `none` while we have not found the proclamation that fixed it -/
  commenced : Option Day
  changes : List Change
  deriving Repr

namespace Amendment
def touches (a : Amendment) (k : Key) : Bool := a.changes.any (fun c => Nat.beq c.target k)
def inForce (a : Amendment) (d : Day) : Bool :=
  match a.commenced with
  | some c => Nat.ble c d
  | none => false
end Amendment

/-- The amendments that touch provision `k`, oldest first (as listed). -/
def historyOf (as : List Amendment) (k : Key) : List Amendment := as.filter (·.touches k)

/-- No amendment touches `k`: its words today are its words on every day since the start. -/
def untouched (as : List Amendment) (k : Key) : Bool := (historyOf as k).isEmpty

/-- Amendments are numbered 1, 2, 3, ... in the order listed. -/
def numbered : List Amendment → Nat → Bool
  | [], _ => true
  | a :: as, n => Nat.beq a.n n && numbered as (n + 1)

/-- Every change names a provision that exists in `c` (or once existed: `gone`). -/
def targetsExist (c : Code) (gone : List Key) (as : List Amendment) : Bool :=
  as.all (fun a => a.changes.all (fun ch => c.has ch.target || gone.contains ch.target))

end LawLean
