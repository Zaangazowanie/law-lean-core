import LawLean.Bytes
import LawLean.History
/-!
# A provision through time: "as at" any day

`History.lean` records what each amending Act changed. This file holds the words themselves through
time: the text as at a starting day (`since`), a list of dated edits, and today's text. `ok` replays the
edits and checks they lead exactly to today's text; `asAt d` is the text on day `d`; `says d i w` is a
dated quotation ("on day `d` these words stood at byte `i`").

An edit is attributed to its `Source`: an amending Act, or a publisher's revision of the consolidation
(typesetting and editorial changes no Act made). Keeping the two apart is part of the point.
From bw-lean (Botswana), merged into the shared core.
-/

namespace LawLean

inductive Source where
  /-- An amending Act, by short title. -/
  | act (title : String)
  /-- The consolidation differs and no Act explains it (a revision, typesetting or printing change). -/
  | revision (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- What one dated edit does to a provision: bring it into being, change words in place, or repeal it. -/
inductive DOp where
  | create (new : Text)
  | splice (pos : Nat) (old new : Text)
  | repeal
  deriving Repr, DecidableEq, Inhabited

structure DatedEdit where
  source : Source
  day : Day
  op : DOp
  deriving Repr, Inhabited

/-- Apply one edit. The outer `none` means it does not fit the text it was given. -/
def DOp.run : DOp → Option Text → Option (Option Text)
  | .create new, none => bif new.wf then some (some new) else none
  | .splice i old new, some t => bif t.has i old && new.wf then some (some (t.splice i old.len new)) else none
  | .repeal, some _ => some none
  | _, _ => none

/-- An accepted splice really does replace `old` by `new` and touches nothing else. -/
theorem DOp.run_splice {i : Nat} {old new t u : Text} (h : (DOp.splice i old new).run (some t) = some (some u)) :
    (t.digits.drop i).take old.len = old.digits ∧
    u.digits = t.digits.take i ++ new.digits ++ t.digits.drop (i + old.len) := by
  cases hb : (t.has i old && new.wf) with
  | false => simp [DOp.run, hb] at h
  | true =>
    simp only [DOp.run, hb, Bool.cond_true, Option.some.injEq] at h
    rw [Bool.and_eq_true] at hb
    subst h
    refine ⟨Text.has_digits hb.1, Text.splice_digits ?_ (Nat.blt_eq.mp hb.2)⟩
    have h1 := hb.1
    simp only [Text.has, Bool.and_eq_true] at h1
    exact Nat.le_of_ble_eq_true h1.1

/-- Run dated edits in order; each must be dated no earlier than the one before. -/
def dreplay : List DatedEdit → Day → Option Text → Option (Option Text)
  | [], _, t => some t
  | e :: es, d, t =>
    bif Nat.ble d e.day then (match e.op.run t with | some u => dreplay es e.day u | none => none) else none

def sameOpt : Option Text → Option Text → Bool
  | none, none => true
  | some a, some b => a.same b
  | _, _ => false

theorem sameOpt_eq {a b : Option Text} (h : sameOpt a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameOpt]
  exact Text.same_eq h

structure Versioned where
  key : Key
  /-- How it is cited: "89", "51A", "First Schedule". -/
  label : String
  heading : String
  chapter : String
  /-- The day the earliest text held here was in force (0 = commencement). Before it, unknown. -/
  since : Day := 0
  adopted : Option Text
  edits : List DatedEdit
  today : Option Text
  refs : List Key := []

namespace Versioned

/-- Starting text + every edit = today's text. -/
def ok (p : Versioned) : Bool :=
  match dreplay p.edits 0 p.adopted with
  | some t => sameOpt t p.today
  | none => false

theorem ok_sound {p : Versioned} (h : p.ok = true) : dreplay p.edits 0 p.adopted = some p.today := by
  unfold ok at h
  split at h
  · rename_i t ht; rw [ht, sameOpt_eq h]
  · cases h

def upTo (p : Versioned) (d : Day) : List DatedEdit := p.edits.filter (fun e => Nat.ble e.day d)

/-- The words at the end of day `d`; `none` if the provision did not exist. -/
def asAt (p : Versioned) (d : Day) : Option Text := (dreplay (p.upTo d) 0 p.adopted).getD none

theorem asAt_settled {p : Versioned} {d : Day} (h : p.ok = true) (hd : ∀ e ∈ p.edits, e.day ≤ d) :
    p.asAt d = p.today := by
  have : p.upTo d = p.edits := by
    unfold upTo; rw [List.filter_eq_self]; intro e he; exact Nat.ble_eq_true_of_le (hd e he)
  unfold asAt; rw [this, ok_sound h]; rfl

theorem asAt_untouched {p : Versioned} {d : Day} (hd : ∀ e ∈ p.edits, d < e.day) : p.asAt d = p.adopted := by
  have : p.upTo d = [] := by
    unfold upTo; rw [List.filter_eq_nil_iff]
    intro e he hb; exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_lt (hd e he))
  unfold asAt; rw [this]; rfl

def inForce (p : Versioned) (d : Day) : Bool := (p.asAt d).isSome
def known (p : Versioned) (d : Day) : Bool := Nat.ble p.since d

/-- On day `d` the provision had the words `w` at byte `i`. -/
def says (p : Versioned) (d : Day) (i : Nat) (w : Text) : Bool :=
  p.known d && match p.asAt d with
    | some t => t.has i w
    | none => false

end Versioned

/-- Every reference of every provision in force on day `d` lands on a provision in force that day. -/
def refsResolveOn (ps : List Versioned) (d : Day) : Bool :=
  ps.all (fun p => !p.inForce d || p.refs.all (fun k => ps.any (fun q => Nat.beq q.key k && q.inForce d)))

def keysDistinct : List Key → Bool
  | [] => true
  | x :: xs => !xs.any (Nat.beq x) && keysDistinct xs

end LawLean
