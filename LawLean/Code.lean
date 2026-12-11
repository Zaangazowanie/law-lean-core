import LawLean.Text
/-!
# A code of law: provisions and the references between them

A `Code` is a list of provisions (sections, schedules, and chapters as headings). Each provision knows the
subsections it has (`paths`, e.g. `key!"1.c"` for (1)(c)) and the references it makes. A reference
*resolves* when it names a provision that exists and is not repealed, and, if it names a subsection, that
subsection exists too.

The checks are plain `Bool` functions so that `decide` can run them in the kernel; the `_iff` lemmas say
what they mean in words a reader can check.
-/

namespace LawLean

/-- A reference made by a provision: from its subsection `fromPath` to subsection `path` of `to`
(`path = 0` means the provision as a whole). `pos` is where the quoted words `raw` start in the
provision's text, so the reference can be checked against the words themselves. -/
structure Ref where
  fromPath : Key
  to : Key
  path : Key
  pos : Nat
  raw : Text
  deriving Repr, DecidableEq

inductive Kind where
  | preamble | chapter | section | schedule
  deriving Repr, DecidableEq

structure Provision where
  key : Key
  kind : Kind
  chapter : Nat
  paths : List Key
  refs : List Ref
  repealed : Bool
  text : Text
  deriving Repr

structure Code where
  provisions : List Provision

namespace Code

def find? (c : Code) (k : Key) : Option Provision := c.provisions.find? (fun p => Nat.beq p.key k)

def has (c : Code) (k : Key) : Bool := c.provisions.any (fun p => Nat.beq p.key k)

/-- `r` points at something that exists in `c`, and is still in force. -/
def resolves (c : Code) (r : Ref) : Bool :=
  match c.find? r.to with
  | some p => !p.repealed && (Nat.beq r.path 0 || p.paths.contains r.path)
  | none => false

/-- The words a reference quotes really are in the provision's text at the place recorded. -/
def quoted (p : Provision) (r : Ref) : Bool := p.text.has r.pos r.raw

/-- Every reference of provision `p` resolves and is quoted from its text. -/
def provisionOk (c : Code) (p : Provision) : Bool := p.refs.all (fun r => c.resolves r && quoted p r)

def allOk (c : Code) : Bool := c.provisions.all (c.provisionOk ·)

/-- No two provisions share a name. -/
def keysUnique (c : Code) : Bool :=
  let ks := c.provisions.map (·.key)
  ks.eraseDups.length == ks.length

/-- How many references the code makes. -/
def refCount (c : Code) : Nat := c.provisions.foldl (fun n p => n + p.refs.length) 0

theorem resolves_iff (c : Code) (r : Ref) :
    c.resolves r = true ↔ ∃ p, c.find? r.to = some p ∧ p.repealed = false ∧ (r.path = 0 ∨ r.path ∈ p.paths) := by
  unfold resolves
  constructor
  · intro h
    split at h
    · rename_i p hp
      refine ⟨p, hp, ?_, ?_⟩
      · simp_all
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq] at h
        rcases h.2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (List.contains_iff_mem.mp h2)
    · cases h
  · rintro ⟨p, hp, hr, hpath⟩
    rw [hp]
    simp only [hr, Bool.not_false, Bool.true_and, Bool.or_eq_true, Nat.beq_eq]
    rcases hpath with h | h
    · exact Or.inl h
    · exact Or.inr (List.contains_iff_mem.mpr h)

/-- If the whole code checks, every single reference in it resolves. -/
theorem allOk_resolves {c : Code} (h : c.allOk = true) {p : Provision} (hp : p ∈ c.provisions)
    {r : Ref} (hr : r ∈ p.refs) : c.resolves r = true := by
  unfold allOk at h
  have h1 := List.all_eq_true.mp h p hp
  unfold provisionOk at h1
  have h2 := List.all_eq_true.mp h1 r hr
  simp only [Bool.and_eq_true] at h2
  exact h2.1

end Code
end LawLean
