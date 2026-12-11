import LawLean.Versioned
/-!
# Mutation testing: does the replay check have teeth?

Each dated edit is spoiled in several ways (shifted by a byte, a byte of the old or new words changed,
the old words lengthened, or the edit dropped altogether) and every spoiled history must fail `ok`.
Leanvidhan (India) reports the same kind of count; bw-lean (Botswana) proves `killed ps = (n, n)`.
-/

namespace LawLean

def Text.bump (t : Text) : Text := ⟨t.len, t.code ^^^ 1⟩

def DOp.mutants : DOp → List DOp
  | .create new => [.create new.bump, .create ⟨new.len + 1, new.code + 256 ^ new.len * 32⟩]
  | .splice i old new => [.splice (i + 1) old new, .splice i old.bump new, .splice i old new.bump,
                          .splice i ⟨old.len + 1, old.code⟩ new]
  | .repeal => [.create Text.empty]

def Versioned.mutants (p : Versioned) : List Versioned :=
  (List.range p.edits.length).flatMap fun k =>
    let e := p.edits[k]!
    { p with edits := p.edits.eraseIdx k } ::
      (e.op.mutants.map fun o => { p with edits := p.edits.set k { e with op := o } })

/-- (spoiled histories rejected, spoiled histories in total). -/
def killed (ps : List Versioned) : Nat × Nat :=
  let ms := ps.flatMap Versioned.mutants
  (ms.countP (fun m => !m.ok), ms.length)

end LawLean
