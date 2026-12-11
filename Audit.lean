import Lean
import LawLean

/-! `lake env lean Audit.lean` fails if any theorem in LawLean depends on an axiom other than Lean's
three standard ones (so: no `sorry`, no `native_decide`, no added axioms). Country repos can copy this
with their own prefix. -/

open Lean in
def auditRun (prefixes : List Name) : Elab.Command.CommandElabM Unit := do
  let env : Environment ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (name, ci) in env.constants.toList do
    let some mod := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[mod.toNat]!
    unless prefixes.any (·.isPrefixOf modName) do continue
    unless ci matches .thmInfo _ do continue
    if name.isInternal then continue
    n := n + 1
    for a in ← Elab.Command.liftCoreM (collectAxioms name) do
      unless ok.contains a do bad := bad.push (name, a)
  if bad.isEmpty then logInfo m!"audit ok: {n} theorems, standard axioms only"
  else throwError m!"audit failed: {bad.toList}"

open Lean Elab Command in
elab "#audit" : command => auditRun [`LawLean]

#audit
