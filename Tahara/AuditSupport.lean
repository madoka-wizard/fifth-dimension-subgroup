import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Tahara

/-- Fail compilation if a declaration uses an axiom outside Lean's standard
classical foundations. `Lean.collectAxioms` follows transitive dependencies. -/
def assertStandardAxioms (names : Array Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    for axiomName in (← Lean.collectAxioms name) do
      unless allowed.contains axiomName do
        Lean.throwError "Unexpected axiom {axiomName} in {name}"

end Tahara
