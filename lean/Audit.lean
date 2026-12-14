import Lean
import Resources
import RustAgreement
import RustExecution
import RustAdmission
import Coverage
import TypeAgreement
import Roots
import Word
import RustMachine
import RustWitness
import WireAgreement

open Lean

/-- Check every declaration and its transitive axiom dependencies. -/
private def audit (modules : List Name) : CoreM Unit := do
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut declarations := 0
  let mut theorems := 0

  for modName in modules do
    let some i := env.getModuleIdx? modName | throwError "missing module {modName}"
    for declName in env.header.moduleData[i.toNat]!.constNames do
      let some ci := env.find? declName | throwError "missing declaration {declName}"
      if ci.isAxiom then throwError "local axiom {declName}"
      if ci matches .opaqueInfo _ then throwError "opaque declaration {declName}"
      if ci.isUnsafe then throwError "unsafe declaration {declName}"
      declarations := declarations + 1
      if ci matches .thmInfo _ then theorems := theorems + 1

      for ax in ← collectAxioms declName do
        unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
          throwError "{declName} uses {ax}"
        unless seen.contains ax do seen := seen.push ax

  IO.println s!"Checked {declarations} declarations including {theorems} theorems across {modules.length} modules."
  IO.println s!"Axioms used {seen}."

#eval audit [`BoundedC, `Bounds, `Resources, `ReferenceC, `Compression,
  `WireC, `WireBits, `WireNatural, `WireAgreement,
  `WitnessC, `Witness, `RustWitness, `Commitments, `Jets, `RustAgreement, `RustExecution,
  `AdmissionC, `AdmissionRules, `AdmissionRows, `RustAdmission, `Coverage,
  `TypeC, `TypeAgreement, `RootsC, `Word, `Roots, `MachineC, `Machine, `Workspace, `RustMachine]
