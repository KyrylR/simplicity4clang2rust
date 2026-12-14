import AdmissionC
import SimplicityCore.Verification.TrackedBitMachine

/-! Compare the final coverage decisions given corresponding execution histories. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM simplicity_core
open SimplicityCore.Verification.Admission SimplicityCore.Verification.Codec

namespace ReferenceC.Resources

private theorem contains (required flags : Nat) :
    required = required &&& flags ↔ ∀ i, required.testBit i → flags.testBit i := by
  constructor
  · intro eq i bit
    rw [eq, Nat.testBit_and, Bool.and_eq_true] at bit
    exact bit.2
  · intro allBits
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases h : required.testBit i
    · rfl
    · rw [allBits i h]
      rfl

/-- C stores execution and left/right visits at bits 4–6. Rust uses bits 0–2.
The other flags, including the tail-call bit, may differ. -/
def SameVisits (flags mask : Nat) : Prop :=
  flags.testBit 4 = mask.testBit 0 ∧ flags.testBit 5 = mask.testBit 1 ∧
  flags.testBit 6 = mask.testBit 2

theorem hidden_covered (flags : Nat) : covered true false 255 flags := by
  change 0 = 0 &&& flags
  simp

private theorem required_flags (isCase : Prop) [Decidable isCase] (flags : Nat) :
    covered false (decide isCase) 255 flags ↔
      flags.testBit 4 ∧ (isCase → flags.testBit 5 ∧ flags.testBit 6) := by
  by_cases h : isCase
  · rw [decide_eq_true h]
    change (2^4 ||| 2^5 ||| 2^6) = (2^4 ||| 2^5 ||| 2^6) &&& flags ↔ _
    simp only [contains, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    simp [or_imp, forall_and, h, and_assoc]
  · rw [decide_eq_false h]
    change 2^4 = 2^4 &&& flags ↔ _
    simp only [contains, Nat.testBit_two_pow, decide_eq_true_eq]
    simp [h]

theorem covered_eq (isCase : Prop) [Decidable isCase] {flags mask : Nat}
    (visits : SameVisits flags mask) :
    covered false (decide isCase) 255 flags ↔ Simplicity.Admission.covered isCase mask := by
  rw [required_flags, visits.1, visits.2.1, visits.2.2]
  rfl

/-- Project out hidden siblings before indexing C flags by the Rust node number. -/
theorem rust_coverage_eq (nodes : Slice node.Node) (n : Std.Usize) (mask : Bytes)
    (flags : Nat → Nat) (room : n.val ≤ nodes.length) (length : n.val ≤ mask.length)
    (visits : ∀ i < n.val, SameVisits (flags i) (mask.val[i]?.getD 0#u8).val) :
    admission.check_coverage nodes n mask = ok (.Ok ()) ↔
      ∀ i < n.val, covered false (decide ((nodes.val[i]?).map node.Node.op = some node.OP_CASE))
        255 (flags i) := by
  rw [check_coverage_refines]
  simp only [Coverage, room, length, true_and, Simplicity.Admission.CheckAll]
  exact forall_congr' fun i => forall_congr' fun h => (covered_eq _ (visits i h)).symm

/-- One node's calls in reverse order. Returns and non-branching visits use none. -/
def recorded : List (Option Bool) → Nat
  | [] => 0
  | event :: tail => mark (recorded tail) event

theorem recorded_bits (events : List (Option Bool)) :
    ((recorded events).testBit 4 ↔ events ≠ []) ∧
    ((recorded events).testBit 5 ↔ some false ∈ events) ∧
    ((recorded events).testBit 6 ↔ some true ∈ events) := by
  induction events with
  | nil => decide
  | cons visit tail ih =>
    rcases visit with _ | (_ | _) <;>
      simp only [recorded, mark, Nat.testBit_or, Bool.or_eq_true, ih.1, ih.2.1, ih.2.2,
        show (16 : Nat) = 2^4 from rfl, show (32 : Nat) = 2^5 from rfl,
        show (64 : Nat) = 2^6 from rfl, Nat.testBit_two_pow] <;> simp

open SimplicityCore.Verification.BitMachine (Reports Events)

/-- These are the observable events, independent of the packing of the two masks.
Extra returns do not matter. C also marks assertion branches, which neither check requires. -/
def Correspond (isCase : Prop) (events : List (Option Bool)) (e : Nat → Prop) : Prop :=
  (events ≠ [] ↔ e 0) ∧ (isCase → (some false ∈ events ↔ e 1) ∧ (some true ∈ events ↔ e 2))

theorem trace_coverage_eq {before after : Bytes} {e : Events} (report : Reports before after e)
    (zero : ∀ i (hi : i < before.length), before.val[i] = 0#u8)
    (nodes : Slice node.Node) (n : Std.Usize) (calls : Nat → List (Option Bool))
    (room : n.val ≤ nodes.length) (length : n.val ≤ before.length)
    (same : ∀ i < n.val, Correspond ((nodes.val[i]?).map node.Node.op = some node.OP_CASE)
      (calls i) (e i)) :
    admission.check_coverage nodes n after = ok (.Ok ()) ↔
      ∀ i < n.val, covered false (decide ((nodes.val[i]?).map node.Node.op = some node.OP_CASE))
        255 (recorded (calls i)) := by
  rw [SimplicityCore.Verification.BitMachine.check_coverage_on_trace report zero room length]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  obtain ⟨visit, sides⟩ := same i hi
  obtain ⟨active, left, right⟩ := recorded_bits (calls i)
  rw [required_flags, active, left, right, visit]
  exact and_congr_right fun _ => forall_congr' fun h =>
    and_congr (sides h).1.symm (sides h).2.symm

end ReferenceC.Resources
