import ReferenceC
import SimplicityCore.Spec.Jets.Core

open Simplicity
open Simplicity.CoreJet (ofBit)

namespace ReferenceC

theorem verify_eq (b : Bool) : verify b = CoreJet.eval .verify (ofBit b) := by
  cases b <;> rfl

inductive Op where
  | eq | le | lt | min | max | add | subtract | divMod

def Op.target (w : WordWidth) : Op → Ty
  | .eq | .le | .lt => .word 0
  | .min | .max => w.bit.word
  | .add | .subtract => w.bit.tagged
  | .divMod => w.bit.pair

def Op.jet (w : WordWidth) : (op : Op) → WordJet w.bit .binary (op.target w)
  | .eq => .eq w.bit
  | .le => .le w
  | .lt => .lt w
  | .min => .min w
  | .max => .max w
  | .add => .add w
  | .subtract => .subtract w
  | .divMod => .divMod w

/-- Interpret the values passed to writeBit and simplicity_writeN in their frame order. -/
def result (w : WordWidth) (x y : w.bit.Vec) : (op : Op) → (op.target w).Sem
  | .eq => ofBit (equal x y)
  | .le => ofBit (le x y)
  | .lt => ofBit (lt x y)
  | .min => w.bit.write (minimum x y)
  | .max => w.bit.write (maximum x y)
  | .add => (ofBit (add x y).1, w.bit.write (add x y).2)
  | .subtract => (ofBit (subtract x y).1, w.bit.write (subtract x y).2)
  | .divMod => (w.bit.write (divMod x y).1, w.bit.write (divMod x y).2)

theorem scalar_eq (w : WordWidth) (op : Op) (x y : w.bit.Vec) :
    (op.jet w).eval false (x, y, 0, 0) = result w x y op := by
  cases op
  case add =>
    have bound := y.isLt
    have carry : (2 ^ w.bit.bits ≤ x.toNat + y.toNat) ↔
        2 ^ w.bit.bits - 1 - y.toNat < x.toNat := by omega
    simp [Op.jet, result, WordJet.eval, WordJet.sum, add, carry]
  case subtract =>
    simp [Op.jet, result, WordJet.eval, WordJet.difference, subtract]
    rfl
  case divMod =>
    by_cases h : y.toNat = 0 <;> simp [Op.jet, result, WordJet.eval, WordJet.limbs, divMod, h]
  all_goals rfl

/-- C execution at the frame boundary. The result also records rejection by verify. -/
inductive Execution : {A B : Ty} → CoreJet A B → A.Sem → Option B.Sem → Prop where
  | check (b : Bool) : Execution .verify (ofBit b) (verify b)
  | bit (x y : BitWidth.w1.Vec) :
      Execution (.scalar (.eq .w1)) (BitWidth.w1.write x, BitWidth.w1.write y) (some (ofBit (equal x y)))
  | binary (w : WordWidth) (op : Op) (x y : w.bit.Vec) :
      Execution (.scalar (op.jet w)) (w.bit.write x, w.bit.write y) (some (result w x y op))

private theorem read_write (w : BitWidth) (x : w.Vec) : w.read (w.write x) = x :=
  (Ty.wordEquiv w.exp).right_inv x

theorem Execution.eval_eq {A B : Ty} {j : CoreJet A B} {a : A.Sem} {b : Option B.Sem}
    (run : Execution j a b) : j.eval a = b := by
  cases run with
  | check bit => exact (verify_eq bit).symm
  | bit x y =>
    simp only [CoreJet.eval, Inputs.unpack, read_write]
    rfl
  | binary w op x y =>
    simp only [CoreJet.eval, Inputs.unpack, read_write, scalar_eq]

end ReferenceC
