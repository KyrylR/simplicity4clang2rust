import ReferenceC
import SimplicityCore.Spec.SHA256

open Simplicity

namespace ReferenceC

private theorem choose (x y z : BitVec 32) : Ch x y z = SHA256.ch x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Ch, SHA256.ch, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_not, decide_eq_true hi]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem majority (x y z : BitVec 32) : Maj x y z = SHA256.maj x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Maj, SHA256.maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem round_eq (s : Hash256) (ki wi : BitVec 32) :
    round s ki wi = SHA256.round s ki wi := by
  cases s
  simp only [round, SHA256.round, choose, majority, BitVec.add_assoc]
  rfl

private theorem extend_eq (ws : List (BitVec 32)) :
    extend ws = SHA256.scheduleStep ws := by
  simp only [extend, SHA256.scheduleStep, BitVec.add_assoc]
  rw [BitVec.add_comm (ws.getD (ws.length - 16) _)]
  simp only [BitVec.add_assoc]
  rfl

theorem expand_eq (n : Nat) (ws : List (BitVec 32)) :
    expand n ws = SHA256.expandScheduleAux n ws := by
  induction n with
  | zero => rfl
  | succ n ih => rw [expand, ih, extend_eq, SHA256.expandScheduleAux]

/-- Agreement for every midstate and every complete 512-bit block. -/
theorem compress_eq (s : Hash256) (ws : List (BitVec 32)) (h : ws.length = 16) :
    compress s ws = SHA256.compress s ws := by
  rw [SHA256.compress_eq_schedule_fold s ws h, compress, expand_eq]
  have rounds : round = SHA256.round := funext fun a => funext fun b => funext (round_eq a b)
  rw [rounds]
  rfl

theorem block_eq (iv l r : Hash256) : block iv l r = SHA256.compress2x32 iv l r :=
  compress_eq iv _ rfl

end ReferenceC
