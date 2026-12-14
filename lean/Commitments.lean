import Compression
import SimplicityCore.Spec.MerkleRoot

open Simplicity

namespace ReferenceC

/-- The constructor selected by a C tag. Assertions use the hidden sibling's commitment. -/
def constructor (tag : Tag) (l r : Hash256) : Hash256 :=
  match tag with
  | .COMP => Merkle.cmrComp l r
  | .PAIR => Merkle.cmrPair l r
  | .CASE | .ASSERTL | .ASSERTR => Merkle.cmrCase l r
  | .DISCONNECT => Merkle.cmrDisconnect l
  | .INJL => Merkle.cmrInjl l
  | .INJR => Merkle.cmrInjr l
  | .TAKE => Merkle.cmrTake l
  | .DROP => Merkle.cmrDrop l
  | .IDEN => Merkle.cmrIden
  | .UNIT => Merkle.cmrUnit
  | .WITNESS => Merkle.cmrWitness

theorem node_eq (tag : Tag) (l r : Hash256) : node tag l r = constructor tag l r := by
  cases tag <;> simp only [node, block_eq, constructor, Merkle.cmrComp, Merkle.cmrCase,
    Merkle.cmrPair, Merkle.cmrDisconnect, Merkle.cmrInjl, Merkle.cmrInjr, Merkle.cmrTake,
    Merkle.cmrDrop, SHA256.compressHalf]
  -- Compare block inputs directly, without evaluating the compressor on symbolic digests.
  all_goals generalize SHA256.compress2x32 = hash
  all_goals rfl

variable {J : Ty → Ty → Type}

/-- Structural composition of the lifted C operation on a typed tree.
The caller supplies jet and word roots. There is no FAIL tag in the C dispatch. -/
def fold (jr : Merkle.JetRoot J) (word : (n : Nat) → BitVec (2 ^ n) → Hash256) :
    {A B : Ty} → Term J A B → Option Hash256
  | _, _, .iden => some (node .IDEN .zero .zero)
  | _, _, .unit => some (node .UNIT .zero .zero)
  | _, _, .witness _ => some (node .WITNESS .zero .zero)
  | _, _, .comp s t => do return node .COMP (← fold jr word s) (← fold jr word t)
  | _, _, .pair s t => do return node .PAIR (← fold jr word s) (← fold jr word t)
  | _, _, .case s t => do return node .CASE (← fold jr word s) (← fold jr word t)
  | _, _, .assertl s r => (fun l => node .ASSERTL l r) <$> fold jr word s
  | _, _, .assertr l t => node .ASSERTR l <$> fold jr word t
  | _, _, .injl t => (fun l => node .INJL l .zero) <$> fold jr word t
  | _, _, .injr t => (fun l => node .INJR l .zero) <$> fold jr word t
  | _, _, .take t => (fun l => node .TAKE l .zero) <$> fold jr word t
  | _, _, .drop t => (fun l => node .DROP l .zero) <$> fold jr word t
  | _, _, .disconnect s _ => (fun l => node .DISCONNECT l .zero) <$> fold jr word s
  | _, _, .word n w => some (word n w)
  | _, _, .jet j => some (jr.cmr j)
  | _, _, .fail _ _ => none

/-- Exactly the committed part must have C tags. The delegated child is never hashed. -/
def supported : {A B : Ty} → Term J A B → Prop
  | _, _, .comp s t | _, _, .pair s t | _, _, .case s t => supported s ∧ supported t
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t
  | _, _, .assertl t _ | _, _, .assertr _ t | _, _, .disconnect t _ => supported t
  | _, _, .fail _ _ => False
  | _, _, .iden | _, _, .unit | _, _, .witness _ | _, _, .word _ _ | _, _, .jet _ => True

theorem fold_eq (jr : Merkle.JetRoot J) {A B : Ty} (t : Term J A B) (ok : supported t) :
    fold jr Merkle.wordCmr t = some (Merkle.cmr jr t) := by
  induction t <;> simp_all [supported, fold, Merkle.cmr, node_eq, constructor]

end ReferenceC
