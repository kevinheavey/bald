import MachoReadBytes
import MachoLinkBaldFile

/-! The records that only objects have. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun
open Stub (field unsigned)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]

open bald_macho_types

structure RelocOf (l : List Std.U8) (r : RelocationInfo) : Prop where
  r_address : r.r_address.bv.toNat = num l 0 4
  r_info : r.r_info.val = num l 4 4

/-- **What the proofs about the reader of objects assume of rustc and `bytemuck`.** -/
structure Pods (σ : Type) [Foreign σ] [Calls σ] : Prop extends Reads σ where
  dysymtab : Pod σ DysymtabCommand.Insts.BytemuckPodPod 80 fun l t => t.indirectsymoff.val = num l 56 4 ∧ t.nindirectsyms.val = num l 60 4
  reloc : Pod σ RelocationInfo.Insts.BytemuckPodPod 8 RelocOf
  build : Pod σ BuildVersionCommand.Insts.BytemuckPodPod 24 fun l c => c.platform.val = num l 8 4 ∧ c.minos.val = num l 12 4
  wide : Pod σ U64.Insts.BytemuckPodPod 8 fun l x => x.val = num l 0 8

end MachoInput
