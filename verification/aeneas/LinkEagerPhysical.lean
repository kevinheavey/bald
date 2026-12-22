import LinkEagerCorrect
import LinkEagerImage

/-! Join the physical binding decisions to the name table and the
whole-section writers without numbering a flattened definition list.
The bounds are on the native file, symbol, name and shard tables. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
namespace LinkReference.Batch
open Defining
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}
    {l : Layout} {out : ByteArray} {flags : InputRow → Std.U32} {strict : Bool}

theorem selected_eager (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) (plain : strict → ∀ k, OrdinaryName j k) :
    EagerImage strict d n ns flags (Eager.selector strict mode r) r j l out := by
  have pick : correct (Eager.selector strict mode r) j l := Eager.correct mode ready image host files plain
  have queries := Eager.compatible mode l ready image.2.resolved host.inMemory files plain
  have scan := scanned_for ready image host (data.partition ready host.inMemory)
    (data.registered ready host.inMemory) pick queries
  have fixed := Eager.stable mode l ready image.2.resolved host.inMemory files plain
  have targets := (scan.gathered ready host data).targets ready host.inMemory data checked fits fixed
  have sizes := targets.sizes ready image host.inMemory files plain
  exact (sizes.shared ready image host.inMemory files).eager ready image host.inMemory files (fun _ => rfl)

theorem link_selected (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ (FitsFiles j → ∀ d n ns flags, NameTable d n ns r j →
      LengthsChecked d flags r j → FitsShards d r j →
      EagerImage false d n ns flags (Eager.selector false mode r) r j (layout j) out) := by
  obtain ⟨j,ready,image⟩ := linked ok
  exact ⟨j,ready,fun files _ _ _ _ data checked fits =>
    selected_eager mode ready image host data checked fits files (by simp)⟩

theorem audit_selected (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : auditImage j out = .ok l) (host : InCore r)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) :
    EagerImage false d n ns flags (Eager.selector false mode r) r j l out :=
  selected_eager mode ready ((auditImage_iff ..).mp ok).2 host data checked fits files (by simp)

theorem stripped_selected (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (ok : Stripped.audit j out = .ok l) (host : InCore r)
    (data : NameTable d n ns r j) (checked : LengthsChecked d flags r j)
    (fits : FitsShards d r j) (files : FitsFiles j) :
    EagerImage false d n ns flags (Eager.selector false mode r) r j l out :=
  selected_eager mode ready ((Stripped.audit_iff ..).mp ok).2 host data checked fits files (by simp)

end LinkReference.Batch
