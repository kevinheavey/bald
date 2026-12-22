import LinkArchiveDirectRows
import LinkWorkerScheduled

/-! Use the direct table for all extraction requests. The state array
has exactly as many slots as there are definitions, even when that
count is zero. The same selected files supply the unkeyed image. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
open Archive Archive.Cache
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Compact (table : LazyTable) (g : Hashes) (bits : Flags) (ks : Retention) (enabled : Bool)
    (flags : InputRow → Std.U32) (mode : GlobalValue.Mode) (r : Request) (j : Job) (out : ByteArray) :=
  let i := j.source.input
  let count := (providers i).length
  let t := fromInput i g.single bits
  let d := singleData i g bits ks
  ∃ s m, extractWith i g table count = ok (select i,s) ∧ Mirrors i g.single t count s m ∧
    Selection.Represents m (select i) ∧ scanSelected table g count r j = ok (activeRows r j) ∧
    decideRanges table enabled ks r j = ok off ∧
    numberSelected table g count ks 0#usize r j = ok (occurrenceLabels d 0#usize r j) ∧
    PlacedImage false d 0#usize noRanges flags mode r j out

theorem compact_image {r : Request} {out : ByteArray} {j : Job} {g : Hashes} {bits : Flags}
    {table : LazyTable} (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (host : InCore r) (files : Defining.FitsFiles j) (input : NameInputs g r j)
    (small : (providers j.source.input).length < 16384) (clear : Unambiguous j.source.input g.single)
    (built : DirectTable j.source.input g bits table) (ks : Retention) (enabled : Bool)
    (flags : InputRow → Std.U32) (mode : GlobalValue.Mode) :
    Compact table g bits ks enabled flags mode r j out := by
  have fit := direct_fit small g bits
  obtain ⟨s,m,run,rep,model⟩ := extracted_with (named ready) clear fit (built.access small)
  obtain ⟨scan,ids⟩ := built.scanned small ready host.inMemory input ks run
  have data := single_unkeyed input bits ks
  have checked := (checked_iff ready host.inMemory data.toFaithful flags).mpr input.lengths
  refine ⟨s,m,run,rep,model,scan,built.off ..,ids,?_⟩
  exact (selected_eager mode ready image host data checked input.shards files
    (strict := false) (by simp)).bound.placed ready image host.inMemory files

end LinkReference.Batch
