import LinkArchiveDispatch

/-! The dispatch determines which IDs are assigned. Both branches
use the same physical archive lookups, file selection and writer. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
open Archive.Cache
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Dispatched (t : Archive.Catalog) (table : LazyTable) (f : Archive.Hashes)
    (p : Archive.Cache.Publication) (enabled : Bool) (flags : InputRow → Std.U32)
    (mode : GlobalValue.Mode) (r : Request) (j : Job) (out : ByteArray) :=
  let ks := p.retained t table f r
  let d := t.metadata f ks
  ∃ n ns, decideRanges table enabled ks r j = ok (n,ns) ∧
    (n,ns) = (if useKeys table enabled ks r j then (t.limit,t.widths) else off) ∧
    Archive.Catalog.scan table f ks n r j = ok (occurrenceLabels d n r j) ∧
    PlacedImage false d n ns flags mode r j out

variable {f : Archive.Hashes} {t : Archive.Catalog} {table : LazyTable} {p : Archive.Cache.Publication}
    {r : Request} {j : Job} {out : ByteArray}

theorem NameInputs.disabled (input : NameInputs f r j) (t : Archive.Catalog) (ks : Archive.Retention) :
    NameTable (t.metadata f ks) 0#usize noRanges r j := by
  refine NameTable.disabled (d := t.metadata f ks) ?_ input.stamps input.count input.fallback
  intro bs h
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
  exact (input.lengths x mem).trans (by decide)

theorem NameInputs.dispatched (input : NameInputs f r j) (fit : t.Fits)
    (built : t.Built table) (valid : p.Valid r j) (host : InCore r)
    (files : Defining.FitsFiles j) (size : (activeRows r j).length ≤ Std.Usize.max)
    (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (enabled : Bool) (flags : InputRow → Std.U32) (mode : GlobalValue.Mode) :
    Dispatched t table f p enabled flags mode r j out := by
  let ks := p.retained t table f r
  let d := t.metadata f ks
  have step (n : Std.Usize) (ns : Keys.Widths) (data : NameTable d n ns r j) :
      Archive.Catalog.scan table f ks n r j = ok (occurrenceLabels d n r j) ∧
      PlacedImage false d n ns flags mode r j out := by
    have checked := (checked_iff ready host.inMemory data.toFaithful flags).mpr input.lengths
    refine ⟨?_,(selected_eager mode ready image host data checked input.shards files
      (strict := false) (by simp)).bound.placed ready image host.inMemory files⟩
    rw [Archive.Catalog.scan,fit.row built]
    exact (scan_occurrences ready host.inMemory data.fresh).1
  have choose := dispatch valid ready size fit built f enabled
  dsimp only [Dispatched]
  rw [choose]
  split
  · exact ⟨_,_,rfl,rfl,step _ _ (input.directory fit (valid.retains ready fit built f))⟩
  · exact ⟨_,_,rfl,rfl,step _ _ (input.disabled t ks)⟩

theorem link_dispatched (mode : GlobalValue.Mode) (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ (Defining.FitsFiles j → (activeRows r j).length ≤ Std.Usize.max →
      ∀ f, NameInputs f r j → ∀ t : Archive.Catalog, t.Fits →
        ∀ table, t.Built table → ∀ p : Archive.Cache.Publication, p.Valid r j →
          ∀ enabled flags, Dispatched t table f p enabled flags mode r j out) := by
  obtain ⟨j,ready,image⟩ := linked ok
  exact ⟨j,ready,fun files space _ input _ fit _ built _ valid enabled flags =>
    input.dispatched fit built valid host files space ready image enabled flags mode⟩

end LinkReference.Batch
