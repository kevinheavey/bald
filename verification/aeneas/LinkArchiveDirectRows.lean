import LinkArchiveDirect
import LinkArchiveChosen

/-! With no partition the numbering pass must disable keyed IDs,
even if the retained row count alone would select them. Definition
selection still probes the physical table. -/
open Aeneas Aeneas.Std Result ArchiveProbe LinkObjects LinkPlan LinkResolve
open LinkReference.Batch
namespace LinkReference.Archive
open Cache
set_option maxHeartbeats 3600000

def singleData (i : Input) (g : Hashes) (flags : Flags) (ks : Retention) : NameData :=
  ⟨g.hash,g.confirm,fun bs => (fromInput i g.single flags).candidate (g.single.route bs),ks⟩

variable {i : Input} {g : Hashes} {bits : Flags} {table : LazyTable} {r : Request} {j : Job}

theorem DirectTable.off (built : DirectTable i g bits table)
    (enabled : Bool) (ks : Retention) (r : Request) (j : Job) :
    decideRanges table enabled ks r j = ok Cache.off := by
  simp only [decideRanges,built.all,Option.isSome_none,Bool.false_eq_true,ite_false,coverage,
    bind_ok,built.ranges]
  split <;> rfl

theorem DirectTable.row (built : DirectTable i g bits table)
    (small : (providers i).length < 16384) (ks : Retention) :
    Catalog.visitRow table g ks = (singleData i g bits ks).readRow := by
  funext x
  let bs := x.spelling.bytes
  let q := g.route bs
  have same : callback (some table) q.hash q.stamp.confirm q.len =
      fun _ => ok ((fromInput i g.single bits).candidate (g.single.route bs)) := by
    funext u
    cases u
    exact callback_key (built.read small bs)
  rw [NameData.read_row,Catalog.visitRow,show g.route x.spelling.bytes = q from rfl,same]
  obtain ⟨i,call,eq,_⟩ := Keys.routed q.hash
  rw [call,bind_ok,eq]
  rfl

theorem single_unkeyed (input : NameInputs g r j) (bits : Flags) (ks : Retention) :
    NameTable (singleData j.source.input g bits ks) 0#usize noRanges r j := by
  refine NameTable.disabled ?_ input.stamps input.count input.fallback
  intro bs h
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
  exact (input.lengths x mem).trans (by decide)

theorem DirectTable.scanned (built : DirectTable j.source.input g bits table)
    (small : (providers j.source.input).length < 16384)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (input : NameInputs g r j)
    (ks : Retention) {s : State} (run : extractWith j.source.input g table
      (providers j.source.input).length = ok (select j.source.input,s)) :
    let count := (providers j.source.input).length
    scanSelected table g count r j = ok (activeRows r j) ∧
    numberSelected table g count ks 0#usize r j =
      ok (occurrenceLabels (singleData j.source.input g bits ks) 0#usize r j) := by
  intro count
  have same : scanSelected table g count r j = scanActive r j := by
    rw [scanSelected,run,bind_ok,scanActive,Selection.load_ok,bind_ok]
    rfl
  refine ⟨same.trans (scan_active ready host).1,?_⟩
  rw [numberSelected,same,built.row small]
  exact (scan_occurrences ready host (single_unkeyed input bits ks).fresh).1

end LinkReference.Archive
