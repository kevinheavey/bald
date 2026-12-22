import LinkBatchPhysical
import LinkHistorySections
import Lean

/-! Whole input sections on both sides of a native edit. Pick either
value assignment mode independently at each layout. No caller-supplied
symbol table, local target or initial buffer is needed. -/
open Aeneas Aeneas.Std LinkPlan LinkObjects LinkReference
namespace LinkHistoryNative.Sections
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem Checked.inCore {r b ref} (x : Checked r b ref) : Batch.InCore r where
  size ms members obj mem :=
    Nat.le_trans (x.fits ms members obj mem) (show 2^32-1 ≤ Std.Usize.max by agrind)
  widths ready := by
    cases Except.ok.inj (ready.symm.trans x.ready)
    exact x.widths

def Writers {r b ref} (x : Checked r b ref) :=
  ∀ mode, Batch.Agrees (Batch.resolve mode r) r x.job x.native b ∧
    Batch.Agrees (Batch.resolve mode r) r x.job x.fresh ref

theorem Checked.writers {r b ref} (x : Checked r b ref) : Writers x := by
  intro mode
  exact ⟨Batch.all_parts x.ready x.loaded x.inCore
            (Batch.resolves mode x.ready x.loaded x.inCore x.small),
    Batch.all_parts x.ready x.linked x.inCore
            (Batch.resolves mode x.ready x.linked x.inCore x.small)⟩

/-- The same input routing works at both placements. The translated
ELF readers supply the spellings. A weak and strong query may share an
ID if the current revision has a winner, independent of old bindings. -/
theorem Checked.scanned {r b ref} (x : Checked r b ref)
    {ws : List Keys.Work} {old : Keys.Bases} {route : Batch.Router}
    (partition : Batch.Partition ws old)
    (names : Batch.Registered route (ws.map Keys.Work.shard) r x.job)
    (mode : GlobalValue.Mode) :
    Batch.ScannedImage ws old route (Batch.resolve mode r) r x.job x.native b ∧
    Batch.ScannedImage ws old route (Batch.resolve mode r) r x.job x.fresh ref :=
  ⟨Batch.scanned mode x.ready x.loaded x.inCore x.small partition names (Comdat.surviving_ok x.ready),
   Batch.scanned mode x.ready x.linked x.inCore x.small partition names (Comdat.surviving_ok x.ready)⟩

theorem Checked.sharded {r b ref} (x : Checked r b ref)
    {ws : List Keys.Work} {old : Keys.Bases} {route : Batch.Router} {p : Comdat.Routing}
    (partition : Batch.Partition ws old)
    (names : Batch.Registered route (ws.map Keys.Work.shard) r x.job)
    (groups : Comdat.Compatible p (LinkResolve.competing (LinkResolve.select x.job.source.input)))
    (mode : GlobalValue.Mode) :
    Batch.ScannedImage ws old route (Batch.sharded mode r p) r x.job x.native b ∧
    Batch.ScannedImage ws old route (Batch.sharded mode r p) r x.job x.fresh ref :=
  ⟨Batch.sharded_scanned mode x.ready x.loaded x.inCore x.small partition names groups,
   Batch.sharded_scanned mode x.ready x.linked x.inCore x.small partition names groups⟩

/-- Apply to any occurrence in the history. Both independently
constructed files start from the same predecessor on a fast edit.
The prior publication is recovered through any intervening refusals. -/
theorem histories {initial final : Option ByteArray} {pre post : List Sample}
    {v r record p notes cache side file}
    (ok : replay initial (pre ++ ⟨v,r,record,.published p notes cache side file⟩ :: post) =
      .ok final) :
    let last := pre.foldl advance initial
    ∃ k, ∃ c : Publication last v r record k p notes cache side file,
      ∃ x : Checked c.request file c.fresh, Writers x ∧
        (k.warm → ∃ old ws, last = some old ∧
          Relr.ByteStore.batch (LinkDelta.resize old file.size) ws = some file ∧
          Relr.Elf.bytes file = Relr.Store.queue (Relr.Elf.bytes (LinkDelta.resize old file.size)) ws) ∧
        ∀ rows extra, let s : LinkDelta.State Cache := ⟨last,rows⟩
          ∃ u, LinkHistoryReference.repair s ⟨v,extra⟩ = .ok u ∧ u.file = c.fresh ∧
            u.patch.run s.input = some c.fresh := by
  obtain ⟨k,c,⟨x⟩⟩ := every_publication ok
  refine ⟨k,c,x,x.writers,?_,c.repair⟩
  intro fast
  obtain ⟨old,ws,prior,_,made,same⟩ := c.writes.fast fast
  exact ⟨old,ws,prior,made,same⟩

run_cmd do
  for thm in [``Checked.writers, ``Checked.scanned, ``Checked.sharded, ``histories] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {thm}"

end LinkHistoryNative.Sections
