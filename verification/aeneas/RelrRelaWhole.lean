import RelrRelaDestination
import RelrRetell

/-! A whole-table retry reads the current mapped payload. Missing or invalid
tables have a distinct success case when RELR consumed all incoming rows. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Mixed
open decode Edit Reader Replay

structure Snapshot where
  packed : Replay.Snapshot
  area : Area

structure Bound extends Replay.Request where
  plan : Changes.Plan

inductive Publication where
  | rejected
  | packedOnly (q : Queue)
  | written (area : Area) (q : Queue)

def publication : Residual.Output → Publication
  | none => .rejected
  | some (a, q) => .written a q

def lazyRows (plt : Directory.Plt) : Changes.LazyTable :=
  plt.map fun (base, data) => (base, readRows data 0 data.val.length)

/-- The PLT slice and the original file give identical records at the
absolute offsets used by the addend writer. A bad span yields no rows. -/
theorem pltRows (s : Bytes) (r : Directory.Row) :
    lazyRows (Directory.pltData s (some r)) = some (r.offset.val,
      if r.kind = 8#u32 ∨ s.val.length < r.offset.val + r.size.val then []
      else readRows s r.offset.val r.size.val) := by
  by_cases nobits : r.kind = 8#u32
  · simp [lazyRows, Directory.pltData, Directory.contents, nobits, Reader.window, readRows]
  by_cases fits : r.offset.val + r.size.val ≤ s.val.length
  · have len : r.size.val ≤ s.val.length - r.offset.val := by omega
    simp [lazyRows, Directory.pltData, Directory.contents, nobits, Reader.window, fits,
      Nat.not_lt.mpr fits, readRows, len]
    intro i hi
    exact sliceRow s _ r.offset.val r.size.val (i*24) (by simp) (by omega)
  · simp [lazyRows, Directory.pltData, Directory.contents, nobits, Reader.window, fits,
      Nat.lt_of_not_ge fits, readRows]

#print axioms pltRows

theorem pltRoom (s : Bytes) (row : Option Directory.Row) (small : s.val.length < 2^64) :
    Changes.TableRoom (lazyRows (Directory.pltData s row)) := by
  intro base rows found
  cases row with
  | none => contradiction
  | some r =>
    rw [pltRows] at found
    have off : r.offset.val < 2^64 := r.offset.bv.isLt
    have bound := s.property
    split at found <;> cases found <;> simp [readRows] <;> omega

#print axioms pltRoom

def readLazy (plt : Directory.Plt) : Result Changes.LazyTable := do
  match plt with
  | none => ok none
  | some (base, data) =>
    let rows ← chunks data (List.range (data.val.length / 24))
    ok (some (base, rows))

theorem readLazyEq (plt : Directory.Plt) : readLazy plt = ok (lazyRows plt) := by
  cases plt <;> simp [readLazy, lazyRows, readChunks]

#print axioms readLazyEq

def kept (e : Bound) (rows : List Rela) := rows.filter (Changes.keep e.plan e.gone)

def prepared (e : Bound) (rows new : List Rela) (prior : Queue) :=
  Changes.prepare e.plan (lazyRows e.plan.plt) (kept e rows) new prior

def rebuild (a : Area) (src : Source) (e : Bound) (rows new : List Rela) (prior : Queue) :
    Residual.Output := do
  let (xs, q) ← prepared e rows new prior
  Residual.before q (Residual.predict a src.fields xs e.kind)

def whole (img : Image) (a : Area) (e : Bound) (new : List Rela) (prior : Queue) : Publication :=
  match destination img new with
  | .reject => .rejected
  | .packedOnly => .packedOnly prior
  | .rebuild rows =>
    publication ((expected img).bind fun src => rebuild a src e rows new prior)

noncomputable def writeRows (img : Image) (a : Area) (e : Bound) (rows new : List Rela) (w : Writes) :
    Result Residual.Output := do
  let withdrawn ← Changes.withdrawn e.plan
  let symbols ← Changes.Dynsym.readFilter e.plan.dynsym
  let keepers ← Changes.select (Changes.rowTest e.plan symbols withdrawn e.gone) rows
  let plt ← readLazy e.plan.plt
  let out ← Changes.rebuild e.plan plt keepers new w
  match out with
  | none => ok none
  | some (xs, u) =>
    if h : xs.length ≤ Std.Usize.max then
      Residual.produce img u a (Slice.from xs h) e.kind
    else fail .panic

noncomputable def replaceRows (img : Image) (a : Area) (e : Bound) (new : Slice Rela) (w : Writes) :
    Result Publication := do
  let target ← fallback img new
  match target with
  | .reject => ok .rejected
  | .packedOnly => ok (.packedOnly (queue w))
  | .rebuild rows =>
    let out ← writeRows img a e rows new.val w
    ok (publication out)

def RebuildRoom (e : Bound) (rows new : List Rela) (prior : Queue) : Prop :=
  Changes.SlotRoom (e.plan.own.getD []) (kept e rows) ∧
    prior.length + (e.plan.own.getD []).length ≤ Std.Usize.max ∧
    ∀ xs q, prepared e rows new prior = some (xs, q) →
      xs.length * 24 ≤ Std.Usize.max ∧ xs.length * 24 < 2^64 ∧ q.length + 4 ≤ Std.Usize.max

def WholeRoom (img : Image) (e : Bound) (new : List Rela) (prior : Queue) : Prop :=
  ∀ rows, destination img new = .rebuild rows → RebuildRoom e rows new prior

private theorem writeRowsEq (img : Image) (a : Area) (src : Source) (e : Bound)
    (rows new : List Rela) (w : Writes) (found : expected img = some src) (safe : TagRoom img)
    (cap : Changes.TableRoom (lazyRows e.plan.plt)) (room : RebuildRoom e rows new (queue w)) :
    writeRows img a e rows new w = ok (rebuild a src e rows new (queue w)) := by
  obtain ⟨slots, space, fits⟩ := room
  rw [queueLength] at space
  have filtered : Changes.select
      (Changes.rowTest e.plan (Changes.Dynsym.forFilter e.plan.dynsym) e.plan.withdrawn e.gone)
      rows = ok (kept e rows) := Changes.selectEq _ _ (Changes.rowTestEq _ _) _
  obtain ⟨out, run, eq⟩ := returned (Changes.rebuildEq e.plan _ (kept e rows) new w slots cap space)
  change out.map Changes.view = prepared e rows new (queue w) at eq
  simp only [writeRows, Changes.withdrawnEq, Changes.Dynsym.filterEq, filtered, readLazyEq, run, bind_ok, rebuild, ← eq]
  cases out with
  | none => rfl
  | some pair =>
    obtain ⟨xs, u⟩ := pair
    obtain ⟨size, small, bound⟩ := fits xs (queue u) eq.symm
    rw [queueLength] at bound
    have len : xs.length ≤ Std.Usize.max := by omega
    simp only [dite_eq_left len]
    simpa [Changes.view] using residualWrites img u a (Slice.from xs len) e.kind src found safe
      (by simpa using size) (by simpa using small) bound

theorem wholeEq (img : Image) (a : Area) (e : Bound) (new : Slice Rela) (w : Writes)
    (fits : FileOffsets img.parsed.elf) (safe : TagRoom img)
    (cap : Changes.TableRoom (lazyRows e.plan.plt)) (room : WholeRoom img e new.val (queue w)) :
    replaceRows img a e new w = ok (whole img a e new.val (queue w)) := by
  simp only [replaceRows, fallbackEq img new fits, bind_ok, whole]
  cases h : destination img new.val with
  | reject | packedOnly => rfl
  | rebuild rows =>
    cases found : expected img with
    | none =>
      simp [destination, records, found] at h
      split at h <;> contradiction
    | some src =>
      simp [writeRowsEq img a src e rows new.val w found safe cap (room _ h)]

#print axioms wholeEq
end Relr.Extracted.Mixed
