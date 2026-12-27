import BaldStage
import BaldStageTables
import DriverDomainNamesSelection
import DriverProductionFramesClass
import DriverProductionFramesCollect

/-! The ordinary direct GNU slice. The spelling test is shared by input
classification and ObjectFile::is_eh_frame. The layout loops that call
the latter are outside the catalog. Route records their relevant choices
at the boundary with the placement table. -/
open Aeneas Aeneas.Std Result
open SystemLink LinkReference.Equivalence DriverGnuDomain
open DriverProductionFramesCollect

namespace DriverProductionFrames

/-- Provenance of the selected files, including repeated occurrences. -/
def DirectFiles (disk : CoreLink.Files) (r : Resolved) : Prop :=
  ∀ file ∈ r.files, Direct disk file.path ∧ disk.read file.path = some file.bytes

theorem sources {disk args p} (ask : AsksSystemFor inv disk args p)
    (files : DirectFiles disk p.link.source) :
    DriverDomainNames.Sources p.link.source ∧ DriverFileNoFrames.Absent p := by
  apply DriverDomainNames.selected ask
  intro file mem
  obtain ⟨d,bytes⟩ := files file mem
  obtain ⟨_,_,read,raw⟩ := d.read
  cases read.symm.trans bytes
  exact raw

/-- Reference only. No premise about the placement table or emitted file. -/
theorem reference {disk args p extra} (ask : AsksSystemFor inv disk args p)
    (files : DirectFiles disk p.link.source) (allowed : p.allows extra = true) :
    DriverFileNoFrames.Absent (p.grown extra) := by
  obtain ⟨src,absent⟩ := sources ask files
  exact DriverDomainNames.grown src absent allowed

open bald_output_apply_types in
/-- The four placement alternatives. Dropped and merged sections can
bypass the spelling test. At the test, use the spelling bytes of the corresponding
allocated input. The ordinary target must decode as an output index. -/
inductive Route (r : Resolved) (f i : Nat) (row : bald_layout_placement.Placement) : Prop
  | dropped : row.out_sec.val = 0 → Route r f i row
  | merged {id} : row.checked_merge_map = ok (some id) → Route r f i row
  | output {id} : row.out_sec.output_section = ok (some id) → Route r f i row
  | unwind (n : Slice Std.U8) : Live.Place r f i → (Live.at' r f i).alloc = true →
      r.dropped[f]!.contains i = false →
      n.val.map UScalar.val = CoreLink.letters (Live.at' r f i).name →
      bald_input_parse.bald_section_class.is_eh_frame n false = ok true →
      row.out_sec.val = 1 → Route r f i row

/-- Interface of the omitted binner and the reborrow of its placements.
No condition on the number of unwind rows, their liveness or the result
of the collector. File and section numbers are those in the selection. -/
structure Binned (r : Resolved) (s : BaldStage.Sections) (rows : Rows) : Prop where
  route : ∀ f i row, s.placements f i = some row → Route r f i row
  borrow : ∀ f ps i p, rows.val[f]? = some ps → ps.val[i]? = some p →
    ∃ row, s.placements f i = some row ∧ row.out_sec = p.out_sec ∧ row.offset = p.offset
  few : rows.val.length ≤ 2^32
  short : ∀ ps ∈ rows.val, ps.val.length ≤ 2^32

theorem ordinary {r f i row} (src : DriverDomainNames.Sources r) (route : Route r f i row) :
    row.out_sec.val ≠ 1 := by
  cases route with
  | dropped h => omega
  | merged h =>
    obtain ⟨_,run,eq⟩ := bald_output_apply_types.merge_exact row
    have := ((eq _).mp (ParseRun.same (run.symm.trans h))).1
    omega
  | output h =>
    obtain ⟨_,run,eq⟩ := bald_output_apply_types.output_exact row.out_sec
    have := ((eq _).mp (ParseRun.same (run.symm.trans h))).1
    omega
  | unwind n place alloc kept spelling yes _ =>
    obtain ⟨path,b,o,reg,read,same⟩ := src f i place alloc kept
    have lt := place.2
    unfold Live.at' at spelling alloc
    rw [same] at spelling alloc lt
    cases ParseRun.same ((DriverProductionFramesClass.raw reg read i lt alloc n spelling false).symm.trans yes)

theorem places {r s rows} (src : DriverDomainNames.Sources r) (bin : Binned r s rows) :
    FrameOutput.places rows.val = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e mem
  obtain ⟨⟨ps,f⟩,file,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨p,i⟩,hit,_⟩ := List.mem_map.mp hit
  obtain ⟨slot,flag⟩ := List.mem_filter.mp hit
  obtain ⟨row,atRow,target,_⟩ := bin.borrow f ps i p
    (List.mem_zipIdx_iff_getElem?.mp file) (List.mem_zipIdx_iff_getElem?.mp slot)
  apply ordinary src (bin.route f i row atRow)
  rw [target,of_decide_eq_true flag]
  simp [global_simps]

open bald_eh_frame
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The actual input scan, with arbitrary offsets, dropped sections,
merge maps and file lengths within the representation bounds. -/
theorem inputs {r s rows} (src : DriverDomainNames.Sources r) (bin : Binned r s rows)
    (linked : FrameOutput.Linked σ) (par : bald_par.Par) :
    input_sections (σ := σ) par rows = ok (.new _) := by
  have nil := places src bin
  obtain ⟨v,run,h⟩ := FrameOutput.inputs linked par rows bin.few bin.short (by simp [nil])
  rw [nil,List.map_eq_nil_iff] at h
  rw [run,alloc.vec.Vec.ext v (.new _) (by simp [h])]

/-- Production, if collection is reached. The ordinary fast path of
layout-settle skips this call when the binner reports no frame input. -/
theorem collect {disk args p s rows} (ask : AsksSystemFor inv disk args p)
    (direct : DirectFiles disk p.link.source) (bin : Binned p.link.source s rows)
    (links : Links σ) (par : bald_par.Par) (d : bald_args_diagnostics.Diagnostics)
    (files : Slice bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution)
    (policy : bald_eh_frame_policy.Policy) :
    input_sections (σ := σ) par rows = ok (.new _) ∧
    ∃ eh, collect_with_policy (σ := σ) par d files resolution rows policy = ok (.Ok eh) ∧ EmptyCollection eh := by
  have run := inputs (sources ask direct).1 bin links.output par
  exact ⟨run,collected links par d files resolution rows policy run (by simp)⟩

#print axioms sources
#print axioms reference
#print axioms ordinary
#print axioms places
#print axioms inputs
#print axioms collect
end DriverProductionFrames
