import LinkNativeOutput

/-! A load starts at the first output's address. Stop counting file
bytes at the first NOBITS output, even when it starts after a gap.
The same gap still contributes to the in-memory extent. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader LinkObjects
open Relr.Dynamic.Place Relr.Dynamic.Place.Extracted bald_layout_script_output
open LinkReference.Packing
namespace LinkReference.Native
set_option maxHeartbeats 2000000

def fileStart (disk addr : Nat) : Result Nat := do
  let pos ← congruent (scalar disk) (scalar addr) (scalar page)
  ok pos.val

private theorem file_ok (r : Region) (aligned : r.disk % page = 0)
    (pre : r.disk ≤ r.cursor) (fits : r.stop < bound) :
    fileStart r.disk r.addr = ok r.file ∧ r.file ≤ r.addr := by
  obtain ⟨x,y,z⟩ := r.extents
  have le : r.file ≤ r.addr := by unfold Region.file page; unfold page at aligned; omega
  have skew : Mir.skew r.disk r.addr page = r.file := by
    simp [Mir.skew,aligned,Region.file]
  have f := scalar_ok (show r.disk < bound by omega)
  have a := scalar_ok (show r.addr < bound by omega)
  have p := scalar_ok (show page < bound by decide)
  obtain ⟨i,run,hit⟩ := returned (congruentValue (scalar r.disk) (scalar r.addr) (scalar page)
    (by rw [p]; decide) (by rw [f,a,p,skew]; omega))
  rw [f,a,p,skew] at hit
  exact ⟨by simp [fileStart,run,hit],le⟩

def cursor (disk : Bool) : Nat → List Section → Nat
  | n, [] => n
  | n, s :: ss => if disk && s.zero then n else cursor disk s.stop ss

private theorem cursor_ok (disk : Bool) (k n : Nat) (ss : List Placed) :
    cursor disk n ((ss.indexedFrom k).map describeSection) = Packing.limit disk n ss := by
  induction ss generalizing k n with
  | nil => rfl
  | cons s ss ih =>
    change cursor disk n (describeSection (k,s) :: (ss.indexedFrom (k+1)).map describeSection) = _
    simp only [cursor,Packing.limit,describeSection,ih]

def advanceLoad (f : Nat) (ss : List Section) : Result (Nat × Nat) := do
  let addr := (ss.head?.map Section.addr).getD 0
  let off ← fileStart f addr
  let endDisk := off + (cursor true addr ss - addr)
  -- SeparateCode::Loadable does not inspect either permission mask.
  separate 0#u32 0#u32 (cursor false addr ss) endDisk

theorem advanceLoad_ok {j : Job} (scope : Supported j) {r : Region} (inside : r ∈ regions j)
    (k : Nat) (aligned : r.disk % page = 0) (pre : r.disk ≤ r.cursor) :
    advanceLoad r.disk ((r.sections.indexedFrom k).map describeSection) =
      ok (up r.stop,up r.fileStop) ∧ up r.fileStop ≤ up r.stop := by
  have small := lt_of_le_of_lt (bounds inside).2.2.1 scope.1
  have fit : up r.stop < bound := by
    have := (up_spec r.stop).2.1
    unfold page at this
    unfold bound
    omega
  obtain ⟨run,le⟩ := file_ok r aligned pre (lt_of_le_of_lt (up_spec _).1 fit)
  have mono : up r.fileStop ≤ up r.stop := by
    obtain ⟨x,y,z⟩ := r.extents
    unfold up Region.fileStop
    omega
  have first : ((((r.sections.indexedFrom k).map describeSection).head?).map Section.addr).getD 0 =
      r.addr := rfl
  refine ⟨?_,mono⟩
  simp only [advanceLoad,first,run,bind_ok,cursor_ok]
  exact separate_ok _ _ fit (lt_of_le_of_lt mono fit)

end LinkReference.Native
