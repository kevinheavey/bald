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

private theorem file_ok (r : Region) (pre : r.disk ≤ r.cursor) (fits : r.stop < bound) :
    fileStart r.disk r.addr = ok r.file ∧ r.file ≤ r.addr := by
  obtain ⟨x,y,z⟩ := r.extents
  have skew : Mir.skew r.disk r.addr page = r.file := by
    dsimp only [Mir.skew,Region.file,page]
    split <;> omega
  have le : r.file ≤ r.addr := by
    rw [← skew]
    exact (skew_min r.disk r.addr page (by decide)).2.2.2 _ (Nat.le_trans pre x) rfl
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

/-- Use the translated bounds of the current load. A script can request
the next load inside its last page only when both mappings agree. -/
private def shares (perm addr off backed stop disk : Nat) (next : List Run) : Bool :=
  match next with
  | [] => false
  | a::_ =>
    let t : Region := ⟨a,stop,disk⟩
    a.first.requested.isSome && t.addr < up stop &&
      decide (perm = t.perm ∧ backed = stop ∧ t.addr < t.backed ∧ off + t.addr = t.file + addr)

def advanceLoad (perm f : Nat) (ss : List Section) (next : List Run) : Result (Nat × Nat) := do
  let addr := (ss.head?.map Section.addr).getD 0
  let off ← fileStart f addr
  let backed := cursor true addr ss
  let stop := cursor false addr ss
  let endDisk := off + (backed - addr)
  if shares perm addr off backed stop endDisk next then
    ok (stop,endDisk)
  else
    -- SeparateCode::Loadable does not inspect either permission mask.
    separate 0#u32 0#u32 stop endDisk

theorem advanceLoad_ok {j : Job} (scope : Supported j) {r : Region} (inside : r ∈ regions j)
    (k : Nat) (next : List Run) (pre : r.disk ≤ r.cursor) :
    advanceLoad r.run.first.perm r.disk ((r.sections.indexedFrom k).map describeSection) next =
      ok (r.resume next) ∧ (r.resume next).2 ≤ (r.resume next).1 := by
  have small := lt_of_le_of_lt (bounds inside).2.2.1 scope.1
  have fit : up r.stop < bound := by
    have := (up_spec r.stop).2.1
    unfold page at this
    unfold bound
    omega
  obtain ⟨run,le⟩ := file_ok r pre (lt_of_le_of_lt (up_spec _).1 fit)
  have raw : r.fileStop ≤ r.stop := by
    obtain ⟨x,y,z⟩ := r.extents
    unfold Region.fileStop
    omega
  have mono : up r.fileStop ≤ up r.stop := by unfold up; omega
  have first : ((((r.sections.indexedFrom k).map describeSection).head?).map Section.addr).getD 0 =
      r.addr := rfl
  have aligned := separate_ok 0#u32 0#u32 fit (lt_of_le_of_lt mono fit)
  simp only [advanceLoad,first,run,bind_ok,cursor_ok]
  change (if shares r.perm r.addr r.file r.backed r.stop r.fileStop next then
      ok (r.stop,r.fileStop) else separate _ _ r.stop r.fileStop) = _ ∧ _
  have resume : r.resume next =
      if shares r.perm r.addr r.file r.backed r.stop r.fileStop next then
        (r.stop,r.fileStop) else (up r.stop,up r.fileStop) := by
    cases next <;> rfl
  rw [aligned,resume]
  split
  · exact ⟨rfl,raw⟩
  exact ⟨rfl,mono⟩

end LinkReference.Native
