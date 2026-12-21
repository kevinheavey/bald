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

private theorem file_ok (r : Region)
    (pre : r.disk ≤ r.cursor) (fits : r.stop < bound) :
    fileStart r.disk r.addr = ok r.file ∧ r.file ≤ r.addr := by
  obtain ⟨x,y,z⟩ := r.extents
  have le : r.file ≤ r.addr := by unfold Region.file page; omega
  have skew : Mir.skew r.disk r.addr page = r.file := by
    simp only [Mir.skew,Region.file]
    split <;> rename_i h <;> unfold page at h ⊢ <;> omega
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

/-- Use the actual section extents and the translated file start.
Only a compatible explicit placement may bypass page separation. -/
private def resume (perm addr off stop backed : Nat) (rs : List Run)
    (fresh : Nat × Nat) : Nat × Nat :=
  let disk := off + (backed - addr)
  match rs with
  | [] => fresh
  | a::_ =>
    let t : Region := ⟨a,stop,disk⟩
    if a.first.requested.isSome && t.addr < fresh.1 &&
        decide (perm = t.perm ∧ backed = stop ∧ t.addr < t.backed ∧ off+t.addr = t.file+addr)
    then (stop,disk)
    else fresh

def advanceLoad (f perm : Nat) (ss : List Section) (rs : List Run) : Result (Nat × Nat) := do
  let addr := (ss.head?.map Section.addr).getD 0
  let off ← fileStart f addr
  let stop := cursor false addr ss
  let backed := cursor true addr ss
  let endDisk := off + (backed - addr)
  -- SeparateCode::Loadable does not inspect either permission mask.
  let fresh ← separate 0#u32 0#u32 stop endDisk
  ok (resume perm addr off stop backed rs fresh)

theorem advanceLoad_ok {j : Job} (scope : Supported j) {r : Region} (inside : r ∈ regions j)
    (k : Nat) (rs : List Run) (pre : r.disk ≤ r.cursor) :
    advanceLoad r.disk r.perm ((r.sections.indexedFrom k).map describeSection) rs =
      ok (r.resume rs) ∧ (r.resume rs).2 ≤ (r.resume rs).1 := by
  have small := lt_of_le_of_lt (bounds inside).2.2.1 scope.1
  have fit : up r.stop < bound := by
    have := (up_spec r.stop).2.1
    unfold page at this
    unfold bound
    omega
  obtain ⟨run,le⟩ := file_ok r pre (lt_of_le_of_lt (up_spec _).1 fit)
  have mono : up r.fileStop ≤ up r.stop := by
    obtain ⟨x,y,z⟩ := r.extents
    unfold up Region.fileStop
    omega
  have first : ((((r.sections.indexedFrom k).map describeSection).head?).map Section.addr).getD 0 =
      r.addr := rfl
  constructor
  · simp only [advanceLoad,first,run,bind_ok,cursor_ok]
    have aligned := separate_ok 0#u32 0#u32 fit (lt_of_le_of_lt mono fit)
    unfold Region.fileStop Region.stop Region.backed at aligned
    rw [aligned,bind_ok]
    cases rs <;> rfl
  · have disk : r.fileStop ≤ r.stop := by
      obtain ⟨_,_,cap⟩ := r.extents
      unfold Region.fileStop
      omega
    cases rs <;> simp only [Region.resume]
    · exact mono
    split
    · exact disk
    · exact mono

end LinkReference.Native
