import PlanInput

/-! **A whole patch that Bald planned leaves the file of a full link.** `PlanInput` says what `build_patch_file` plans for each input, and `PlanWhole` what an
accepted plan does if it fits the new link. This joins them: the plan of all inputs fits. The pieces of a link come in the order of the plan here. That
order means nothing (`image_perm`). -/
open Aeneas Aeneas.Std Result
open PatchedLink (Piece Written Steady Keeps Apart)
open PlanWhole (Pair Covers Plan Pads Rewritten Nothing)
open PlanFits (image Rests)
namespace PlanPatch

section
variable {β : Type}

private theorem alone {l : List (Piece β)} (apart : l.Pairwise fun p q => p.stop ≤ q.start ∨ q.stop ≤ p.start) {j : Nat} {p q : Piece β}
    (mp : p ∈ l) (mq : q ∈ l) (hp : p.Has j) (hq : q.Has j) : p = q := by
  by_contra ne
  have : Std.Symm fun p q : Piece β => p.stop ≤ q.start ∨ q.stop ≤ p.start := ⟨fun _ _ h => h.symm⟩
  have := apart.forall mp mq ne
  obtain ⟨a,b⟩ := hp; obtain ⟨c,d⟩ := hq
  omega

private theorem found {l : List (Piece β)} (apart : l.Pairwise fun p q => p.stop ≤ q.start ∨ q.stop ≤ p.start) {j : Nat} {p : Piece β} (m : p ∈ l) (has : p.Has j) :
    l.find? (·.Has j) = some p := by
  cases e : l.find? (·.Has j) with
  | none => have := List.find?_eq_none.mp e p m; simp [has] at this
  | some q => rw [alone apart (List.mem_of_find?_eq_some e) m (by simpa using List.find?_some e) has]

/-- The order in which the pieces are listed means nothing. -/
theorem image_perm {w : Written β} (apart : Apart w) {ps : List (Piece β)} (perm : ps.Perm w.pieces) : ({ w with pieces := ps } : Written β).image = w.image := by
  have same : ({ w with pieces := ps } : Written β).plain = w.plain := by
    funext j
    have apart' : ps.Pairwise fun p q => p.stop ≤ q.start ∨ q.stop ≤ p.start := apart.pieces.perm perm.symm fun h => h.symm
    have eq : ps.find? (·.Has j) = w.pieces.find? (·.Has j) := by
      cases e : w.pieces.find? (·.Has j) with
      | none => exact List.find?_eq_none.mpr fun p m => List.find?_eq_none.mp e p (perm.mem_iff.mp m)
      | some p => exact found apart' (perm.mem_iff.mpr (List.mem_of_find?_eq_some e)) (by simpa using List.find?_some e)
    simp only [Written.plain,eq]; rfl
  simp only [Written.image,same]

/-- What the file has inside of a piece. -/
theorem image_at {w : Written β} (apart : Apart w) {p : Piece β} (m : p ∈ w.pieces) (room : p.start + p.bytes.length ≤ p.stop) {k : Nat} (lt : k < p.bytes.length) :
    w.image (p.start + k) = (p.field k).or p.bytes[k]? := by
  rw [PatchedLink.found apart m ⟨by omega,by omega⟩]
  unfold Written.byte
  rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]
end

variable {σ τ : Type} [bald_output_patch_validate.Foreign σ] [bald_output_patch_validate.Calls σ] [bald_output_patch_windows.Foreign τ]

/-- **A planned file** and the pieces that it is for: its output parts are those of parts `made` that serve the pieces. `PlanInput.input_serves` proves this for the parts that
`build_patch_file` makes. -/
def Planned (output : Slice Std.U8) (file : PlanFiles.File (σ := σ)) (all : List Pair) : Prop :=
  ∃ made, PlanInput.Serves file output made all ∧ PlanInput.outputs file made = (file.secs.val.filterMap (·.output)).map (file,·)

/-- All files of a plan together. -/
private theorem files_serve {output : Slice Std.U8} (files : List (PlanFiles.File (σ := σ) × List Pair)) (each : ∀ x ∈ files, Planned output x.1 x.2) :
    ∃ groups rest, List.Forall₂ (Covers (image output) output) (PlanFiles.sections (files.map (·.1))) groups ∧ (∀ y ∈ rest, Rests (image output) y) ∧
      (groups.flatten ++ rest).Perm (files.flatMap (·.2)) := by
  induction files with
  | nil => exact ⟨[],[],by simp [PlanFiles.sections],by simp,by simp⟩
  | cons x files ih =>
    obtain ⟨g2,r2,c2,s2,p2⟩ := ih fun y m => each y (List.mem_cons_of_mem _ m)
    obtain ⟨made,⟨g1,r1,c1,s1,p1⟩,same⟩ := each x List.mem_cons_self
    refine ⟨g1 ++ g2,r1 ++ r2,?_,fun y m => (List.mem_append.mp m).elim (s1 y) (s2 y),?_⟩
    · simp only [PlanFiles.sections,List.map_cons,List.flatMap_cons]
      rw [← same]; exact List.rel_append c1 c2
    · rw [List.flatMap_cons]
      refine List.Perm.trans ?_ (p1.append p2)
      rw [List.flatten_append,List.append_assoc,List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc,← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

variable [bald_output_patch_windows.ForeignCalls τ]

/-- **A patch leaves the file that a full link of the new inputs writes**, but for its build ID, if the check accepts its plan. `old` and `new` are the full links
of the old and of the new inputs at the same layout, and `map` is the old file. `files` are the planned files with the pieces that each is for, and `meta_` is
the piece of the metadata. The `others` did not change. -/
theorem patch_leaves_full_link {old new : Written Std.U8} {plan : Plan σ} {out : bald_output_patch_validate.ValidatedPatchPlan (σ := σ)} {meta_ others}
    (files : List (PlanFiles.File (σ := σ) × List Pair)) (planned : plan.files.val = files.map (·.1))
    {map : Slice Std.U8} (each : ∀ x ∈ files, Planned map x.1 x.2)
    (metadata : PlanFiles.Both Rewritten plan.metadata meta_)
    (unchanged : ∀ y ∈ others, y.2 = y.1 ∧ y.1.start + y.1.bytes.length ≤ y.1.stop)
    (keeps : Keeps old new (files.flatMap (·.2) ++ meta_.toList ++ others)) (apart : Apart old)
    (full : WriteOperation.Holds map.val.length old.image map) (nothing : Nothing map plan)
    (accepted : bald_output_patch_validate.validate_patch_plan map plan = ok (.Ok out))
    {slack : bald_output_patch_windows.Slack} (fills : WriteOperation.Fills (σ := τ) slack new.fill)
    (executable : PlanServes.Executable (σ := σ) map slack.exec_ranges.val) (pads : Pads σ τ) :
    ∃ file, PatchedFile.apply slack map (out.operations.val.map (PlanServes.carry pads)) = ok file ∧
      PatchedLink.stamped new.zero new.stamp (file.val[·]?) = new.image := by
  have img : image map = old.image := funext full.2
  obtain ⟨groups,rest,covers,rests,perm⟩ := files_serve files each
  rw [← planned,img] at covers
  rw [img] at rests
  -- The same links with their pieces in the order of the plan.
  let order := groups.flatten ++ meta_.toList ++ (rest ++ others)
  have perm : order.Perm (files.flatMap (·.2) ++ meta_.toList ++ others) := by
    rw [List.append_assoc (files.flatMap _)]
    refine List.Perm.trans ?_ (perm.append_right _)
    simp only [order,List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc,← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  have apart_new : Apart new := by
    rw [keeps.after]
    refine ⟨?_,fun s ms p mp => ?_⟩
    · have h := apart.pieces
      rw [keeps.before,List.pairwise_map] at h
      change List.Pairwise _ (List.map _ _)
      rw [List.pairwise_map]
      refine h.imp_of_mem fun {a b} ma mb h => ?_
      rw [(keeps.rooms a ma).1,(keeps.rooms a ma).2,(keeps.rooms b mb).1,(keeps.rooms b mb).2]; exact h
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp mp
      rw [(keeps.rooms y my).1,(keeps.rooms y my).2]
      exact apart.stamp s ms y.1 (by rw [keeps.before]; exact List.mem_map_of_mem my)
  have old_perm : (order.map (·.1)).Perm old.pieces := by rw [keeps.before]; exact perm.map _
  have new_perm : (order.map (·.2)).Perm new.pieces := by rw [keeps.after]; exact perm.map _
  have old_same := image_perm apart old_perm
  have new_same := image_perm apart_new new_perm
  have keeps' : Keeps { old with pieces := order.map (·.1) } { new with pieces := order.map (·.2) } order :=
    ⟨rfl,by rw [keeps.after],fun y m => keeps.rooms y (perm.mem_iff.mp m)⟩
  have apart' : Apart { old with pieces := order.map (·.1) } :=
    ⟨apart.pieces.perm old_perm.symm fun h => h.symm,fun s ms p mp => apart.stamp s ms p (old_perm.mem_iff.mp mp)⟩
  have others_rest : ∀ y ∈ others, Rests old.image y := by
    intro y m
    obtain ⟨same,room⟩ := unchanged y m
    have file : ∀ k, k < y.1.bytes.length → old.image (y.1.start + k) = (y.1.field k).or y.1.bytes[k]? := fun k lt =>
      image_at apart (by rw [keeps.before]; exact List.mem_map_of_mem (List.mem_append_right _ m)) room lt
    refine ⟨by rw [same]; exact room,fun k => (y.2.field k).isSome,⟨by rw [same],by rw [same],by rw [same],fun _ h => h,fun _ _ _ => by rw [same]⟩,fun k lt out => ?_⟩
    rw [same] at lt out ⊢
    rw [file k lt]
    cases h : y.1.field k with
    | none => rfl
    | some _ => simp [h] at out
  have fits : PlanWhole.Fits old.image map plan groups meta_ (rest ++ others) :=
    ⟨covers,metadata,fun y m => (List.mem_append.mp m).elim (rests y) (others_rest y)⟩
  have done := PlanWhole.patch_exact (new := { new with pieces := order.map (·.2) }) keeps' apart' (by rw [old_same]; exact full) (by rw [old_same]; exact fits) nothing accepted
    fills executable pads
  rw [new_same] at done
  exact done

#print axioms patch_leaves_full_link

end PlanPatch
