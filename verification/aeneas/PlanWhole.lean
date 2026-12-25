import PlanServes

/-! **A whole patch.** If the old file is that of a full link, the plan was meant for the new link, and `validate_patch_plan` accepts it, then
the operations leave the file that a full link of the new inputs writes, but for its build ID.

Left out: plans that also repair code (`originals`, `repairs` and landing pads). `Nothing` says that this one has none. -/
open Aeneas Aeneas.Std Result WindowGaps
open PatchedLink (Piece Written Steady Keeps Apart)
open PatchedFile (Serves)
namespace PlanWhole

variable {σ τ : Type} [bald_output_patch_validate.Foreign σ] [bald_output_patch_validate.Calls σ] [bald_output_patch_windows.Foreign τ]

abbrev Plan (σ : Type) [bald_output_patch_validate.Foreign σ] := bald_output_patch_validate.bald_input_cache_patch.PatchPlan (σ := σ)
abbrev Pads (σ τ : Type) [bald_output_patch_validate.Foreign σ] [bald_output_patch_windows.Foreign τ] :=
  bald_output_patch_validate.bald_code_rewrite.LandingPads (σ := σ) → bald_output_patch_windows.bald_code_rewrite.LandingPads (σ := τ)
/-- A piece in the old and in the new link. -/
abbrev Pair := Piece Std.U8 × Piece Std.U8

/-- No earlier repairs of code. -/
def none_ : bald_output_patch_validate.Originals := .from [] (by simp)

/-- The plan repairs no code, and no earlier patch did. -/
structure Nothing (map : Slice Std.U8) (plan : Plan σ) : Prop where
  first : ∀ v, bald_output_patch_validate.code_writes map (alloc.vec.Vec.deref plan.originals) = ok (.Ok v) → v.val = []
  repairs : ∀ v names, bald_output_patch_validate.repair_writes map (alloc.vec.Vec.deref plan.repairs) (alloc.vec.Vec.new _) = ok (.Ok v,names) → v.val = []
  rewrites : plan.code_rewrites.val = []

/-- The pieces that one section of the plan is for, and that the plan is meant for them. -/
inductive Covers (m : WriteOperation.Image) (map : Slice Std.U8) (x : PlanFiles.File (σ := σ) × PlanSections.Section) : List Pair → Prop
  /-- The section is not in the output. -/
  | absent (gone : x.2.out_off = none) (sized : ∀ w, x.2.mode ≠ .FieldWrites w) : Covers m map x []
  | one {p q} (placed : x.2.out_off ≠ none)
      (meant : ∀ data, bald_output_patch_validate.bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref x.1.data = ok data →
        PlanServes.Meant m map data none_ x.2 p q) : Covers m map x [(p,q)]
  /-- The sizes of symbols. -/
  | sizes {writes pairs} (mode : x.2.mode = .FieldWrites writes)
      (each : List.Forall₂ (fun w (y : Pair) => Steady y.1 y.2 (fun _ => False) ∧ y.2.start = w.output_offset.val ∧
        y.2.bytes = (core.num.U64.to_le_bytes w.value).val.take w.width.val ∧ y.2.start + y.2.bytes.length ≤ y.2.stop) writes.val pairs) :
      Covers m map x pairs

/-- The piece of the metadata section. -/
structure Rewritten (d : bald_output_patch_validate.bald_input_cache_patch.Metadata) (y : Pair) : Prop where
  steady : Steady y.1 y.2 fun _ => False
  start : y.2.start = d.offset.val
  bytes : y.2.bytes = d.bytes.val
  room : y.2.start + y.2.bytes.length ≤ y.2.stop

/-- **What `build_patch_file` and its caller owe for a whole plan**: the pieces of each section in the order of the plan, that of the metadata, and
the pieces without an operation, where the old file has all new bytes outside of what relocations write. -/
structure Fits (m : WriteOperation.Image) (map : Slice Std.U8) (plan : Plan σ) (groups : List (List Pair)) (meta_ : Option Pair) (rest : List Pair) : Prop where
  groups : List.Forall₂ (Covers m map) (PlanFiles.sections plan.files.val) groups
  metadata : PlanFiles.Both Rewritten plan.metadata meta_
  rest : ∀ y ∈ rest, y.2.start + y.2.bytes.length ≤ y.2.stop ∧ ∃ window, Steady y.1 y.2 window ∧
    ∀ k, k < y.2.bytes.length → ¬ window k → m (y.2.start + k) = y.2.bytes[k]?

/-- Pieces with the operations that serve them. -/
structure Served (fill : WriteOperation.Filling) (sections : List (Std.Usize × Std.Usize)) (n : Nat) (m : WriteOperation.Image)
    (pairs : List Pair) (ops : List (PatchedFile.Op (σ := τ))) (steps : List (PatchedFile.Step (σ := τ))) : Prop where
  pairs : steps.map (·.1) = pairs
  ops : steps.filterMap (·.2) = ops
  serves : ∀ s ∈ steps, Serves fill sections n m s.1.1 s.1.2 s.2
  rooms : ∀ s ∈ steps, s.1.2.start + s.1.2.bytes.length ≤ s.1.2.stop

theorem Served.append {fill sections n m a b x y s t} (h : Served (τ := τ) fill sections n m a x s) (g : Served (τ := τ) fill sections n m b y t) :
    Served (τ := τ) fill sections n m (a ++ b) (x ++ y) (s ++ t) :=
  ⟨by rw [List.map_append,h.pairs,g.pairs],by rw [List.filterMap_append,h.ops,g.ops],
    fun u hu => (List.mem_append.mp hu).elim (h.serves u) (g.serves u),fun u hu => (List.mem_append.mp hu).elim (h.rooms u) (g.rooms u)⟩

private theorem room {fill sections n m} {p q : Piece Std.U8} {op : PatchedFile.Op (σ := τ)} (h : Serves fill sections n m p q (some op)) :
    q.start + q.bytes.length ≤ q.stop := by cases h <;> assumption

private theorem Served.one {fill sections n m} {y : Pair} {op : PatchedFile.Op (σ := τ)} (h : Serves fill sections n m y.1 y.2 (some op)) :
    Served fill sections n m [y] [op] [(y,some op)] :=
  ⟨rfl,rfl,by simpa using h,by simpa using room h⟩

variable {fill : WriteOperation.Filling} {slots : List (Std.Usize × Std.Usize)} {m : WriteOperation.Image} {map : Slice Std.U8}

/-- One section of an accepted plan. -/
private theorem group (pads : Pads σ τ) (executable : PlanServes.Executable (σ := σ) map slots)
    {x : PlanFiles.File (σ := σ) × PlanSections.Section} {pairs row} (covers : Covers m map x pairs) (each : PlanFiles.Each map none_ x row) :
    ∃ steps, Served fill slots map.val.length m pairs (row.1.map (PlanServes.carry pads)) steps := by
  obtain ⟨data,bytes,plan⟩ := each
  cases covers with
  | absent gone sized =>
    have : row.1 = [] := by
      generalize row.1 = ops, row.2 = places at plan
      cases plan with
      | absent => rfl
      | window _ _ at_ => rw [gone] at at_; cases at_
      | gaps _ _ at_ => rw [gone] at at_; cases at_
      | resize _ _ at_ => rw [gone] at at_; cases at_
      | fields _ mode => exact absurd mode (sized _)
    exact ⟨[],by rw [this]; exact ⟨rfl,rfl,by simp,by simp⟩⟩
  | one placed meant =>
    obtain ⟨op,is,serves⟩ := PlanServes.section_serves (fill := fill) (sections := slots) pads plan (meant data bytes) placed executable
    exact ⟨_,by rw [is]; exact .one serves⟩
  | @sizes writes pairs mode each =>
    have all := PlanServes.fields_serve (fill := fill) (sections := slots) (m := m) pads plan mode
    generalize row.1 = ops at all
    clear plan mode
    generalize writes.val = ws at all each
    induction all generalizing pairs with
    | nil => cases each; exact ⟨[],rfl,rfl,by simp,by simp⟩
    | cons h _ ih =>
      cases each with
      | cons a each =>
        obtain ⟨steps,served⟩ := ih each
        exact ⟨_,(Served.one (h _ _ a.1 a.2.1 a.2.2.1 a.2.2.2)).append served⟩

private theorem all_groups (pads : Pads σ τ) (executable : PlanServes.Executable (σ := σ) map slots)
    {xs : List (PlanFiles.File (σ := σ) × PlanSections.Section)} {rows groups} (each : List.Forall₂ (PlanFiles.Each map none_) xs rows) :
    List.Forall₂ (Covers m map) xs groups → ∃ steps, Served fill slots map.val.length m groups.flatten ((rows.flatMap (·.1)).map (PlanServes.carry pads)) steps := by
  induction each generalizing groups with
  | nil => intro h; cases h; exact ⟨[],rfl,rfl,by simp,by simp⟩
  | cons h _ ih =>
    intro covers
    cases covers with
    | cons a covers =>
      obtain ⟨s,one⟩ := group (fill := fill) pads executable a h
      obtain ⟨t,more⟩ := ih covers
      exact ⟨_,by rw [List.flatten_cons,List.flatMap_cons,List.map_append]; exact one.append more⟩

variable [bald_output_patch_windows.ForeignCalls τ]

/-- **An accepted patch leaves the file of a full link.** `old` and `new` are the full links of the old and the new inputs at the same layout. -/
theorem patch_exact {old new : Written Std.U8} {plan : Plan σ} {out : bald_output_patch_validate.ValidatedPatchPlan (σ := σ)} {groups meta_ rest}
    (keeps : Keeps old new (groups.flatten ++ meta_.toList ++ rest)) (apart : Apart old)
    {map : Slice Std.U8} (full : WriteOperation.Holds map.val.length old.image map)
    (fits : Fits old.image map plan groups meta_ rest) (nothing : Nothing map plan)
    (accepted : bald_output_patch_validate.validate_patch_plan map plan = ok (.Ok out))
    {slack : bald_output_patch_windows.Slack} (fills : WriteOperation.Fills (σ := τ) slack new.fill)
    (executable : PlanServes.Executable (σ := σ) map slack.exec_ranges.val) (pads : Pads σ τ) :
    ∃ file, PatchedFile.apply slack map (out.operations.val.map (PlanServes.carry pads)) = ok file ∧
      PatchedLink.stamped new.zero new.stamp (file.val[·]?) = new.image := by
  obtain ⟨first,repairs,posts,names,rows,meta',a⟩ := PlanFiles.plan_sound accepted
  have f0 := nothing.first _ a.first_
  have r0 := nothing.repairs _ _ a.repairs_
  have clean : alloc.vec.Vec.deref first = none_ := by
    apply Slice.ext; simpa [alloc.vec.Vec.deref,none_] using f0
  have each := a.each
  rw [clean] at each
  obtain ⟨s1,one⟩ := all_groups (fill := new.fill) pads executable each fits.groups
  -- The metadata.
  have two : ∃ s2, Served new.fill slack.exec_ranges.val map.val.length old.image meta_.toList
      ((meta'.toList.map bald_output_patch_validate.ValidatedPatchOperation.Window).map (PlanServes.carry pads)) s2 := by
    have h := fits.metadata
    have g := a.metadata
    cases e : plan.metadata with
    | none =>
      rw [e] at h g
      cases meta_ <;> cases meta' <;> simp only [PlanFiles.Both] at h g
      exact ⟨[],rfl,rfl,by simp,by simp⟩
    | some d =>
      rw [e] at h g
      cases meta_ <;> cases meta' <;> simp only [PlanFiles.Both] at h g
      rename_i y p
      refine ⟨_,.one (.window _ [] ?_ (PlanServes.shows g.windows) (Nat.zero_le _) ?_ ?_ ?_ ?_ h.room g.inside)⟩
      · have no : (fun _ : Nat => False) = Inside [] := by funext k; simp [Inside]
        rw [← no]; exact h.steady
      · exact g.start.trans h.start.symm
      · have := g.stop; have := h.start; have := congrArg List.length h.bytes; change p.output.end.val = _; omega
      · exact g.bytes.trans h.bytes.symm
      · change p.slot.end.val = p.output.end.val; rw [g.slot]
  obtain ⟨s2,two⟩ := two
  have three : Served (τ := τ) new.fill slack.exec_ranges.val map.val.length old.image rest [] (rest.map (·,none)) := by
    refine ⟨by simp [List.map_map,Function.comp_def],by simp [List.filterMap_map],fun s h => ?_,fun s h => ?_⟩ <;>
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
    · obtain ⟨_,window,steady,same⟩ := fits.rest y my
      exact .none window steady same
    · exact (fits.rest y my).1
  have all := (one.append two).append three
  have ops : out.operations.val.map (PlanServes.carry pads) = (s1 ++ s2 ++ rest.map fun y => (y,(none : Option (PatchedFile.Op (σ := τ))))).filterMap fun s => s.2 := by
    rw [all.ops,a.operations,f0,r0,nothing.rewrites]; simp
  rw [ops]
  exact PatchedFile.operations_exact (by rw [all.pairs]; exact keeps) apart all.rooms fills full all.serves

#print axioms patch_exact

end PlanWhole
