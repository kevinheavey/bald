import Straight
import InputCachePatchPlan

/-! **The output part that a plan has for one section.** `restored` makes it for a section that keeps its size and what relocations
cover, and `grown` for one that changes in its slot. These are two parts of `build_patch_file`. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open bald_input_cache_patch_plan.bald_input_patch_compare (Comparison)
namespace PlanParts
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Record := bald_input_cache_fingerprint.PatchBlobView
abbrev Id := bald_input_types.SectionId
abbrev Fresh := bald_input_fingerprint.SecFp

omit [Foreign σ] [Calls σ] in
/-- A sum of offsets that returned, with and without overflow checks. -/
theorem sum {a b x : Std.Usize} {r : Result Std.Usize} (h : r = ok x) (added : r = a + b ∨ r = lift (a.wrapping_add b)) :
    x.val = (a.val + b.val) % UScalar.size .Usize := by
  rcases added with rfl | rfl
  · have := UScalar.add_equiv a b
    rw [h] at this
    rw [← this.2.1]
    exact (Nat.mod_eq_of_lt (by rw [UScalar.size]; exact x.hBounds)).symm
  · obtain rfl := ok_injective h
    exact Std.Usize.wrapping_add_val_eq a b

theorem got {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem otherwise {β : Type} {c : Prop} [Decidable c] {b : Result (Option β)} {y : β} (h : (if c then ok none else b) = ok (some y)) : ¬ c ∧ b = ok (some y) := by
  by_cases x : c
  · rw [ite_eq_left x] at h; simp at h
  · rw [ite_eq_right x] at h; exact ⟨x,h⟩
theorem if_so {β : Type} {c : Prop} [Decidable c] {a : Result (Option β)} {y : β} (h : (if c then a else ok none) = ok (some y)) : c ∧ a = ok (some y) := by
  by_cases x : c
  · rw [ite_eq_left x] at h; exact ⟨x,h⟩
  · rw [ite_eq_right x] at h; simp at h

/-- Go on behind one step, which returned. -/
macro "step_" run:ident "as" x:rintroPat e:ident : tactic => `(tactic| (
  obtain ⟨y,ey,next⟩ := got $run
  clear $run
  have $run := next
  clear next
  revert $run ey
  revert y
  rintro $x $e:ident $run:ident))

/-- Go on behind a `?` on an option: there was a value. -/
macro "asked" run:ident "as" x:ident e:ident : tactic => `(tactic| (
  step_ $run as o $e
  rcases o with _ | $x <;> (step_ $run as c ec; have ec := ok_injective ec; subst ec; dsimp only at $run:ident)
  on_goal 1 => exact absurd (show ok none = _ from $run) (by simp)))

/-- A `?` hands on the failure that stopped it. -/
theorem refused {α ε : Type} {e : ε} {r : core.result.Result α ε}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame ε) (.Err e) = ok r) : r = .Err e := by
  simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from] using h.symm

/-- Go on behind a `?` on a result. The first goal is that of the failure. -/
macro "went" run:ident "by" u:ident : tactic => `(tactic| (
  rcases $u:ident with $u:ident | f <;> (step_ $run as c ec; have ec := ok_injective ec; subst ec; dsimp only at $run:ident)
  on_goal 2 => (step_ $run as c ec; have ec := refused ec; subst ec)
  swap))

/-- Go on behind a `?` on an option that stands for a failure if it has no value. The first goal is that of the failure. -/
macro "tried" run:ident "as" x:ident e:ident : tactic => `(tactic| (
  step_ $run as o $e
  step_ $run as r er
  rcases o with _ | $x <;> (
    have er := ok_injective er; subst er; step_ $run as c ec; have ec := ok_injective ec; subst ec; dsimp only at $run:ident)
  on_goal 1 => (step_ $run as c ec; have ec := refused ec; subst ec)))

/-- The deletions that the last full link made in a section. -/
def deleted (pb : Record) (s : Id) := std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket Id) bald_input_types.SectionId.Insts.CoreCmpEq pb.deletions s

/-- How a section of the same size is copied: the parts that differ, if the comparison listed them, or all of it. -/
def copied (w : bald_input_patch_spans.union.WindowUnion) : Comparison → PatchMode
  | .Gaps copies => .Gaps copies 0#u64
  | _ => .Window w 0#u64

/-- **A section that keeps its size.** The part has the place that the old link gave the section and the new input's bytes. Its size in the output is
that of the input, unless the link deletes code from it. -/
theorem restored_sound {pb : Record} {s : Id} {sec : Fresh} {out_off job : Std.U64} {w c} {incremental : Bool} {o : OutputPatch}
    (run : restored pb s sec (out_off,job) (w,c) incremental = ok (some o)) :
    o.out_off = some out_off ∧ o.src_off = sec.body.offset ∧
    ((deleted pb s = ok none ∧ o.size.val = sec.body.len.val ∧ o.mode = copied w c ∧
        (job.val = sec.body.len.val ∨ incremental = true ∧ pb.incremental = true ∧ ∃ slot,
          bald_incremental_slots.checked_incremental_slot job = ok (some slot) ∧ bald_incremental_slots.checked_incremental_slot o.size = ok (some slot))) ∨
      ∃ dels windows copies, deleted pb s = ok (some dels) ∧ bald_input_patch_spans.union.WindowUnion.into_explicit w = ok windows ∧
        bald_input_patch_spans.gap_copies (alloc.vec.Vec.deref windows) (alloc.vec.Vec.deref dels) sec.body.len = ok (some copies) ∧
        o.size = job ∧ o.mode = .Gaps copies 0#u64) := by
  unfold restored at run
  dsimp only at run
  obtain ⟨d,ed,run⟩ := got run
  have wide : (UScalar.cast .U64 sec.body.len).val = sec.body.len.val := by simp
  have plain : ∀ {o}, restore sec out_off w c = ok o → o.out_off = some out_off ∧ o.src_off = sec.body.offset ∧ o.size = UScalar.cast .U64 sec.body.len ∧ o.mode = copied w c := by
    intro o e
    cases c <;> (simp [restore,lift] at e; subst e; exact ⟨rfl,rfl,rfl,rfl⟩)
  cases d with
  | none =>
    dsimp only at run
    obtain ⟨l,el,run⟩ := got run
    obtain rfl := ok_injective el
    by_cases same : job = UScalar.cast .U64 sec.body.len
    · simp [same] at run
      obtain ⟨q,eq_,run⟩ := got run
      obtain rfl := Option.some.inj (ok_injective run)
      obtain ⟨a,b,z,m⟩ := plain eq_
      exact ⟨a,b,.inl ⟨ed,by rw [z,wide],m,.inl (by rw [same,wide])⟩⟩
    · simp only [bne_iff_ne,ne_eq,same,not_false_eq_true,ite_true] at run
      split at run
      · split at run
        · rename_i inc now
          obtain ⟨_,_,run⟩ := got run
          obtain ⟨_,_,run⟩ := got run
          obtain ⟨_,_,run⟩ := got run
          obtain ⟨_,_,run⟩ := got run
          split at run
          · asked run as x ex
            obtain ⟨l,el,run⟩ := got run
            obtain rfl := ok_injective el
            asked run as y ey
            split at run
            · rename_i eq'
              subst eq'
              obtain ⟨q,eq_,run⟩ := got run
              obtain rfl := Option.some.inj (ok_injective run)
              obtain ⟨a,b,z,m⟩ := plain eq_
              exact ⟨a,b,.inl ⟨ed,by rw [z,wide],m,.inr ⟨now,inc,_,ex,by rw [z]; exact ey⟩⟩⟩
            · simp at run
          · simp at run
        · simp at run
      · simp at run
  | some dels =>
    dsimp only at run
    obtain ⟨ws,ew,run⟩ := got run
    obtain ⟨_,_,run⟩ := got run
    obtain ⟨_,_,run⟩ := got run
    obtain ⟨_,_,run⟩ := got run
    obtain ⟨_,_,run⟩ := got run
    asked run as rest _e
    split at run
    · simp at run
    · asked run as g eg
      obtain rfl := Option.some.inj (ok_injective run)
      exact ⟨rfl,rfl,.inr ⟨dels,ws,g,ed,ew,eg,rfl,rfl⟩⟩

private theorem slot_of {x y : Std.U64} (h : ¬ (x != y) = true) : x = y := by simp only [bne_iff_ne,ne_eq,Decidable.not_not] at h; exact h

theorem sized {v : alloc.vec.Vec Std.U32} {i : Std.Usize} {x : Std.U32} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i = ok x) :
    v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize] at h
  cases e : v.val[i.val]? with
  | none => simp [e] at h
  | some y => simp [e] at h; rw [h]

/-- The bytes of a section's relocation records in the file `data`. -/
def Table (data : Slice Std.U8) (records : Option bald_input_fingerprint.RelaRecords) (rela : Slice Std.U8) : Prop := match records with
  | none => rela.val = []
  | some r => bald_input_fingerprint.RelaRecords.bytes r data = ok (some rela)

/-- **A section that changes in its slot.** The old size, the size in the output and the new size all have the slot `slot`. The transplants are those of
`prepare_with_body`, for the recorded relocations, the new ones and the new bytes. The new relocations go where the cache has the recorded ones, which take
as many bytes. -/
theorem grown_sound {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data output : Slice Std.U8} {i : Std.Usize} {s : Id} {sec : Fresh}
    {out_off job : Std.U64} {blob : Std.Usize} {g : Grown} (run : grown pb fp data (i,s,sec) (out_off,job) blob output = ok (some g)) :
    ∃ (size : Std.U32) (slot : Std.U64) (old : bald_input_cache_fingerprint.PatchBlobSpan) (rela body : Slice Std.U8) (same : Bool)
        (plan : bald_input_cache_patch_plan.bald_input_patch_relocs.Plan) (at_ : Std.Usize) (copy : alloc.vec.Vec Std.U8),
      pb.incremental = true ∧ pb.sizes.val[i.val]? = some size ∧
      bald_incremental_slots.checked_incremental_slot (UScalar.cast .U64 size) = ok (some slot) ∧ bald_incremental_slots.checked_incremental_slot job = ok (some slot) ∧
      bald_incremental_slots.checked_incremental_slot (UScalar.cast .U64 sec.body.len) = ok (some slot) ∧
      bald_input_cache_fingerprint.PatchBlobView.relocation_snapshot pb s = ok (some old) ∧
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨sec.body.offset,at_⟩ = ok (some body) ∧ at_.val = sec.body.offset.val + sec.body.len.val ∧
      bald_input_cache_patch_plan.bald_input_patch_relocs.prepare_with_body ⟨fp.arch,UScalar.cast .U32 i,blob,UScalar.cast .U64 size,UScalar.cast .U64 sec.body.len,slot,same,sec.alloc⟩
        old.bytes rela body = ok (some plan) ∧
      ∃ snap, g.output = ⟨some out_off,UScalar.cast .U64 size,sec.body.offset,.Resize (UScalar.cast .U64 sec.body.len) slot plan.transplants snap copy⟩ ∧
        g.route_changes = plan.route_changes ∧
        snap.val = (blob.val + old.offset.val) % UScalar.size .Usize ∧ copy.val = rela.val ∧ rela.len = old.bytes.len ∧ Table data sec.rela rela := by
  unfold grown at run
  dsimp only at run
  obtain ⟨inc,run⟩ := if_so run
  step_ run as _ _a
  step_ run as _ _a
  step_ run as _ _a
  obtain ⟨_,run⟩ := otherwise run
  step_ run as size es
  step_ run as w ew
  obtain rfl := ok_injective ew
  asked run as slot a1
  asked run as _x _a
  step_ run as _ _a
  asked run as _x _a
  asked run as _x _a
  step_ run as _ _a
  asked run as _x _a
  asked run as _x _a
  -- The bytes behind the section and the filling.
  step_ run as _ _a
  step_ run as _ _a
  step_ run as _ _a
  step_ run as _ _a
  step_ run as _ _a
  step_ run as _ _a
  step_ run as _ _a
  step_ run as ⟨_,_⟩ _a
  step_ run as _ _a
  step_ run as _ _a
  step_ run as tail_ _a
  asked run as slot1 a2
  obtain ⟨e1,run⟩ := otherwise run
  obtain rfl := slot_of e1
  step_ run as w ew
  obtain rfl := ok_injective ew
  asked run as slot2 a3
  obtain ⟨e2,run⟩ := otherwise run
  obtain rfl := slot_of e2
  asked run as old eo
  step_ run as empty _a
  -- The end is the same with and without relocations.
  have rest {rela : Slice Std.U8} {off : Result Std.Usize} (added : off = blob + old.offset ∨ off = lift (blob.wrapping_add old.offset)) (len : rela.len = old.bytes.len)
      (table : Table data sec.rela rela) (run : (do
      let i12 ← lift (UScalar.cast .U32 i)
      let i13 ← lift (UScalar.cast .U64 sec.body.len)
      let i14 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash i
      let o10 ← lift (Usize.checked_add sec.body.offset sec.body.len)
      let cf10 ← core.option.Try.branch o10
      match cf10 with
      | core.ops.control_flow.ControlFlow.Continue val9 =>
        let o11 ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨sec.body.offset,val9⟩
        let cf11 ← core.option.Try.branch o11
        match cf11 with
        | core.ops.control_flow.ControlFlow.Continue val10 =>
          let o12 ← bald_input_cache_patch_plan.bald_input_patch_relocs.prepare_with_body ⟨fp.arch,i12,blob,UScalar.cast .U64 size,i13,slot2,sec.winhash = i14,sec.alloc⟩ old.bytes rela val10
          let cf12 ← core.option.Try.branch o12
          match cf12 with
          | core.ops.control_flow.ControlFlow.Continue val11 =>
            let i15 ← lift (UScalar.cast .U64 sec.body.len)
            let i16 ← off
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 rela
            ok (some (Grown.mk ⟨some out_off,UScalar.cast .U64 size,sec.body.offset,.Resize i15 slot2 val11.transplants i16 v⟩ tail_ val11.route_changes))
          | core.ops.control_flow.ControlFlow.Break r => core.option.FromResidual.from_residual Grown r
        | core.ops.control_flow.ControlFlow.Break r => core.option.FromResidual.from_residual Grown r
      | core.ops.control_flow.ControlFlow.Break r => core.option.FromResidual.from_residual Grown r) = ok (some g)) :
      ∃ (body : Slice Std.U8) (same : Bool) (plan : bald_input_cache_patch_plan.bald_input_patch_relocs.Plan) (at_ : Std.Usize) (copy : alloc.vec.Vec Std.U8),
        core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨sec.body.offset,at_⟩ = ok (some body) ∧ at_.val = sec.body.offset.val + sec.body.len.val ∧
        bald_input_cache_patch_plan.bald_input_patch_relocs.prepare_with_body ⟨fp.arch,UScalar.cast .U32 i,blob,UScalar.cast .U64 size,UScalar.cast .U64 sec.body.len,slot2,same,sec.alloc⟩
          old.bytes rela body = ok (some plan) ∧
        ∃ snap, g.output = ⟨some out_off,UScalar.cast .U64 size,sec.body.offset,.Resize (UScalar.cast .U64 sec.body.len) slot2 plan.transplants snap copy⟩ ∧
          g.route_changes = plan.route_changes ∧ snap.val = (blob.val + old.offset.val) % UScalar.size .Usize ∧ copy.val = rela.val ∧ rela.len = old.bytes.len ∧
          Table data sec.rela rela := by
    step_ run as w ew
    obtain rfl := ok_injective ew
    step_ run as w ew
    obtain rfl := ok_injective ew
    step_ run as _ _a
    asked run as at_ ea
    asked run as body eb
    asked run as plan ep
    step_ run as w ew
    obtain rfl := ok_injective ew
    step_ run as snap es
    step_ run as copy ec
    obtain rfl := Option.some.inj (ok_injective run)
    have copied : copy.val = rela.val := by
      obtain ⟨v,e,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 rela (fun _ _ => rfl))
      obtain rfl := ok_injective (ec.symm.trans e)
      rw [same]; rfl
    have sum := Usize.checked_add_bv_spec sec.body.offset sec.body.len
    rw [ok_injective ea] at sum
    exact ⟨body,_,plan,at_,copy,eb,sum.2.1,ep,snap,rfl,rfl,PlanParts.sum es added,copied,len,table⟩
  have length {a b : Std.Usize} (h : ¬ (a != b) = true) : b = a := by simp only [bne_iff_ne,ne_eq,Decidable.not_not] at h; exact h.symm
  have nothing {x : Slice Std.U8} (h : lift (Std.Array.to_slice (Std.Array.empty Std.U8)) = ok x) : x.val = [] := by rw [← ok_injective h]; rfl
  cases empty with
  | true =>
    rw [ite_eq_left rfl] at run
    obtain ⟨_,run⟩ := otherwise run
    cases h : sec.rela with
    | none =>
      rw [h] at run; dsimp only at run
      step_ run as x ex
      obtain ⟨len,run⟩ := otherwise run
      obtain ⟨body,same,plan,at_,copy,e⟩ := rest (by simp) (length len) (by rw [h]; exact nothing ex) run
      rw [h] at e
      exact ⟨size,slot2,old,_,body,same,plan,at_,copy,inc,sized es,a1,a2,a3,eo,e⟩
    | some r =>
      rw [h] at run; dsimp only at run
      asked run as x ex
      obtain ⟨len,run⟩ := otherwise run
      obtain ⟨body,same,plan,at_,copy,e⟩ := rest (by simp) (length len) (by rw [h]; exact ex) run
      rw [h] at e
      exact ⟨size,slot2,old,_,body,same,plan,at_,copy,inc,sized es,a1,a2,a3,eo,e⟩
  | false =>
    rw [ite_eq_right (by simp)] at run
    cases h : sec.rela with
    | none =>
      rw [h] at run; dsimp only at run
      step_ run as x ex
      obtain ⟨len,run⟩ := otherwise run
      obtain ⟨body,same,plan,at_,copy,e⟩ := rest (by simp) (length len) (by rw [h]; exact nothing ex) run
      rw [h] at e
      exact ⟨size,slot2,old,_,body,same,plan,at_,copy,inc,sized es,a1,a2,a3,eo,e⟩
    | some r =>
      rw [h] at run; dsimp only at run
      asked run as x ex
      obtain ⟨len,run⟩ := otherwise run
      obtain ⟨body,same,plan,at_,copy,e⟩ := rest (by simp) (length len) (by rw [h]; exact ex) run
      rw [h] at e
      exact ⟨size,slot2,old,_,body,same,plan,at_,copy,inc,sized es,a1,a2,a3,eo,e⟩

#print axioms restored_sound
#print axioms grown_sound

end PlanParts
