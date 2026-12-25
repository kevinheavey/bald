import FrameSections

/-! Bald's own records for the PLT: `write` in `bald-plt-unwind` stores each one of a chain at its place in the file, and the search table gets one row for each. What `place`
returns for one is in [PltRecord](PltRecord.lean). -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_output_apply_eh
open FrameSections (Image bytes lent unbind residual)
namespace FramePlans
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Plan := bald_plt_unwind_types.Plan
abbrev Rows := List (Std.U64 × Std.U64)

/-- The plans that this one leads to. -/
inductive Chain : Option Plan → List Plan → Prop
  | done : Chain none []
  | next {p ps} : Chain p.next ps → Chain (some p) (p :: ps)

theorem chain : ∀ o : Option Plan, ∃ ps, Chain o ps
  | none => ⟨[],.done⟩
  | some (.mk next a b c d e f g h i j k l m n) => by
    obtain ⟨ps,rest⟩ := chain next
    exact ⟨_ :: ps,.next (p := .mk next a b c d e f g h i j k l m n) rest⟩

/-- `place` gives this record for the plan `p`. -/
def Places (eh : bald_layout_script_types.EhFrames (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ)) (sections : Slice (bald_layout_merge_types.OutputSection (σ := σ)))
    (p : Plan) (r : _root_.bald_output_apply_eh.bald_plt_unwind.x86.Placed) : Prop :=
  ∃ code offset, SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index sections p.section = ok code ∧
    bald_address_domains.FileOffset.get osec.offset = ok offset ∧ _root_.bald_output_apply_eh.bald_plt_unwind.x86.place (σ := σ) p eh.base offset osec.addr code.addr = ok (.Ok r)

/-- From `b` to `b'`, these records went to their places, one after another, and `rows` are for them. -/
def Wrote (eh : bald_layout_script_types.EhFrames (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ)) (sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))) :
    List Plan → List Std.U8 → List Std.U8 → Rows → Prop
  | [], b, b', rows => b' = b ∧ rows = []
  | p :: ps, b, b', rows => ∃ r rest, Places eh osec sections p r ∧ p.len.val ≤ 128 ∧ r.at.val+p.len.val ≤ b.length ∧ rows = r.row :: rest ∧
      Wrote eh osec sections ps (b.setSlice! r.at.val (r.bytes.val.take p.len.val)) b' rest

theorem push_val {T : Type} {v w : alloc.vec.Vec T} {x : T} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · simp only [ok.injEq] at h
    subst h; simp
  · simp at h

theorem deref (o : Option Plan) : core.option.Option.as_deref (core.ops.deref.DerefBoxInst bald_plt_unwind_types.Plan) o = ok o := by
  cases o with
  | none => rfl
  | some p => exact Aeneas.Std.bind_ok p _

/-- One record. -/
theorem plan_stored {out out' : Image} {eh : bald_layout_script_types.EhFrames (σ := σ)} {osec : bald_layout_merge_types.OutputSection (σ := σ)}
    {sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))} {rows rows' : alloc.vec.Vec (Std.U64 × Std.U64)} {p : Plan}
    (ran : bald_plt_unwind.write_plan out eh osec sections rows p = ok (.Ok (),out',rows')) :
    ∃ r, Places eh osec sections p r ∧ p.len.val ≤ 128 ∧ r.at.val+p.len.val ≤ (bytes out).length ∧ rows'.val = rows.val ++ [r.row] ∧
      bytes out' = (bytes out).setSlice! r.at.val (r.bytes.val.take p.len.val) := by
  unfold bald_plt_unwind.write_plan at ran
  obtain ⟨code,h1,ran⟩ := unbind ran
  obtain ⟨offset,h2,ran⟩ := unbind ran
  obtain ⟨res,h3,ran⟩ := unbind ran
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,residual] at ran
  | Ok r =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at ran
  obtain ⟨len,h4,ran⟩ := unbind ran
  obtain ⟨cut,h5,ran⟩ := unbind ran
  have width : len.val = p.len.val := by
    simp only [lift,ok.injEq] at h4; subst h4; simp
  have size : r.bytes.val.length = 128 := by simp
  have cut_ : p.len.val ≤ 128 ∧ cut.val = r.bytes.val.take p.len.val := by
    change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := len } r.bytes.to_slice = _ at h5
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h5
    split at h5
    · rename_i le
      have le : len.val ≤ r.bytes.to_slice.val.length := le
      have whole : r.bytes.to_slice.val = r.bytes.val := by simp [Array.to_slice]
      rw [whole,size,width] at le
      simp only [ok.injEq] at h5
      subst h5
      refine ⟨le,?_⟩
      rw [Slice.from_val,whole,width]
      simp [List.slice]
    · simp at h5
  have long_ : (Slice.len cut).val = p.len.val := by
    rw [Slice.len_val]; change cut.val.length = _; rw [cut_.2,List.length_take]; omega
  have spec := Std.Usize.checked_add_bv_spec r.at (Slice.len cut)
  simp only [lift,bind_ok] at ran
  obtain ⟨res,h6,ran⟩ := unbind ran
  cases stop_ : Std.Usize.checked_add r.at (Slice.len cut) with
  | none =>
    rw [stop_] at h6
    simp only [core.option.Option.ok_or_else] at h6
    obtain ⟨e,_,h6⟩ := unbind h6
    simp only [ok.injEq] at h6
    subst h6
    simp [residual] at ran
  | some stop =>
  rw [stop_] at spec h6
  have stop_ : stop.val = r.at.val+p.len.val := by rw [← long_]; exact spec.2.1
  simp only [core.option.Option.ok_or_else,ok.injEq] at h6
  subst h6
  simp only [bind_ok] at ran
  by_cases fits : stop.val ≤ (bytes out).length
  · obtain ⟨s,back,lend,slice,put⟩ := lent out r.at stop (by omega) fits
    have len_ : s.len = cut.len := UScalar.eq_of_val_eq (by
      rw [long_,Slice.len_val]; change s.val.length = _; rw [slice,List.slice_length]; omega)
    simp only [FrameSections.same,lend,bind_ok,uncurry_apply_pair,core.option.Option.ok_or_else_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,
      core.slice.Slice.copy_from_slice,len_,ite_true] at ran
    obtain ⟨rows2,h7,ran⟩ := unbind ran
    simp only [ok.injEq,Prod.mk.injEq,true_and] at ran
    obtain ⟨rfl,rfl⟩ := ran
    refine ⟨r,⟨code,offset,h1,h2,h3⟩,cut_.1,by omega,?_,?_⟩
    · exact push_val h7
    · rw [put cut (by rw [cut_.2,List.length_take]; omega),cut_.2]
  · have none_ : ∃ back, bald_parallel_write.image.ImageMut.get_mut out { start := r.at, «end» := stop } = ok (none,back) := by
      unfold bald_parallel_write.image.ImageMut.get_mut core.slice.index.SliceIndexRangeUsizeSlice.get_mut
      rw [ite_eq_right (fun h => fits h.2)]
      simp only [bind_ok,uncurry_apply_pair]
      exact ⟨_,rfl⟩
    obtain ⟨back,none_⟩ := none_
    simp only [FrameSections.same,none_,bind_ok,uncurry_apply_pair,core.option.Option.ok_or_else_mut] at ran
    obtain ⟨⟨a,b⟩,h7,ran⟩ := unbind ran
    obtain ⟨e,_,h7⟩ := unbind h7
    simp only [ok.injEq,Prod.mk.injEq] at h7
    obtain ⟨rfl,rfl⟩ := h7
    simp [core.result.Result.Insts.CoreOpsTry.branch_mut,residual] at ran

theorem wrote_length {eh : bald_layout_script_types.EhFrames (σ := σ)} {osec : bald_layout_merge_types.OutputSection (σ := σ)}
    {sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))} : ∀ {ps : List Plan} {b b' : List Std.U8} {rows : Rows}, Wrote eh osec sections ps b b' rows → b'.length = b.length
  | [], _, _, _, h => by rw [h.1]
  | _ :: _, _, _, _, ⟨_,_,_,_,_,_,rest⟩ => (wrote_length rest).trans (by simp)

/-- **All records of the chain**, each at its place, with a row for each. -/
theorem plans {out out' : Image} {eh : bald_layout_script_types.EhFrames (σ := σ)} {osec : bald_layout_merge_types.OutputSection (σ := σ)}
    {sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))} {rows rows' : alloc.vec.Vec (Std.U64 × Std.U64)}
    (ran : bald_plt_unwind.write out eh osec sections rows = ok (.Ok (),out',rows')) :
    ∃ ps new, Chain eh.generated ps ∧ rows'.val = rows.val ++ new ∧ Wrote eh osec sections ps (bytes out) (bytes out') new := by
  obtain ⟨ps,are⟩ := chain eh.generated
  have go : ∀ {ps : List Plan} {o : Option Plan}, Chain o ps → ∀ {out : Image} {rows : alloc.vec.Vec (Std.U64 × Std.U64)},
      bald_plt_unwind.write_loop o out eh.input_type eh.input_align_power eh.frags eh.size eh.fde_count eh.base eh.unsorted eh.wide_hdr eh.table eh.header_proof eh.generated eh.input
        eh.count_estimated eh.header_implied osec sections rows = ok (.Ok (),out',rows') →
      ∃ new, rows'.val = rows.val ++ new ∧ Wrote eh osec sections ps (bytes out) (bytes out') new := by
    intro ps o are
    induction are with
    | done =>
      intro out rows ran
      unfold bald_plt_unwind.write_loop at ran
      rw [LoopRounds.last (y := ((.Ok (),out,rows) : core.result.Result Unit anyhow.Error × Image × alloc.vec.Vec (Std.U64 × Std.U64))) (by rfl)] at ran
      simp only [ok.injEq,Prod.mk.injEq,true_and] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact ⟨[],by simp,rfl,rfl⟩
    | @next p ps _ ih =>
      intro out rows ran
      unfold bald_plt_unwind.write_loop at ran
      rw [loop.eq_1] at ran
      obtain ⟨step,h,ran⟩ := unbind ran
      simp only [bald_plt_unwind.write_loop.body] at h
      obtain ⟨⟨r,out1,rows1⟩,h1,h⟩ := unbind h
      cases r with
      | Err e =>
        simp only [uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,residual,ok.injEq] at h
        subst h
        simp at ran
      | Ok u =>
        simp only [uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        obtain ⟨cur,h2,h⟩ := unbind h
        rw [deref] at h2
        simp only [ok.injEq] at h h2
        subst h h2
        obtain ⟨r,places,small,fits,rows_,put⟩ := plan_stored h1
        obtain ⟨new,is,rest⟩ := ih ran
        exact ⟨r.row :: new,by rw [is,rows_]; simp,r,new,places,small,fits,rfl,by rw [← put]; exact rest⟩
  unfold bald_plt_unwind.write at ran
  simp only [deref,bind_ok] at ran
  obtain ⟨⟨a,b,c⟩,loop_,h⟩ := unbind ran
  simp only [uncurry_apply_pair,ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  obtain ⟨new,a,b⟩ := go are loop_
  exact ⟨ps,new,are,a,b⟩

#print axioms plan_stored
#print axioms plans
end FramePlans
