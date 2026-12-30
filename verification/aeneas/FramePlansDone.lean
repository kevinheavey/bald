import FramePlans

/-! `write` of `bald-plt-unwind` stores each record that has a place in the file. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_output_apply_eh
open FrameSections (Image bytes lent)
open FramePlans (Plan Rows Chain Places deref)
namespace FramePlansDone
variable {σ : Type} [Foreign σ] [Calls σ]
variable {eh : bald_layout_script_types.EhFrames (σ := σ)} {osec : bald_layout_merge_types.OutputSection (σ := σ)} {sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))}

theorem push_ok {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Std.Usize.max) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w,run⟩ : ∃ w, alloc.vec.Vec.push v x = ok w := by
    unfold alloc.vec.Vec.push
    simp only
    split
    · exact ⟨_,rfl⟩
    · rename_i no; exact absurd (by scalar_tac) no
  exact ⟨w,run,FramePlans.push_val run⟩

/-- One record. -/
theorem plan_stores {out : Image} {rows : alloc.vec.Vec (Std.U64 × Std.U64)} {p : Plan} {r} (places : Places eh osec sections p r) (small : p.len.val ≤ 128)
    (fits : r.at.val+p.len.val ≤ (bytes out).length) (few : rows.val.length < Std.Usize.max) :
    ∃ out' rows', bald_plt_unwind.write_plan out eh osec sections rows p = ok (.Ok (),out',rows') ∧ rows'.val = rows.val ++ [r.row] ∧
      bytes out' = (bytes out).setSlice! r.at.val (r.bytes.val.take p.len.val) := by
  obtain ⟨code,offset,h1,h2,h3⟩ := places
  have size : r.bytes.val.length = 128 := by simp
  have top := out.bytes.ptr.property
  obtain ⟨len,width⟩ : ∃ len : Std.Usize, len = core.convert.num.FromUsizeU8.from p.len ∧ len.val = p.len.val := ⟨_,rfl,by simp⟩
  have whole : r.bytes.to_slice.val = r.bytes.val := by simp [Array.to_slice]
  obtain ⟨cut,h5,cut_⟩ : ∃ cut, core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := len } r.bytes.to_slice = ok cut ∧ cut.val = r.bytes.val.take p.len.val := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
    split
    · refine ⟨_,rfl,?_⟩
      rw [Slice.from_val,whole,width.2]
      simp [List.slice]
    · rename_i no
      exact absurd (show len.val ≤ r.bytes.to_slice.val.length by rw [whole,size]; omega) no
  have long_ : (Slice.len cut).val = p.len.val := by
    rw [Slice.len_val]; change cut.val.length = _; rw [cut_,List.length_take]; omega
  obtain ⟨stop,go,stop_⟩ : ∃ m, Std.Usize.checked_add r.at (Slice.len cut) = some m ∧ m.val = r.at.val+p.len.val := by
    have spec := Std.Usize.checked_add_bv_spec r.at (Slice.len cut)
    cases e : Std.Usize.checked_add r.at (Slice.len cut) with
    | none => rw [e] at spec; have : Std.Usize.max < r.at.val+(Slice.len cut).val := spec; simp only [bytes] at fits; omega
    | some m => rw [e] at spec; exact ⟨m,rfl,by rw [← long_]; exact spec.2.1⟩
  obtain ⟨s,back,lend,slice,put⟩ := lent out r.at stop (by omega) (by omega)
  have len_ : s.len = cut.len := UScalar.eq_of_val_eq (by
    rw [long_,Slice.len_val]; change s.val.length = _; rw [slice,List.slice_length]; omega)
  obtain ⟨rows',pushed,rows_⟩ := push_ok rows r.row few
  refine ⟨back cut,rows',?_,rows_,by rw [put cut (by rw [cut_,List.length_take]; omega),cut_]⟩
  unfold bald_plt_unwind.write_plan
  have index : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) r.bytes { «end» := len } = ok cut := h5
  simp only [h1,h2,h3,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lift,← width.1,index,go,core.option.Option.ok_or_else,
    FrameSections.same,lend,uncurry_apply_pair,core.option.Option.ok_or_else_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,
    core.slice.Slice.copy_from_slice,len_,ite_true,pushed]

/-- **All records of a chain**, whose places are `rs`. -/
theorem stores : ∀ {ps : List Plan} {o : Option Plan}, Chain o ps → ∀ {out : Image} {rows : alloc.vec.Vec (Std.U64 × Std.U64)} {rs},
    List.Forall₂ (fun p r => Places eh osec sections p r ∧ p.len.val ≤ 128 ∧ r.at.val+p.len.val ≤ (bytes out).length) ps rs → rows.val.length+ps.length ≤ Std.Usize.max →
    ∃ out' rows', bald_plt_unwind.write_loop o out eh.input_type eh.input_align_power eh.frags eh.size eh.fde_count eh.base eh.unsorted eh.wide_hdr eh.table eh.header_proof
      eh.generated eh.input eh.count_estimated eh.header_implied osec sections rows = ok (.Ok (),out',rows') ∧ rows'.val = rows.val ++ rs.map (·.row) ∧
      bytes out' = (ps.zip rs).foldl (fun b x => b.setSlice! x.2.at.val (x.2.bytes.val.take x.1.len.val)) (bytes out) := by
  intro ps o are
  induction are with
  | done =>
    intro out rows rs all _
    cases all
    refine ⟨out,rows,?_,by simp,rfl⟩
    unfold bald_plt_unwind.write_loop
    rw [LoopRounds.last (y := ((.Ok (),out,rows) : core.result.Result Unit anyhow.Error × Image × alloc.vec.Vec (Std.U64 × Std.U64))) (by rfl)]
  | @next p ps _ ih =>
    intro out rows rs all few
    cases all with
    | @cons _ r _ rs one rest =>
    obtain ⟨places,small,fits⟩ := one
    simp only [List.length_cons] at few
    obtain ⟨out1,rows1,ran,rows_,put⟩ := plan_stores (out := out) (rows := rows) places small fits (by omega)
    have same : (bytes out1).length = (bytes out).length := by rw [put]; simp
    obtain ⟨out',rows',ran',rows_',put'⟩ := ih (out := out1) (rows := rows1) (rs := rs) (rest.imp fun _ _ h => ⟨h.1,h.2.1,by rw [same]; exact h.2.2⟩) (by rw [rows_]; simp; omega)
    refine ⟨out',rows',?_,by rw [rows_',rows_]; simp,by rw [put',put]; rfl⟩
    have step : bald_plt_unwind.write_loop.body eh.input_type eh.input_align_power eh.frags eh.size eh.fde_count eh.base eh.unsorted eh.wide_hdr eh.table eh.header_proof
        eh.generated eh.input eh.count_estimated eh.header_implied osec sections (some p) out rows = ok (cont (p.next,out1,rows1)) := by
      simp only [bald_plt_unwind.write_loop.body,ran,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,deref]
    unfold bald_plt_unwind.write_loop at ran' ⊢
    rw [loop.eq_1]
    simp only [step,bind_ok]
    exact ran'

theorem plans_written {ps : List Plan} (chain : Chain eh.generated ps) {out : Image} {rows : alloc.vec.Vec (Std.U64 × Std.U64)} {rs}
    (all : List.Forall₂ (fun p r => Places eh osec sections p r ∧ p.len.val ≤ 128 ∧ r.at.val+p.len.val ≤ (bytes out).length) ps rs) (few : rows.val.length+ps.length ≤ Std.Usize.max) :
    ∃ out' rows', bald_plt_unwind.write out eh osec sections rows = ok (.Ok (),out',rows') ∧ rows'.val = rows.val ++ rs.map (·.row) ∧
      bytes out' = (ps.zip rs).foldl (fun b x => b.setSlice! x.2.at.val (x.2.bytes.val.take x.1.len.val)) (bytes out) := by
  obtain ⟨out',rows',ran,a,b⟩ := stores chain all few
  refine ⟨out',rows',?_,a,b⟩
  unfold bald_plt_unwind.write
  simp only [deref,bind_ok,ran,uncurry_apply_pair]

#print axioms plans_written
end FramePlansDone
