import FrameSections

/-! What `attach_one` in `bald-plt-unwind` adds to the layout for one section with entries: a plan behind the records so far, before the end mark. The plan comes from `describe`,
which gets the place of a header of the inputs only if that one has the usual bytes and no relocations. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_output_apply_eh
open FrameSections (unbind residual)
namespace FrameAdded
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Plan := bald_plt_unwind_types.Plan
abbrev Frag := bald_layout_script_types.Frag (σ := σ)
abbrev Frames := bald_layout_script_types.EhFrames (σ := σ)
abbrev File := bald_input_types.ObjectFile (σ := σ)

/-- What a round has to give: it ends the loop with `P`, or keeps `I` and makes `m` smaller. -/
def Round {α β : Type} (P : β → Prop) (I : α → Prop) (m : α → Nat) (x : α) : ControlFlow α β → Prop
  | .cont y => I y ∧ m y < m x
  | .done b => P b

/-- A loop only ends in states with `P`, if `m` gets smaller in each round. -/
theorem ends {α β : Type} {body : α → Result (ControlFlow α β)} (P : β → Prop) (I : α → Prop) (m : α → Nat)
    (round : ∀ x r, I x → body x = ok r → Round P I m x r) : ∀ (n : Nat) x b, m x ≤ n → I x → loop body x = ok b → P b := by
  intro n
  induction n with
  | zero =>
    intro x b le inv ran
    rw [loop.eq_1] at ran
    obtain ⟨r,h,ran⟩ := unbind ran
    have := round x r inv h
    cases r with
    | cont y => have : I y ∧ m y < m x := this; omega
    | done y => simp only [ok.injEq] at ran; subst ran; exact this
  | succ n ih =>
    intro x b le inv ran
    rw [loop.eq_1] at ran
    obtain ⟨r,h,ran⟩ := unbind ran
    have := round x r inv h
    cases r with
    | cont y =>
      have : I y ∧ m y < m x := this
      exact ih y b (by omega) this.1 ran
    | done y => simp only [ok.injEq] at ran; subst ran; exact this

/-- The header `frag` has the bytes `usual` in its input, and no relocation is in it. -/
def Picked (eh : Frames (σ := σ)) (files : Slice (File (σ := σ))) (usual : List Std.U8) (frag : Frag (σ := σ)) : Prop :=
  ∃ fi n file si m raw rs it j, bald_input_types.InputSectionId.file frag.section = ok fi ∧ bald_input_types.FileId.index fi = ok n ∧ Slice.index_usize files n = ok file ∧
    bald_input_types.InputSectionId.section frag.section = ok si ∧ bald_input_types.SectionId.index si = ok m ∧ bald_input_types.ObjectFile.section_bytes file m = ok (.Ok raw) ∧
    (bald_layout_script_types.EhFrames.rewrite_record eh frag.out_off = ok none →
      frag.in_off.val+frag.len.val ≤ raw.val.length ∧ (raw.val.drop frag.in_off.val).take frag.len.val = usual) ∧
    bald_input_types.ObjectFile.relas_for file m = ok (.Ok rs) ∧ bald_reloc_records.Relocations.iter rs = ok it ∧
    core.iter.traits.iterator.Iterator.any.default bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela
      bald_plt_unwind.attach_one.closure_3.Insts.CoreOpsFunctionFnMutTupleRelaBool it frag = ok (false,j)

/-- `describe` gave this plan, with the header at `cie` if there is one, and it fits behind the records so far. -/
structure Added (plan : Plan) (entries : _root_.bald_output_apply_eh.bald_plt_unwind.x86.Entries) (cie : Option Std.U64) (count : Std.Usize) (r : Std.U64 × Std.Usize × Plan) : Prop where
  described : _root_.bald_output_apply_eh.bald_plt_unwind.x86.describe (σ := σ) plan cie entries = ok (.Ok (),r.2.2)
  size : r.1.val = r.2.2.offset.val+r.2.2.len.val+4
  count : r.2.1.val = count.val+1

/-- The end of the function, which is there twice. -/
def finish (plan : Plan) (entries : _root_.bald_output_apply_eh.bald_plt_unwind.x86.Entries) (cie : Option Std.U64) (size : Std.U64) (count : Std.Usize) :
    Result (ControlFlow (core.slice.iter.Iter (Frag (σ := σ))) (Std.U64 × Std.Usize × Plan × Option (core.result.Result Unit anyhow.Error))) := do
  let (r, plan1) ← _root_.bald_output_apply_eh.bald_plt_unwind.x86.describe (σ := σ) plan cie entries
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i7 ← lift (core.convert.num.FromU64U8.from plan1.len)
    let o4 ← lift (U64.checked_add plan1.offset i7)
    let o5 ← core.option.Option.and_then bald_plt_unwind.attach_one.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64 o4 ()
    let r1 ← core.option.Option.ok_or_else bald_plt_unwind.attach_one.closure_5.Insts.CoreOpsFunctionFnOnceTupleError o5 ()
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o6 ← lift (Usize.checked_add count 1#usize)
      let r2 ← core.option.Option.ok_or_else bald_plt_unwind.attach_one.closure_6.Insts.CoreOpsFunctionFnOnceTupleError o6 ()
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 => ok (done (val, val1, plan1, none))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
        ok (done (val, count, plan1, some r3))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
      ok (done (size, count, plan1, some r2))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
    ok (done (size, count, plan1, some r1))

theorem sum64 {a b z : Std.U64} (h : U64.checked_add a b = some z) : z.val = a.val+b.val := by
  have := Std.U64.checked_add_bv_spec a b
  rw [h] at this
  simpa using this.2.1

theorem sumSize {a b z : Std.Usize} (h : Usize.checked_add a b = some z) : z.val = a.val+b.val := by
  have := Std.Usize.checked_add_bv_spec a b
  rw [h] at this
  simpa using this.2.1

theorem finished {plan : Plan} {entries : _root_.bald_output_apply_eh.bald_plt_unwind.x86.Entries} {cie : Option Std.U64} {size : Std.U64} {count : Std.Usize} {r}
    (ran : finish (σ := σ) plan entries cie size count = ok r) : ∃ b, r = .done b ∧ (b.2.2.2 = none → Added (σ := σ) plan entries cie count (b.1,b.2.1,b.2.2.1)) ∧ ∀ u, b.2.2.2 ≠ some (.Ok u) := by
  unfold finish at ran
  obtain ⟨⟨a,plan1⟩,described,ran⟩ := unbind ran
  cases a with
  | Err e =>
    simp only [uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,residual,ok.injEq] at ran
    exact ⟨_,ran.symm,(fun h => by cases h),fun _ h => by cases h⟩
  | Ok u =>
    simp only [uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift] at ran
    cases first : U64.checked_add plan1.offset (core.convert.num.FromU64U8.from plan1.len) with
    | none =>
      rw [first] at ran
      obtain ⟨o,h,ran⟩ := unbind ran
      simp only [core.option.Option.and_then,ok.injEq] at h; subst h
      obtain ⟨b,h,ran⟩ := unbind ran
      obtain ⟨e,_,h⟩ := unbind h
      simp only [ok.injEq] at h; subst h
      simp only [bind_ok,residual,ok.injEq] at ran
      exact ⟨_,ran.symm,(fun h => by cases h),fun _ h => by cases h⟩
    | some z =>
      simp only [first,core.option.Option.and_then] at ran
      obtain ⟨o,h,ran⟩ := unbind ran
      have h : o = U64.checked_add z 4#u64 := by
        simpa [bald_plt_unwind.attach_one.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64,
          bald_plt_unwind.attach_one.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once] using h.symm
      subst h
      cases second : U64.checked_add z 4#u64 with
      | none =>
        rw [second] at ran
        obtain ⟨b,h,ran⟩ := unbind ran
        obtain ⟨e,_,h⟩ := unbind h
        simp only [ok.injEq] at h; subst h
        simp only [bind_ok,residual,ok.injEq] at ran
        exact ⟨_,ran.symm,(fun h => by cases h),fun _ h => by cases h⟩
      | some total =>
        simp only [second,core.option.Option.ok_or_else,bind_ok] at ran
        cases third : Usize.checked_add count 1#usize with
        | none =>
          rw [third] at ran
          obtain ⟨b,h,ran⟩ := unbind ran
          obtain ⟨e,_,h⟩ := unbind h
          simp only [ok.injEq] at h; subst h
          simp only [bind_ok,residual,ok.injEq] at ran
          exact ⟨_,ran.symm,(fun h => by cases h),fun _ h => by cases h⟩
        | some more =>
          simp only [third,bind_ok,ok.injEq] at ran
          refine ⟨_,ran.symm,fun _ => ⟨described,?_,?_⟩,fun _ h => by cases h⟩
          · have a := sum64 first
            have b := sum64 second
            simp at a b ⊢; omega
          · have := sumSize third
            simpa using this

theorem same_bytes {a : Option (Slice Std.U8)} {s : Slice Std.U8} (h : core.option.PartialEqOption.eq (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) a (some s) = ok true) :
    ∃ x, a = some x ∧ x.val = s.val := by
  cases a with
  | none => simp [core.option.PartialEqOption.eq] at h
  | some x =>
    refine ⟨x,rfl,?_⟩
    have h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x s = ok true := h
    rw [core.slice.cmp.PartialEqSlice.eq_u8] at h
    simp only [ok.injEq,beq_iff_eq] at h
    exact List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h

-- The translation without overflow checks has another sum.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
omit [Calls σ] in
/-- The bytes of a record in its section. -/
theorem cut {raw x : Slice Std.U8} {frag : Frag (σ := σ)}
    (h : bald_plt_unwind.attach_one.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared4SliceU8.call_once (raw,frag) () = ok (some x)) :
    frag.in_off.val+frag.len.val ≤ raw.val.length ∧ (raw.val.drop frag.in_off.val).take frag.len.val = x.val := by
  unfold bald_plt_unwind.attach_one.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared4SliceU8.call_once at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨u,e,h⟩ := unbind h
  obtain rfl := Result.ok_injective e
  obtain ⟨u,e,h⟩ := unbind h
  obtain rfl := Result.ok_injective e
  obtain ⟨u,e,h⟩ := unbind h
  obtain rfl := Result.ok_injective e
  obtain ⟨i,sum,h⟩ := unbind h
  have a : (UScalar.cast .Usize frag.in_off).val = frag.in_off.val := by simp
  have b : (UScalar.cast .Usize frag.len).val = frag.len.val := by simp
  have most : i.val ≤ raw.val.length → (UScalar.cast .Usize frag.in_off).val ≤ i.val → i.val = frag.in_off.val+frag.len.val := by
    intro _ le
    rw [a] at le
    first
    | have s := UScalar.add_equiv (UScalar.cast .Usize frag.in_off) (UScalar.cast .Usize frag.len)
      rw [sum] at s
      simp only [a,b] at s
      exact s.2.1
    | have s := congrArg UScalar.val (Result.ok_injective sum)
      have w : (Std.Usize.wrapping_add (UScalar.cast .Usize frag.in_off) (UScalar.cast .Usize frag.len)).val = (frag.in_off.val+frag.len.val) % UScalar.size .Usize := by
        rw [Std.Usize.wrapping_add_val_eq,a,b]
      rw [w] at s
      have x : (UScalar.cast .Usize frag.in_off).val < UScalar.size .Usize := by rw [UScalar.size_def]; exact (UScalar.cast .Usize frag.in_off).bv.isLt
      have y : (UScalar.cast .Usize frag.len).val < UScalar.size .Usize := by rw [UScalar.size_def]; exact (UScalar.cast .Usize frag.len).bv.isLt
      rw [a] at x; rw [b] at y
      by_cases small : frag.in_off.val+frag.len.val < UScalar.size .Usize
      · rw [Nat.mod_eq_of_lt small] at s; exact s.symm
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at s; omega
  change core.slice.index.SliceIndexRangeUsizeSlice.get _ raw = _ at h
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get at h
  split at h
  · rename_i fits
    have is := most fits.2 fits.1
    have fits2 := fits.2
    simp only [ok.injEq,Option.some.injEq] at h
    refine ⟨by rw [← is]; exact fits2,?_⟩
    rw [← h]
    simp only [Slice.from_val,List.slice,a,is]
    congr 1; omega
  · simp at h

/-- **What the search for a header gives.** -/
theorem chosen {eh : Frames (σ := σ)} {files : Slice (File (σ := σ))} {entries : _root_.bald_output_apply_eh.bald_plt_unwind.x86.Entries} {lazy : Option bald_layout_merge_types.OutputSectionId} {header : Std.U64}
    {plan : Plan} {usual : Array Std.U8 24#usize} (is : entries = { split := lazy.isSome, header := header != 0#u64, ibt := entries.ibt, bias := entries.bias }) {frags : Slice (Frag (σ := σ))}
    {i : Nat} {a : Std.U64} {b : Std.Usize} {p : Plan}
    {e : Option (core.result.Result Unit anyhow.Error)}
    (ran : bald_plt_unwind.attach_one_loop ⟨frags,i⟩ eh.input_type eh.input_align_power eh.frags eh.size eh.fde_count eh.base eh.unsorted eh.wide_hdr eh.table eh.header_proof eh.generated eh.input
      eh.count_estimated eh.header_implied lazy header entries.ibt files entries.bias plan usual = ok (a,b,p,e)) :
    (∀ u, e ≠ some (.Ok u)) ∧ (e = none → ∃ cie, Added (σ := σ) plan entries cie eh.fde_count (a,b,p) ∧ ∀ c ∈ cie, ∃ frag ∈ frags.val, frag.kind = .Cie 0#u32 ∧ c = frag.out_off ∧ frag.out_off.val ≤ plan.offset.val ∧
      Picked eh files usual.val frag) := by
  let P : Std.U64 × Std.Usize × Plan × Option (core.result.Result Unit anyhow.Error) → Prop := fun r => (∀ u, r.2.2.2 ≠ some (.Ok u)) ∧ (r.2.2.2 = none → ∃ cie, Added (σ := σ) plan entries cie eh.fde_count (r.1,r.2.1,r.2.2.1) ∧
    ∀ c ∈ cie, ∃ frag ∈ frags.val, frag.kind = .Cie 0#u32 ∧ c = frag.out_off ∧ frag.out_off.val ≤ plan.offset.val ∧ Picked eh files usual.val frag)
  refine ends P (fun it => it.slice = frags) (fun it => it.slice.val.length-it.i) ?_ _ _ _ (Nat.le_refl _) rfl ran
  rintro ⟨slice,i⟩ r rfl step
  unfold bald_plt_unwind.attach_one_loop.body at step
  by_cases inside : i < slice.val.length
  · obtain ⟨next,_,mem⟩ := LoopRounds.item slice i _ _ (List.drop_eq_getElem_cons inside)
    simp only [next,bind_ok,uncurry_apply_pair] at step
    generalize slice.val[i] = frag at step mem
    have skip : ∀ {r : ControlFlow (core.slice.iter.Iter (Frag (σ := σ))) (Std.U64 × Std.Usize × Plan × Option (core.result.Result Unit anyhow.Error))},
        ok (cont ⟨slice,i+1⟩) = ok r → Round P (fun it => it.slice = slice) (fun it => it.slice.val.length-it.i) ⟨slice,i⟩ r := by
      rintro r h; simp only [ok.injEq] at h; subst h; exact ⟨rfl,show slice.val.length-(i+1) < slice.val.length-i by omega⟩
    have pass : ∀ {b}, finish (σ := σ) plan entries b eh.size eh.fde_count = ok r → (∀ c ∈ b, ∃ frag ∈ slice.val, frag.kind = .Cie 0#u32 ∧ c = frag.out_off ∧
        frag.out_off.val ≤ plan.offset.val ∧ Picked eh files usual.val frag) → Round P (fun it => it.slice = slice) (fun it => it.slice.val.length-it.i) ⟨slice,i⟩ r := by
      intro b ran all
      obtain ⟨z,rfl,h,bad⟩ := finished ran
      exact ⟨bad,fun none_ => ⟨b,h none_,all⟩⟩
    have broken : ∀ {a : Std.U64 × Std.Usize × Plan} {e : anyhow.Error}, ok (done (a.1,a.2.1,a.2.2,some (.Err e))) = ok r →
        Round P (fun it => it.slice = slice) (fun it => it.slice.val.length-it.i) ⟨slice,i⟩ r := by
      intro a e h; simp only [ok.injEq] at h; subst h; exact ⟨(fun _ h => by cases h),fun h => by cases h⟩
    obtain ⟨⟨fk,iter2,b5⟩,h0,step⟩ := unbind step
    obtain ⟨rfl,rfl,cie⟩ : fk = frag.kind ∧ iter2 = ⟨slice,i+1⟩ ∧ (b5 = true → frag.kind = .Cie 0#u32) := by
      split at h0
      · rename_i at_ kind
        obtain ⟨b6,h1,h0⟩ := unbind h0
        simp only [ok.injEq,Prod.mk.injEq] at h0
        obtain ⟨rfl,rfl,rfl⟩ := h0
        refine ⟨rfl,rfl,fun yes => ?_⟩
        subst yes
        split at h1
        · exact kind
        · simp at h1
      · simp only [ok.injEq,Prod.mk.injEq] at h0
        obtain ⟨rfl,rfl,rfl⟩ := h0
        exact ⟨rfl,rfl,fun h => by cases h⟩
    simp only [uncurry_apply_pair] at step
    cases b5 with
    | false => simp only [Bool.false_eq_true,ite_false] at step; exact skip step
    | true =>
      have kind := cie rfl
      simp only [ite_true] at step
      obtain ⟨o4,h2,step⟩ := unbind step
      simp only [lift,ok.injEq] at h2
      obtain ⟨b6,h3,step⟩ := unbind step
      cases b6 with
      | true => simp only [ite_true] at step; exact skip step
      | false =>
      simp only [Bool.false_eq_true,ite_false] at step
      have near : frag.out_off.val ≤ plan.offset.val := by
        have s := Std.U64.checked_sub_bv_spec plan.offset frag.out_off
        rw [h2] at s
        cases o4 with
        | none => simp [core.option.Option.is_none_or] at h3
        | some d => simp at s; omega
      obtain ⟨fi,a1,step⟩ := unbind step
      obtain ⟨n,a2,step⟩ := unbind step
      obtain ⟨file,a3,step⟩ := unbind step
      obtain ⟨si,a4,step⟩ := unbind step
      obtain ⟨m,a5,step⟩ := unbind step
      obtain ⟨raw,a6,step⟩ := unbind step
      cases raw with
      | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,residual] at step; exact broken (a := (_,_,_)) step
      | Ok raw =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at step
      obtain ⟨o5,a7,step⟩ := unbind step
      obtain ⟨record,a8,step⟩ := unbind step
      obtain ⟨s,a9,step⟩ := unbind step
      simp only [lift,ok.injEq] at a9
      obtain ⟨b7,b1,step⟩ := unbind step
      cases b7 with
      | false => simp only [Bool.false_eq_true,ite_false] at step; exact skip step
      | true =>
      simp only [ite_true] at step
      obtain ⟨rs,b2,step⟩ := unbind step
      cases rs with
      | Err e => simp only [bind_ok,residual] at step; exact broken (a := (_,_,_)) step
      | Ok rs =>
      simp only [bind_ok] at step
      obtain ⟨it,b3,step⟩ := unbind step
      obtain ⟨⟨b8,j⟩,b4,step⟩ := unbind step
      simp only [uncurry_apply_pair] at step
      cases b8 with
      | true => simp only [ite_true] at step; exact skip step
      | false =>
      simp only [Bool.false_eq_true,ite_false] at step
      have step : finish (σ := σ) plan { split := lazy.isSome, header := header != 0#u64, ibt := entries.ibt, bias := entries.bias } (some frag.out_off) eh.size eh.fde_count = ok r := step
      rw [← is] at step
      refine pass step fun c mc => ?_
      obtain rfl := Option.mem_some_iff.mp mc
      refine ⟨frag,mem,kind,rfl,near,fi,n,file,si,m,raw,rs,it,j,a1,a2,a3,a4,a5,a6,fun plain => ?_,b2,b3,b4⟩
      obtain ⟨x,rfl,same⟩ := same_bytes b1
      subst a9
      have plain : o5 = none := by simpa using a7.symm.trans plain
      subst plain
      have h : bald_plt_unwind.attach_one.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared4SliceU8.call_once (raw,frag) () = ok (some x) := a8
      have same : x.val = usual.val := same.trans (by simp)
      rw [← same]; exact cut h
  · have none_ := LoopRounds.noItem slice i (List.drop_eq_nil_of_le (Nat.le_of_not_lt inside))
    simp only [none_,bind_ok,uncurry_apply_pair] at step
    have step : finish (σ := σ) plan { split := lazy.isSome, header := header != 0#u64, ibt := entries.ibt, bias := entries.bias } none eh.size eh.fde_count = ok r := step
    rw [← is] at step
    obtain ⟨z,rfl,h,bad⟩ := finished step
    exact ⟨bad,fun no => ⟨none,h no,by simp⟩⟩

/-- The plan with another one behind it. -/
def before (p : Plan) (next : Option Plan) : Plan :=
  .mk next p.offset p.section p.span p.code_offset p.bytes p.len p.wide p.x64 p.big p.cie p.fde p.phase p.mask p.bias

/-- What `describe` gets for a section with entries. -/
def blank (offset : Std.U64) (code : bald_layout_merge_types.OutputSectionId) (span header : Std.U64) (wide x64 : Bool) : Plan :=
  .mk none offset code span 0#u64 (Array.repeat 128#usize 0#u8) 0#u8 wide x64 false offset 0#u8 (UScalar.cast .U8 header) 0#u8 none

/-- Why `attach_one` adds nothing: there is no `.eh_frame` to add to, the PLT has the entries of LLD's retpolines, the format is another, or the section is empty. -/
def Skips (eh : Frames (σ := σ)) (plt : bald_layout_types.PltSections) (sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))) (arch : bald_elf_types.Arch) : Prop :=
  eh.input = .None ∨ plt.retpoline = true ∨ bald_elf_types.Arch.is_x86_family arch = ok false ∨
    ∃ s, SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index sections plt.code = ok s ∧ s.size = 0#u64

/-- **`attach_one` changes nothing, or adds one plan** behind the records so far. The end mark of four bytes moves behind it. The header that the plan names is one of the inputs'
with the bytes of `standard` and without relocations, or its own. -/
theorem attached {eh eh' : Frames (σ := σ)} {plt : bald_layout_types.PltSections} {sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))} {arch : bald_elf_types.Arch}
    {files : Slice (File (σ := σ))} {hints : bald_plt_unwind_types.Hints} {v : alloc.vec.Vec (Frag (σ := σ))} (frags : alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global eh.frags = ok v)
    (ran : bald_plt_unwind.attach_one eh plt sections (arch,files,hints) = ok (.Ok (),eh')) :
    eh' = eh ∧ Skips eh plt sections arch ∨ ∃ s offset x64 usual p cie, SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index sections plt.code = ok s ∧ s.size ≠ 0#u64 ∧
      offset.val = eh.size.val-4 ∧ bald_elf_types.Arch.is_x86_64 arch = ok x64 ∧ _root_.bald_output_apply_eh.bald_plt_unwind.x86.standard (σ := σ) x64 hints.wide = ok usual ∧
      let plan := blank offset plt.code s.size plt.header_size hints.wide x64
      Added (σ := σ) plan { split := plt.lazy.isSome, header := plt.header_size != 0#u64, ibt := plt.ibt, bias := hints.bias } cie eh.fde_count (eh'.size,eh'.fde_count,p) ∧
      eh' = { eh with size := eh'.size, fde_count := eh'.fde_count, generated := some (before p eh.generated) } ∧
      ∀ c ∈ cie, ∃ frag ∈ v.val, frag.kind = .Cie 0#u32 ∧ c = frag.out_off ∧ frag.out_off.val ≤ offset.val ∧ Picked eh files usual.val frag := by
  unfold bald_plt_unwind.attach_one at ran
  simp only [uncurry_apply_pair] at ran
  have same : ∀ {x y : Frames (σ := σ)}, (ok (core.result.Result.Ok (),x) : Result (core.result.Result Unit anyhow.Error × Frames (σ := σ))) = ok (.Ok (),y) → y = x := fun h => by
    simp only [ok.injEq,Prod.mk.injEq,true_and] at h; exact h.symm
  obtain ⟨b,none_,ran⟩ := unbind ran
  split at ran
  · rename_i yes
    subst yes
    refine .inl ⟨same ran,.inl ?_⟩
    unfold bald_eh_frame_policy.Input.Insts.CoreCmpPartialEqInput.eq at none_
    generalize eh.input = i at none_
    cases i <;> first | rfl | simp [Discriminant.read_discriminant,bald_eh_frame_policy.Input.read_discriminant] at none_
  split at ran
  · exact .inl ⟨same ran,.inr (.inl (by assumption))⟩
  obtain ⟨b1,family,ran⟩ := unbind ran
  split at ran
  swap
  · rename_i no
    exact .inl ⟨same ran,.inr (.inr (.inl (family.trans (congrArg ok (Bool.eq_false_iff.mpr no)))))⟩
  obtain ⟨s,index,ran⟩ := unbind ran
  split at ran
  · exact .inl ⟨same ran,.inr (.inr (.inr ⟨s,index,by assumption⟩))⟩
  rename_i some_
  obtain ⟨x64,wide_,ran⟩ := unbind ran
  obtain ⟨phase,e,ran⟩ := unbind ran
  obtain rfl := Result.ok_injective e
  obtain ⟨p0,e0,ran⟩ := unbind ran
  obtain ⟨offset,rfl,off⟩ : ∃ offset, p0 = .mk none offset plt.code s.size 0#u64 (Array.repeat 128#usize 0#u8) 0#u8 false false false offset 0#u8 0#u8 0#u8 none ∧ offset.val = eh.size.val-4 := by
    unfold bald_plt_unwind.empty_plan at e0
    obtain ⟨offset,e,e0⟩ := unbind e0
    obtain rfl := Result.ok_injective e
    obtain rfl := Result.ok_injective e0
    refine ⟨_,rfl,?_⟩
    change (BitVec.ofNat 64 (max 0 (eh.size.val-4))).toNat = _
    have := eh.size.bv.isLt
    change eh.size.val < 2^64 at this
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨usual,std,ran⟩ := unbind ran
  obtain ⟨v',e,ran⟩ := unbind ran
  obtain rfl : v' = v := Result.ok_injective (e.symm.trans frags)
  obtain ⟨it,e,ran⟩ := unbind ran
  obtain rfl : it = ⟨alloc.vec.Vec.deref v',0⟩ := (Result.ok_injective e).symm
  obtain ⟨⟨a,b,p,o⟩,search,ran⟩ := unbind ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨bad,good⟩ := chosen (entries := { split := plt.lazy.isSome, header := plt.header_size != 0#u64, ibt := plt.ibt, bias := hints.bias }) rfl search
  cases o with
  | some r =>
    simp only [ok.injEq,Prod.mk.injEq] at ran
    exact absurd (congrArg some ran.1) (bad ())
  | none =>
    obtain rfl := same ran
    obtain ⟨cie,added,header⟩ := good rfl
    refine .inr ⟨s,offset,x64,usual,p,cie,index,some_,off,wide_,std,added,rfl,fun c m => ?_⟩
    obtain ⟨frag,mem,rest⟩ := header c m
    exact ⟨frag,by unfold alloc.vec.Vec.deref at mem; rwa [Slice.from_val] at mem,rest⟩

#print axioms finished
#print axioms chosen
#print axioms attached
end FrameAdded
