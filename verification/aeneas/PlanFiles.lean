import PlanSections
import PlanApart

/-! The whole of `validate_patch_plan`: all sections of all files, the metadata section, the build ID, and the order of the
operations. The functions that read tables of the output stay arbitrary: `slotted_ranges`, `metadata_section`, `code_writes`,
`repair_writes`, `patched_exec_ranges`, and the first checks `check_pending` and `loader::check`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_patch_validate PlanSections
open core.iter.traits.iterator
namespace PlanFiles
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev File := bald_input_cache_patch.PatchFile
abbrev Pads := bald_code_rewrite.LandingPads

theorem extended {T I J : Type} {into : core.iter.traits.collect.IntoIterator I T J} {v w : alloc.vec.Vec T} {extra : I} {i : J} {xs : List T}
    (init : into.into_iter extra = ok i) (all : into.iteratorInst.Yields i xs) (run : alloc.vec.Vec.extend into v extra = ok w) :
    w.val = v.val ++ xs := by
  rw [alloc.vec.Vec.extend,init,bind_ok] at run
  clear init
  induction all generalizing v with
  | nil stop =>
    rw [loop.eq_def] at run
    simp [alloc.vec.Vec.extendStep,stop] at run
    simp [run]
  | @cons i j x xs step _ ih =>
    rw [loop.eq_def] at run
    simp only [alloc.vec.Vec.extendStep,step,bind_ok,bind_tc_ok,uncurry] at run
    obtain ⟨c,ec,run⟩ := got run
    obtain ⟨u,eu,ec⟩ := got ec
    obtain rfl := ok_injective ec
    rw [ih run,pushed eu]; simp

private theorem every {I T F : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) (fn : core.ops.function.FnMut F T Bool)
    (f : F) (key : T → Bool) (call : ∀ x ∈ xs, fn.call_mut f x = ok (key x,f)) :
    ∃ j, Iterator.all.default it fn i f = ok (xs.all key,j) := by
  obtain ⟨j,run,_⟩ := h.find fn.negate f (fun x => !key x) fun x m => by simp [core.ops.function.FnMut.negate,call x m]
  refine ⟨j,?_⟩
  simp only [Iterator.all.default,run,bind_ok,bind_tc_ok,uncurry]
  congr 2
  rw [Bool.eq_iff_iff]; simp

/-- All sections of the plan with an output part, in the order of the files. -/
def sections (files : List File) : List (File × Section) :=
  files.flatMap fun f => (f.secs.val.filterMap (·.output)).map (f,·)

/-- The operations and claims of one section are those of `Planned`, for the bytes of its file. -/
def Each (map : Slice Std.U8) (first : Originals) (s : File × Section) (row : List Op × List Place) : Prop :=
  ∃ data, bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref s.1.data = ok data ∧ Planned map first data s.2 row.1 row.2

abbrev part := bald_input_cache_patch.PatchFile.outputs.closure.Insts.CoreOpsFunctionFnMutTupleShared1PatchSecOptionShared2OutputPatch
abbrev parts := IteratorFilterMap (IteratorSliceIter bald_input_cache_patch.PatchSec) part

private theorem file_from {map data : Slice Std.U8} {first : Slice ValidatedWrite} {file : File} {it ss} (all : parts.Yields it ss)
    {ds ds' : alloc.vec.Vec Place} {ops ops' : alloc.vec.Vec Op} {known known' : Slots} (old : Read map known)
    (bytes : bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref file.data = ok data)
    (run : file_operations_loop it ds ops map first known data = ok (.Ok (),ops',known',ds')) :
    Read map known' ∧ ∃ rows, List.Forall₂ (Each map first) (ss.map (file,·)) rows ∧
      ops'.val = ops.val ++ rows.flatMap (·.1) ∧ ds'.val = ds.val ++ rows.flatMap (·.2) := by
  unfold file_operations_loop at run
  induction all generalizing ds ops known with
  | @nil s t stop =>
    rw [loop.eq_def] at run
    simp only [file_operations_loop.body] at run
    rw [show core.iter.adapters.filter_map.FilterMap.next _ part s = ok (none,t) from stop] at run
    simp at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    exact ⟨old,[],.nil,by simp,by simp⟩
  | @cons s t x ss step _ ih =>
    rw [loop.eq_def] at run
    obtain ⟨c,ec,run⟩ := got run
    dsimp only [file_operations_loop.body] at ec
    rw [show core.iter.adapters.filter_map.FilterMap.next _ part s = ok (some x,t) from step] at ec
    one_step ec as p ep
    obtain rfl := ok_injective ep
    one_step ec as ⟨r,o,k,d⟩ er
    rcases r with r | r <;> (one_step ec as c' ec'; obtain rfl := ok_injective ec')
    · obtain rfl := ok_injective ec
      obtain ⟨old',new,places,a,b,plan⟩ := section_sound old er
      obtain ⟨old'',rows,all,a',b'⟩ := ih old' run
      exact ⟨old'',(new,places) :: rows,.cons ⟨data,bytes,plan⟩ all,by rw [a',a]; simp,by rw [b',b]; simp⟩
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ec
      subst ec
      simp at run

private theorem files_from {map : Slice Std.U8} {first : CodeWrites} {it fs} (all : (IteratorSliceIter File).Yields it fs)
    {ds ds' : alloc.vec.Vec Place} {ops ops' : alloc.vec.Vec Op} {known : Slots} (old : Read map known)
    (run : files_operations_loop it map first ds ops known = ok (.Ok (),ops',ds')) :
    ∃ rows, List.Forall₂ (Each map (alloc.vec.Vec.deref first)) (sections fs) rows ∧
      ops'.val = ops.val ++ rows.flatMap (·.1) ∧ ds'.val = ds.val ++ rows.flatMap (·.2) := by
  unfold files_operations_loop at run
  induction all generalizing ds ops known with
  | @nil s t stop =>
    rw [loop.eq_def] at run
    simp only [files_operations_loop.body] at run
    rw [show core.slice.iter.IteratorSliceIter.next s = ok (none,t) from stop] at run
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨[],.nil,by simp,by simp⟩
  | @cons s t file fs step _ ih =>
    rw [loop.eq_def] at run
    obtain ⟨c,ec,run⟩ := got run
    dsimp only [files_operations_loop.body] at ec
    rw [show core.slice.iter.IteratorSliceIter.next s = ok (some file,t) from step] at ec
    one_step ec as p ep
    obtain rfl := ok_injective ep
    one_step ec as f ef
    obtain rfl : alloc.vec.Vec.deref first = f := by simpa [CodeWrites.view] using ef
    one_step ec as ⟨r,o,k,d⟩ er
    rcases r with r | r <;> (one_step ec as c' ec'; obtain rfl := ok_injective ec')
    · obtain rfl := ok_injective ec
      unfold file_operations at er
      one_step er as data ed
      one_step er as it' ei
      have own := (Iterator.Yields.ofSlice (alloc.vec.Vec.deref file.secs) 0).filterMap part () (·.output) fun x _ => by
        cases h : x.output <;> simp [bald_input_cache_patch.PatchFile.outputs.closure.Insts.CoreOpsFunctionFnMutTupleShared1PatchSecOptionShared2OutputPatch.call_mut,core.option.Option.as_ref,h]
      obtain rfl : _ = it' := by simpa [bald_input_cache_patch.PatchFile.outputs,Iterator.filter_map.default,core.slice.Slice.iter] using ei
      obtain ⟨old',rows,made,a,b⟩ := file_from own old ed er
      obtain ⟨rows',made',a',b'⟩ := ih old' run
      refine ⟨rows ++ rows',?_,by rw [a',a]; simp,by rw [b',b]; simp⟩
      have made : List.Forall₂ (Each map (alloc.vec.Vec.deref first)) ((file.secs.val.filterMap (·.output)).map (file,·)) rows := by
        simpa [alloc.vec.Vec.deref] using made
      exact List.rel_append made made'
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ec
      subst ec
      simp at run

/-- **The sections of all files**: each is checked, once and in order. -/
theorem files_sound {map : Slice Std.U8} {files : Slice File} {first : CodeWrites} {ds ds' : alloc.vec.Vec Place} {ops ops' : alloc.vec.Vec Op}
    (run : files_operations map files first ds ops = ok (.Ok (),ops',ds')) :
    ∃ rows, List.Forall₂ (Each map (alloc.vec.Vec.deref first)) (sections files.val) rows ∧
      ops'.val = ops.val ++ rows.flatMap (·.1) ∧ ds'.val = ds.val ++ rows.flatMap (·.2) := by
  have all : (IteratorSliceIter File).Yields ⟨files,0⟩ files.val := by simpa using Iterator.Yields.ofSlice files 0
  unfold files_operations at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at run
  exact files_from all (fun _ h => by cases h) run

def place (r : ValidatedRange) : Place := ⟨r.start,r.end⟩

/-- The new contents of the metadata section, which `metadata_section` found there. -/
structure Meta (map : Slice Std.U8) (m : bald_input_cache_patch.Metadata) (p : ValidatedWindowPatch) : Prop where
  start : p.output.start.val = m.offset.val
  stop : p.output.end.val = m.offset.val + m.bytes.val.length
  inside : p.output.end.val ≤ map.val.length
  slot : p.slot = p.output
  bytes : p.input.val = m.bytes.val
  windows : Shows p.windows []
  found : metadata_section map m p.output = ok (.Ok true)

/-- The bytes of the build ID, and a length that the check allows. -/
structure Id (map : Slice Std.U8) (d : bald_input_cache_patch.BuildIdDescriptor) (r : ValidatedRange) : Prop where
  start : r.start.val = d.output_offset.val
  stop : r.end.val = d.output_offset.val + d.len.val
  inside : r.end.val ≤ map.val.length
  sized : 1 ≤ d.len.val ∧ (d.len.val ≤ 20 ∨ d.len.val = 32)

/-- `R` for two values, or neither. -/
def Both {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

omit [Calls σ] in
theorem finish_sound {ops : alloc.vec.Vec Op} {ds : alloc.vec.Vec Place} {first posts : Slice ValidatedWrite} {repairs : alloc.vec.Vec ValidatedWrite}
    {pads : Slice Pads} {id : Option ValidatedRange} {plan : ValidatedPatchPlan}
    (run : finish ops ds (first,repairs,posts) pads id = ok (.Ok plan)) :
    plan.build_id = id ∧ plan.operations.val = ops.val ++ repairs.val.map .FieldWrite ++ pads.val.map .CodeRewrites ∧
      ((∀ d ∈ ds.val, d.start.val ≤ d.end.val) → ds.val.Pairwise PlanApart.Off) ∧
      ∀ i, id = some i → ∀ w ∈ first.val ++ repairs.val ++ posts.val, w.output.end.val ≤ i.start.val ∨ i.end.val ≤ w.output.start.val := by
  have tail {ops' : alloc.vec.Vec Op} {β : Type} {f : alloc.vec.Vec Op → Result β} {y : β}
      (run : (do
        let ii ← alloc.vec.IntoIteratorVec.into_iter repairs
        let m ← Iterator.map.default (IteratorVecIntoIter ValidatedWrite) P.Insts.CoreOpsFunctionFnMutTupleValidatedWriteValidatedPatchOperation ii
          (ValidatedPatchOperation.FieldWrite.constructor)
        let a ← alloc.vec.Vec.extend (core.iter.traits.collect.IntoIterator.Blanket (IteratorMap (IteratorVecIntoIter ValidatedWrite)
          P.Insts.CoreOpsFunctionFnMutTupleValidatedWriteValidatedPatchOperation)) ops' m
        let i ← core.slice.Slice.iter pads
        let m ← Iterator.map.default (IteratorSliceIter Pads) finish.closure.Insts.CoreOpsFunctionFnMutTupleShared2ArcLandingPadsValidatedPatchOperation i ()
        let b ← alloc.vec.Vec.extend (core.iter.traits.collect.IntoIterator.Blanket (IteratorMap (IteratorSliceIter Pads)
          finish.closure.Insts.CoreOpsFunctionFnMutTupleShared2ArcLandingPadsValidatedPatchOperation)) a m
        f b) = ok y) : ∃ b, b.val = ops'.val ++ repairs.val.map .FieldWrite ++ pads.val.map .CodeRewrites ∧ f b = ok y := by
    one_step run as i ei
    obtain rfl := ok_injective ei
    one_step run as m em
    obtain rfl := ok_injective em
    one_step run as a ea
    one_step run as i ei
    obtain rfl := ok_injective ei
    one_step run as m em
    obtain rfl := ok_injective em
    one_step run as b eb
    have one := extended rfl ((Iterator.Yields.ofVec repairs).map P.Insts.CoreOpsFunctionFnMutTupleValidatedWriteValidatedPatchOperation
      ValidatedPatchOperation.FieldWrite.constructor .FieldWrite fun _ _ => by
        simp [P.Insts.CoreOpsFunctionFnMutTupleValidatedWriteValidatedPatchOperation.call_mut,ValidatedPatchOperation.FieldWrite.constructor]) ea
    have two := extended rfl ((Iterator.Yields.ofSlice pads 0).map finish.closure.Insts.CoreOpsFunctionFnMutTupleShared2ArcLandingPadsValidatedPatchOperation
      () .CodeRewrites fun _ _ => by
        simp [finish.closure.Insts.CoreOpsFunctionFnMutTupleShared2ArcLandingPadsValidatedPatchOperation.call_mut,alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref]) eb
    exact ⟨b,by rw [two,one]; simp,run⟩
  unfold finish at run
  one_step run as ⟨s,back⟩ es
  obtain ⟨rfl,_⟩ := Prod.mk.inj (ok_injective es)
  one_step run as ⟨b,out⟩ eb
  have off (yes : b = true) (full : ∀ d ∈ ds.val, d.start.val ≤ d.end.val) : ds.val.Pairwise PlanApart.Off := by
    obtain ⟨b',out',go,_,sound,_⟩ := PlanApart.apart_exact _ full
    have same := congrArg Prod.fst (ok_injective (go.symm.trans eb))
    exact sound (same.trans yes)
  cases b with
  | false =>
    exfalso
    simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,bind_ok,bind_tc_ok,Bool.not_false,ite_true] at run
    one_step run as _ _u
    one_step run as _ _u
    simp at run
  | true =>
    simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,bind_ok,bind_tc_ok,Bool.not_true,Bool.false_eq_true,ite_false] at run
    cases id with
    | none =>
      obtain ⟨b,is,run⟩ := tail run
      obtain rfl := core.result.Result.Ok.inj (ok_injective run)
      exact ⟨rfl,is,off rfl,by simp⟩
    | some id =>
      dsimp only at run
      one_step run as i ei
      obtain rfl := ok_injective ei
      one_step run as c ec
      obtain rfl : _ = c := by simpa only [Iterator.chain.default,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok,ok.injEq] using ec
      one_step run as c' ec'
      obtain rfl : _ = c' := by simpa only [Iterator.chain.default,bind_ok,bind_tc_ok,ok.injEq,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using ec'
      one_step run as ⟨b,rest⟩ eb'
      obtain ⟨rest',go⟩ := every (((Iterator.Yields.ofSlice first 0).chain (Iterator.Yields.ofSlice (alloc.vec.Vec.deref repairs) 0)).chain (Iterator.Yields.ofSlice posts 0))
        finish.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2ValidatedWriteBool id
        (fun w => decide (w.output.end.val ≤ id.start.val ∨ id.end.val ≤ w.output.start.val)) fun w _ => by
          by_cases h : w.output.end.val ≤ id.start.val
          · have h' : w.output.end <= id.start := h
            simp [finish.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2ValidatedWriteBool.call_mut,ValidatedWrite.impl.output,ValidatedRange.impl.end,h,h']
          · have h' : ¬ w.output.end <= id.start := h
            simp only [finish.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2ValidatedWriteBool.call_mut,ValidatedWrite.impl.output,ValidatedRange.impl.end,h',bind_ok,bind_tc_ok,ite_false,h,false_or]
            rfl
      have same := congrArg Prod.fst (ok_injective (go.symm.trans eb'))
      dsimp only at same
      cases b with
      | false =>
        exfalso
        simp only [uncurry,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,bind_ok,bind_tc_ok,Bool.not_false,ite_true] at run
        one_step run as _ _u
        one_step run as _ _u
        simp at run
      | true =>
        simp only [uncurry,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,bind_ok,bind_tc_ok,Bool.not_true,Bool.false_eq_true,ite_false] at run
        obtain ⟨b,is,run⟩ := tail run
        obtain rfl := core.result.Result.Ok.inj (ok_injective run)
        refine ⟨rfl,is,off rfl,fun i h w m => ?_⟩
        obtain rfl := Option.some.inj h
        have := List.all_eq_true.mp same w (by simpa [alloc.vec.Vec.deref] using m)
        simpa using this

theorem meta_sound {map : Slice Std.U8} {m : bald_input_cache_patch.Metadata} {ds ds' : alloc.vec.Vec Place} {op : Op}
    (run : metadata_operation map m ds = ok (.Ok op,ds')) :
    ∃ p, op = .Window p ∧ Meta map m p ∧ ds'.val = ds.val ++ [place p.output] := by
  unfold metadata_operation at run
  dsimp only at run
  one_step run as n en
  past run as r er
  past run as o eo
  past run as b eb
  cases b with
  | false =>
    exfalso
    simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,bind_ok,bind_tc_ok,Bool.not_false,ite_true] at run
    one_step run as _ _u
    one_step run as _ _u
    simp at run
  | true =>
    simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,bind_ok,bind_tc_ok,Bool.not_true,Bool.false_eq_true,ite_false] at run
    one_step run as r' er'
    obtain rfl := ok_injective er'
    one_step run as d ed
    one_step run as e ee
    obtain rfl := ok_injective ee
    obtain ⟨is,rfl⟩ := Prod.mk.inj (ok_injective run)
    obtain rfl := core.result.Result.Ok.inj is
    obtain rfl : r = some o := by
      cases r <;> simp [core.option.Option.Insts.AnyhowContextTNever.context] at eo
      rw [eo]
    obtain ⟨le,o',e,a,b⟩ := (output_exact m.offset n (Slice.len map)).ok er
    obtain rfl := Option.some.inj e
    obtain rfl := ok_injective en
    have wide : (UScalar.cast .U64 (alloc.vec.Vec.len m.bytes)).val = m.bytes.val.length := by
      have := m.bytes.property
      simp
    rw [wide] at b le
    simp only [Slice.len_val] at le
    refine ⟨_,rfl,⟨a,b,by dsimp only; rw [b]; simpa [Slice.length] using le,rfl,by simp [alloc.vec.Vec.deref],?_,eb⟩,pushed ed⟩
    refine ⟨⟨_,rfl,by simp⟩,fun i => ⟨none,?_,by simp⟩⟩
    simp [bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied]

theorem id_sound {map : Slice Std.U8} {d : bald_input_cache_patch.BuildIdDescriptor} {ds ds' : alloc.vec.Vec Place} {r : ValidatedRange}
    (run : build_id_range d (Slice.len map) ds = ok (.Ok r,ds')) : Id map d r ∧ ds'.val = ds.val ++ [place r] := by
  unfold build_id_range at run
  one_step run as r1 e1
  one_step run as r2 e2
  rcases r2 with a | a <;> (one_step run as c ec; have ec := ok_injective ec; subst ec)
  on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run)
  dsimp only at run
  have ha : a.val = d.output_offset.val := by
    rw [mapped_ok e2] at e1
    rcases host d.output_offset with ⟨y,go,is⟩ | ⟨_,_,go⟩ <;> rw [go] at e1
    · obtain rfl : y = a := by simpa using e1
      exact is
    · simp at e1
  clear e1 e2
  one_step run as r1 e1
  one_step run as r2 e2
  rcases r2 with b | b <;> (one_step run as c ec; have ec := ok_injective ec; subst ec)
  on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run)
  dsimp only at run
  have hb := host32 ((mapped_ok e2) ▸ e1)
  clear e1 e2
  have twenty : bald_layout_types.BUILD_ID_LEN.val = 20 := by simp [bald_layout_types.BUILD_ID_LEN]
  have more : bald_layout_types.SHA256_BUILD_ID_LEN.val = 32 := by simp [bald_layout_types.SHA256_BUILD_ID_LEN]
  have rest {l : Str} (run : (do
      let r4 ← checked_end a b (Slice.len map) l
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let ds1 ← alloc.vec.Vec.push ds ({start := a,«end» := val2} : Place)
        ok (core.result.Result.Ok ({start := a,«end» := val2} : ValidatedRange),ds1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ValidatedRange (core.convert.FromSame anyhow.Error) residual
        ok (r5,ds)) = ok (.Ok r,ds')) (sized : 1 ≤ d.len.val ∧ (d.len.val ≤ 20 ∨ d.len.val = 32)) : Id map d r ∧ ds'.val = ds.val ++ [place r] := by
    past run as e ee
    obtain ⟨le,is⟩ := (end_exact a b (Slice.len map) l).ok ee
    one_step run as d' ed
    obtain ⟨er,rfl⟩ := Prod.mk.inj (ok_injective run)
    obtain rfl := core.result.Result.Ok.inj er
    simp only [Slice.len_val] at le
    exact ⟨⟨ha,by dsimp only; omega,by dsimp only; simpa [is,Slice.length] using le,sized⟩,pushed ed⟩
  by_cases zero : b = 0#usize
  · exfalso
    simp only [zero,ite_true] at run
    one_step run as _ _u
    one_step run as _ _u
    simp at run
  have pos : 1 ≤ b.val := by scalar_tac
  simp only [zero,ite_false] at run
  by_cases long : b > bald_layout_types.BUILD_ID_LEN
  · by_cases sha : b = bald_layout_types.SHA256_BUILD_ID_LEN
    · have : b.val = 32 := by rw [sha,more]
      have same : (b != bald_layout_types.SHA256_BUILD_ID_LEN) = false := by simp [sha]
      simp only [long,ite_true,same,Bool.false_eq_true,ite_false] at run
      exact rest run ⟨by omega,by omega⟩
    · exfalso
      have other : (b != bald_layout_types.SHA256_BUILD_ID_LEN) = true := by simp [sha]
      simp only [long,ite_true,other] at run
      one_step run as _ _u
      one_step run as _ _u
      simp at run
  · have : ¬ bald_layout_types.BUILD_ID_LEN.val < b.val := long
    simp only [long,ite_false] at run
    exact rest run ⟨by omega,by omega⟩

/-- A claimed range does not end before it starts. -/
theorem claims_up {map data : Slice Std.U8} {first : Originals} {s : Section} {ops : List Op} {ps : List Place}
    (plan : Planned map first data s ops ps) : ∀ p ∈ ps, p.start.val ≤ p.end.val := by
  have one {slot : ValidatedRange} (up : slot.start.val ≤ slot.end.val) : ∀ p ∈ claims slot, p.start.val ≤ p.end.val := by
    intro p m
    unfold claims at m
    split at m <;> simp at m
    subst m; exact up
  cases plan with
  | absent => simp
  | window p mode at_ here => exact one (by have := here.start; have := here.stop; have := here.upto; rw [here.from_]; omega)
  | gaps g mode at_ here => exact one (by have := here.start; have := here.stop; have := here.upto; rw [here.from_]; omega)
  | resize r mode at_ small inside here => exact one (by omega)
  | fields ws mode made =>
    intro p m
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mf
    have := (List.forall₂_iff_get.mp made).2 i (by rw [made.length_eq]; exact lt) lt
    simp only [List.get_eq_getElem] at this
    dsimp only; omega

/-- **What `validate_patch_plan` accepts.** The parts of the result, in the order in which the output is changed. -/
structure Accepted (map : Slice Std.U8) (plan : bald_input_cache_patch.PatchPlan) (out : ValidatedPatchPlan) (first : CodeWrites)
    (repairs posts : alloc.vec.Vec ValidatedWrite) (names : alloc.vec.Vec Place) (rows : List (List Op × List Place)) (meta_ : Option ValidatedWindowPatch) : Prop where
  pending : check_pending plan = ok (.Ok ())
  loader : loader.check map plan = ok (.Ok ())
  /-- The changes that later steps made to the output's code, as the full link wrote it. -/
  first_ : code_writes map (alloc.vec.Vec.deref plan.originals) = ok (.Ok first)
  repairs_ : repair_writes map (alloc.vec.Vec.deref plan.repairs) (alloc.vec.Vec.new Place) = ok (.Ok repairs,names)
  posts_ : landing_writes map (alloc.vec.Vec.deref plan.code_rewrites) = ok (.Ok posts)
  /-- Every section of every file, once and in order. -/
  each : List.Forall₂ (Each map (alloc.vec.Vec.deref first)) (sections plan.files.val) rows
  metadata : Both (Meta map) plan.metadata meta_
  id : Both (Id map) plan.build_id out.build_id
  /-- First the original code, then the sections, the metadata, the repairs and the landing pads. -/
  operations : out.operations.val = first.val.map .FieldWrite ++ rows.flatMap (·.1) ++ meta_.toList.map .Window ++
    repairs.val.map .FieldWrite ++ plan.code_rewrites.val.map .CodeRewrites
  /-- No two of the claimed ranges share a byte. -/
  apart : (∀ d ∈ names.val, d.start.val ≤ d.end.val) →
    (names.val ++ rows.flatMap (·.2) ++ meta_.toList.map (fun p => place p.output) ++ out.build_id.toList.map place).Pairwise PlanApart.Off
  /-- Nothing that changes code touches the build ID. -/
  kept : ∀ i, out.build_id = some i → ∀ w ∈ first.val ++ repairs.val ++ posts.val, w.output.end.val ≤ i.start.val ∨ i.end.val ≤ w.output.start.val

theorem plan_sound {map : Slice Std.U8} {plan : bald_input_cache_patch.PatchPlan} {out : ValidatedPatchPlan}
    (run : validate_patch_plan map plan = ok (.Ok out)) :
    ∃ first repairs posts names rows meta_, Accepted map plan out first repairs posts names rows meta_ := by
  unfold validate_patch_plan at run
  past run as u pending
  past run as u loads
  past run as first ef
  one_step run as ⟨r,names⟩ er
  rcases r with repairs | r <;> (one_step run as c ec; have ec := ok_injective ec; subst ec)
  on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run)
  dsimp only at run
  past run as posts ep
  one_step run as i ei
  obtain rfl := ok_injective ei
  one_step run as m em
  obtain rfl := ok_injective em
  one_step run as ops eo
  have start : ops.val = first.val.map .FieldWrite := by
    have all := (Iterator.Yields.ofSlice (alloc.vec.Vec.deref first) 0).map validate_patch_plan.closure.Insts.CoreOpsFunctionFnMutTupleShared1ValidatedWriteValidatedPatchOperation
      () .FieldWrite fun w _ => by
        obtain ⟨_,same,rfl⟩ := Straight.result (Array.clone_spec (clone := liftFun1 core.clone.impls.CloneU8.clone) (s := w.bytes) fun _ _ => rfl)
        simp [same,validate_patch_plan.closure.Insts.CoreOpsFunctionFnMutTupleShared1ValidatedWriteValidatedPatchOperation.call_mut,ValidatedWrite.Insts.CoreCloneClone.clone,
          ValidatedRange.Insts.CoreCloneClone.clone,core.array.CloneArray.clone]
    obtain ⟨v,go,is⟩ := all.collect (by simp [alloc.vec.Vec.deref])
    obtain rfl := ok_injective (go.symm.trans eo)
    rw [is]; simp [alloc.vec.Vec.deref]
  one_step run as ⟨r,ops1,ds1⟩ er'
  rcases r with r | r <;> (one_step run as c ec; have ec := ok_injective ec; subst ec)
  on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run)
  dsimp only at run
  obtain ⟨rows,each,o1,d1⟩ := files_sound er'
  one_step run as o eo'
  -- The rest, from the build ID on.
  have rest {ops2 : alloc.vec.Vec Op} {ds2 : alloc.vec.Vec Place} {meta_ : Option ValidatedWindowPatch} (hm : Both (Meta map) plan.metadata meta_)
      (o2 : ops2.val = ops1.val ++ meta_.toList.map .Window) (d2 : ds2.val = ds1.val ++ meta_.toList.map fun p => place p.output)
      (run : (match plan.build_id with
        | none => finish ops2 ds2 (alloc.vec.Vec.deref first,repairs,alloc.vec.Vec.deref posts) (alloc.vec.Vec.deref plan.code_rewrites) none
        | some descriptor => do
          let (r,ds3) ← build_id_range descriptor (Slice.len map) ds2
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue v =>
            finish ops2 ds3 (alloc.vec.Vec.deref first,repairs,alloc.vec.Vec.deref posts) (alloc.vec.Vec.deref plan.code_rewrites) (some v)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ValidatedPatchPlan (core.convert.FromSame anyhow.Error) residual) =
        ok (.Ok out)) : Accepted map plan out first repairs posts names rows meta_ := by
    have done_ {id : Option ValidatedRange} {ds3 : alloc.vec.Vec Place} (hi : Both (Id map) plan.build_id id) (d3 : ds3.val = ds2.val ++ id.toList.map place)
        (run : finish ops2 ds3 (alloc.vec.Vec.deref first,repairs,alloc.vec.Vec.deref posts) (alloc.vec.Vec.deref plan.code_rewrites) id = ok (.Ok out)) :
        Accepted map plan out first repairs posts names rows meta_ := by
      obtain ⟨rfl,o,off,kept⟩ := finish_sound run
      refine ⟨pending,loads,ef,er,ep,by simpa [alloc.vec.Vec.deref] using each,hm,hi,?_,fun up => ?_,by simpa [alloc.vec.Vec.deref] using kept⟩
      · rw [o,o2,o1,start]; simp [alloc.vec.Vec.deref]
      · have := off fun d m => by
          rw [d3,d2,d1] at m
          simp only [List.mem_append] at m
          rcases m with ((m | m) | m) | m
          · exact up d m
          · obtain ⟨row,mr,m⟩ := List.mem_flatMap.mp m
            obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mr
            obtain ⟨_,_,p⟩ := (List.forall₂_iff_get.mp each).2 i (by rw [each.length_eq]; exact lt) lt
            exact claims_up p d m
          · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
            cases h : meta_ with
            | none => simp [h] at mp
            | some q =>
              obtain rfl : p = q := by simpa [h] using mp
              cases h' : plan.metadata with
              | none => simp [h,h',Both] at hm
              | some x => rw [h,h'] at hm; have a := hm.start; have b := hm.stop; change p.output.start.val ≤ p.output.end.val; omega
          · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
            cases h : out.build_id with
            | none => simp [h] at mp
            | some q =>
              obtain rfl : p = q := by simpa [h] using mp
              cases h' : plan.build_id with
              | none => simp [h,h',Both] at hi
              | some x => rw [h,h'] at hi; have a := hi.start; have b := hi.stop; change p.start.val ≤ p.end.val; omega
        rw [d3,d2,d1] at this
        exact this
    cases h : plan.build_id with
    | none =>
      rw [h] at run
      exact done_ (id := none) (by simp [h,Both]) (by simp) run
    | some d =>
      rw [h] at run
      dsimp only at run
      one_step run as ⟨r,ds3⟩ ei
      rcases r with r | r <;> (one_step run as c ec; have ec := ok_injective ec; subst ec)
      · obtain ⟨is,d3⟩ := id_sound ei
        exact done_ (id := some r) (by simpa [h,Both] using is) (by simpa using d3) run
      · exfalso
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  cases h : plan.metadata with
  | none =>
    rw [h] at eo'
    obtain rfl : none = o := by simpa [core.option.Option.as_deref] using eo'
    exact ⟨first,repairs,posts,names,rows,none,rest (by simp [h,Both]) (by simp) (by simp) run⟩
  | some m =>
    rw [h] at eo'
    obtain rfl : some m = o := by simpa [core.option.Option.as_deref,core.ops.deref.DerefBoxInst,alloc.boxed.Box.deref] using eo'
    dsimp only at run
    one_step run as ⟨r,ds2⟩ em
    rcases r with r | r <;> (one_step run as c ec; have ec := ok_injective ec; subst ec)
    · obtain ⟨p,rfl,is,d2⟩ := meta_sound em
      dsimp only at run
      one_step run as ops2 e2
      exact ⟨first,repairs,posts,names,rows,some p,rest (by simpa [h,Both] using is) (by simpa using pushed e2) (by simpa using d2) run⟩
    · exfalso
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

#print axioms files_sound
#print axioms finish_sound
#print axioms meta_sound
#print axioms id_sound
#print axioms plan_sound

end PlanFiles
