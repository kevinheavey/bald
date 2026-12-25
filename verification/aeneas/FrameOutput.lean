import EhFrame
import FrameGather
import FrameSection
import ParLaws

/-! `collect_with_policy` gives the collector of a small link what `parse_section` returns for each input section, in order. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open bald_input_types (InputSectionId)
namespace FrameOutput
variable {σ : Type} [Foreign σ] [Calls σ]
local instance : Inhabited Bool := ⟨false⟩

deriving instance DecidableEq for bald_eh_frame_policy.Table

abbrev Keys := alloc.vec.Vec bald_eh_frame.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey
abbrev Found := bald_eh_frame.bald_eh_frame_collect.Found
/-- What `parse_section` returns. -/
abbrev Parsed (σ : Type) [Foreign σ] [Calls σ] :=
  alloc.vec.Vec bald_eh_frame.bald_eh_frame_collect.Rec × alloc.vec.Vec CieKey × Found × Option (bald_eh_frame_plan.Tracker)

def keys (x : Parsed σ) : Keys := (x.1,x.2.1)

/-- The plan of the header after one more section. -/
def join (header : Option bald_eh_frame_policy.HeaderPlanBuilder) (x : Parsed σ) : Result (Option bald_eh_frame_policy.HeaderPlanBuilder) :=
  match header, x.2.2.2 with
  | some h, some t => do
    let b ← bald_eh_frame_plan.Tracker.finish t
    let h ← bald_eh_frame_policy.HeaderPlanBuilder.append h b
    ok (some h)
  | h, _ => ok h

/-- The plan of the header after these sections. -/
inductive Joins : Option bald_eh_frame_policy.HeaderPlanBuilder → List (Parsed σ) → Option bald_eh_frame_policy.HeaderPlanBuilder → Prop
  | nil {h} : Joins h [] h
  | cons {h h' last x xs} : join h x = ok h' → Joins h' xs last → Joins h (x :: xs) last

theorem unplanned : ∀ xs : List (Parsed σ), Joins none xs none
  | [] => .nil
  | _ :: xs => .cons rfl (unplanned xs)

/-- None of the section's pointers is converted. -/
def Plain (x : Parsed σ) : Prop := x.2.2.1.relative = false ∧ x.2.2.1.opaque = false

theorem gathering : ∀ (xs : List (Parsed σ)) (ss : List InputSectionId) (all : Slice InputSectionId) (i : Nat)
    (iter : alloc.vec.into_iter.IntoIter (core.result.Result (Parsed σ) anyhow.Error)) (header last : Option bald_eh_frame_policy.HeaderPlanBuilder)
    (input : Found) (unsorted : alloc.vec.Vec InputSectionId) (n : Std.Usize) (kept : alloc.vec.Vec Keys),
    all.val.drop i = ss → iter.val = xs.map .Ok → ss.length = xs.length → (∀ x ∈ xs, Plain x) → Joins header xs last →
    n.val+(xs.map (·.1.val.length)).sum ≤ Std.Usize.max → kept.val.length+xs.length ≤ Std.Usize.max → unsorted.val.length+xs.length ≤ Std.Usize.max →
    ∃ g : Gathered, gather_loop (σ := σ) ⟨⟨all,i⟩,iter⟩ header input unsorted n kept = ok (.Ok g) ∧ g.kept.val = kept.val ++ xs.map keys ∧
      g.records.val = n.val+(xs.map (·.1.val.length)).sum ∧ g.header = last ∧
      g.input.relative = input.relative ∧ g.input.opaque = input.opaque ∧ ∀ s ∈ g.unsorted.val, s ∈ unsorted.val ∨ s ∈ ss := by
  intro xs
  induction xs with
  | nil =>
    intro ss all i iter header last input unsorted n kept at_ _ long _ folds _ _ _
    cases List.length_eq_zero_iff.mp long
    cases folds
    refine ⟨⟨kept,n,unsorted,input,header⟩,LoopRounds.last ?_,by simp,by simp,rfl,rfl,rfl,fun _ => .inl⟩
    simp only [gather_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,LoopRounds.noItem _ _ at_,bind_ok,uncurry]
  | cons x xs ih =>
    intro ss all i iter header last input unsorted n kept at_ here long plain folds small room more
    cases ss with
    | nil => cases long
    | cons s ss =>
      obtain ⟨step,rest,_⟩ := LoopRounds.item all i s ss at_
      obtain ⟨iter',step',here'⟩ := FrameGather.next_some iter _ (xs.map .Ok) here
      obtain ⟨rs,ks,f,proof⟩ := x
      obtain ⟨b,c⟩ := plain _ List.mem_cons_self
      simp only at b c
      simp only [List.map_cons,List.sum_cons,List.length_cons] at small room more
      obtain ⟨marked,marks,few,from_⟩ : ∃ v, (if f.unsorted = true then alloc.vec.Vec.push unsorted s else ok unsorted) = ok v ∧ v.val.length ≤ unsorted.val.length+1 ∧
          ∀ y ∈ v.val, y ∈ unsorted.val ∨ y = s := by
        cases f.unsorted with
        | false => exact ⟨unsorted,rfl,Nat.le_succ _,fun _ => .inl⟩
        | true =>
          obtain ⟨v,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec unsorted s (by omega))
          exact ⟨v,run,by rw [is]; simp,fun y h => by rw [is] at h; simpa using h⟩
      obtain ⟨m,add,wrap,sum⟩ := Straight.plusSize n (alloc.vec.Vec.len rs) (by simp; omega)
      obtain ⟨kept',push,is⟩ : ∃ v, alloc.vec.Vec.push kept (rs,ks) = ok v ∧ v.val = kept.val ++ [(rs,ks)] := by
        obtain ⟨v,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec kept (rs,ks) (by omega))
        exact ⟨v,run,is⟩
      cases folds with
      | @cons _ h _ _ _ one folds =>
        have sum : m.val = n.val+rs.val.length := by simpa using sum
        obtain ⟨g,run,k,r,p,x,y,z⟩ := ih ss all (i+1) iter' h last ⟨input.unsorted,input.cfi || f.cfi,input.relative || f.relative,input.opaque || f.opaque,input.empty_target || f.empty_target⟩
          marked m kept' rest here' (by simpa using long) (fun x mem => plain x (List.mem_cons_of_mem _ mem)) folds (by omega) (by rw [is]; simp; omega) (by omega)
        refine ⟨g,(LoopRounds.more ?_).trans run,by rw [k,is]; simp [keys],by rw [r,sum]; simp; omega,p,by rw [x]; simp [b],by rw [y]; simp [c],fun u h => ?_⟩
        rotate_left
        · rcases z u h with h | h
          · exact (from_ u h).imp_right fun e => by simp [e]
          · exact .inr (List.mem_cons_of_mem _ h)
        have pure_ {α : Type} (x : α) : lift x = ok x := rfl
        have both := And.intro (And.intro add wrap) @pure_
        simp only [gather_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,step',bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,marks]
        cases header with
        | none =>
          obtain rfl : none = h := by simpa [join] using one
          simp only [bind_ok,both,push]
        | some header =>
          cases proof with
          | none =>
            obtain rfl : some header = h := by simpa [join] using one
            simp only [bind_ok,both,push]
          | some t =>
            simp only [join] at one
            cases ends : bald_eh_frame_plan.Tracker.finish t using Result.cases with
            | ret b =>
              simp only [ends,bind_ok] at one
              cases adds : bald_eh_frame_policy.HeaderPlanBuilder.append header b using Result.cases with
              | ret h' =>
                simp only [adds,bind_ok,ok.injEq] at one
                subst one
                simp only [bind_ok,ends,adds,both,push]
              | vis e k => simp [adds] at one
              | div => simp [adds] at one
            | vis e k => simp [ends] at one
            | div => simp [ends] at one

/-- If each item answers, `any` finds one that says yes, or there is none. -/
theorem finds_any {T P : Type} (pred : core.ops.function.FnMut P T Bool) (p : P) (s : Slice T) : ∀ (xs : List T) (i : Nat), s.val.drop i = xs →
    (∀ x ∈ xs, ∃ b, pred.call_mut p x = ok (b,p)) → ∃ b it, core.slice.iter.IteratorSliceIter.any pred ⟨s,i⟩ p = ok (b,it) ∧
      (b = true → ∃ x ∈ xs, pred.call_mut p x = ok (true,p)) := by
  intro xs i at_ answers
  suffices h : ∃ o it, core.iter.traits.iterator.Iterator.find.default (core.iter.traits.iterator.IteratorSliceIter T) pred ⟨s,i⟩ p = ok (o,it) ∧
      (o.isSome → ∃ x ∈ xs, pred.call_mut p x = ok (true,p)) by
    obtain ⟨o,it,run,is⟩ := h
    exact ⟨o.isSome,it,by simp only [core.slice.iter.IteratorSliceIter.any,core.iter.traits.iterator.Iterator.any.default,run,bind_ok,uncurry],is⟩
  unfold core.iter.traits.iterator.Iterator.find.default
  induction xs generalizing i with
  | nil => exact ⟨none,⟨s,i⟩,LoopRounds.last (by simp only [LoopRounds.noItem _ _ at_,bind_ok,uncurry]),by simp⟩
  | cons x xs ih =>
    obtain ⟨step,rest,_⟩ := LoopRounds.item s i x xs at_
    obtain ⟨b,one⟩ := answers x List.mem_cons_self
    cases b with
    | true => exact ⟨some x,⟨s,i+1⟩,LoopRounds.last (by simp only [step,bind_ok,uncurry,one,ite_true]),fun _ => ⟨x,List.mem_cons_self,one⟩⟩
    | false =>
      obtain ⟨o,it,run,is⟩ := ih (i+1) rest fun y m => answers y (List.mem_cons_of_mem _ m)
      refine ⟨o,it,(LoopRounds.more ?_).trans run,fun h => (is h).imp fun _ y => ⟨List.mem_cons_of_mem _ y.1,y.2⟩⟩
      simp only [step,bind_ok,uncurry,one,Bool.false_eq_true,ite_false]

/-- An input section of the link that has bytes. -/
structure There (files : Slice bald_input_types.ObjectFile) (at_ : InputSectionId) : Prop where
  read : ∃ obj head data, Slice.index_usize files (UScalar.cast .Usize at_.file) = ok obj ∧
    Slice.index_usize obj.sections (UScalar.cast .Usize at_.section) = ok head ∧
    bald_input_types.ObjectFile.section_bytes (σ := σ) obj (UScalar.cast .Usize at_.section) = ok (.Ok data)

/-- An input section that starts with an end mark. That of `crtend.o` has nothing else. -/
def Ends (files : Slice bald_input_types.ObjectFile) (at_ : InputSectionId) : Prop :=
  ∃ obj data, Slice.index_usize files (UScalar.cast .Usize at_.file) = ok obj ∧
    bald_input_types.ObjectFile.section_bytes (σ := σ) obj (UScalar.cast .Usize at_.section) = ok (.Ok data) ∧ data.val.take 4 = [0#u8,0#u8,0#u8,0#u8]

/-- The size of the output section: that of its records, or an end mark if it has none and an input has one. -/
def Sized (files : Slice bald_input_types.ObjectFile) (sections : List InputSectionId) (size size' : Std.U64) : Prop :=
  size' = size ∨ size.val = 0 ∧ size'.val = 4 ∧ ∃ s ∈ sections, Ends (σ := σ) files s

/-- The functions of other crates that `collect_with_policy` calls once it has the records are the shipped ones: one joins lists,
and the others print. The one that warns of records behind an end mark is Bald's own, and only has to
return. It panics for a section that is not in the files. -/
structure Linked (σ : Type) [Foreign σ] [Calls σ] : Prop where
  flatten : ∀ {T : Type} par (parts : alloc.vec.Vec (alloc.vec.Vec T)), (parts.val.map (·.val)).flatten.length ≤ Std.Usize.max →
    ∃ v, bald_parallel_write.par_flatten (σ := σ) par parts = ok v ∧ v.val = (parts.val.map (·.val)).flatten
  warn : ∀ d a, bald_args_diagnostics.Diagnostics.warn (σ := σ) d a = ok ()
  hidden : ∀ d files (sections : Slice InputSectionId), (∀ s ∈ sections.val, There (σ := σ) files s) → warn_about_hidden_records (σ := σ) d files sections = ok ()

/-- The plan of the header leaves the records alone. -/
theorem plans (linked : Linked σ) (d : bald_args_diagnostics.Diagnostics) (eh : bald_layout_script_types.EhFrames) (b : bald_eh_frame_policy.HeaderPlanBuilder) :
    ∃ eh', bald_eh_frame_plan.plan (σ := σ) d eh b = ok eh' ∧ eh'.frags = eh.frags ∧ eh'.size = eh.size ∧
      (eh'.table ≠ .Omit → eh'.fde_count = eh.fde_count) := by
  obtain ⟨p,finish⟩ : ∃ p, bald_eh_frame_policy.HeaderPlanBuilder.finish b = ok p := by
    unfold bald_eh_frame_policy.HeaderPlanBuilder.finish bald_eh_frame_policy.HeaderPlanBuilder.omit
    repeat' split
    all_goals exact ⟨_,rfl⟩
  have eq (t : bald_eh_frame_policy.Table) : bald_eh_frame_policy.Table.Insts.CoreCmpPartialEqTable.eq t .Omit = ok (decide (t = .Omit)) := by
    cases t <;> simp [bald_eh_frame_policy.Table.Insts.CoreCmpPartialEqTable.eq,Discriminant.read_discriminant,bald_eh_frame_policy.Table.read_discriminant]
  unfold bald_eh_frame_plan.plan
  simp only [finish,bind_ok,eq,decide_eq_true_eq]
  by_cases omitted : p.table = .Omit
  · have text (t : Str) : ∃ a, core.fmt.Arguments.from_str t = ok a := ⟨_,rfl⟩
    obtain ⟨a,text⟩ := text (toStr "error in .eh_frame; no .eh_frame_hdr table will be created")
    simp only [omitted,ite_true,bind_ok,text,linked.warn]
    refine ⟨_,rfl,?_⟩
    exact ⟨rfl,rfl,fun h => (h rfl).elim⟩
  · simp only [omitted,ite_false,bind_ok]
    exact ⟨_,rfl,rfl,rfl,fun _ => rfl⟩

/-- `describe` leaves the records that the collector found. -/
theorem described (linked : Linked σ) (par : bald_par.Par) (d : bald_args_diagnostics.Diagnostics) (files : Slice bald_input_types.ObjectFile)
    (sections : Slice InputSectionId) (there : ∀ s ∈ sections.val, There (σ := σ) files s) (p : bald_eh_frame.bald_eh_frame_policy.Policy) (input : Found)
    (plain : input.relative = false) (header : Option bald_eh_frame_policy.HeaderPlanBuilder) (eh : bald_layout_script_types.EhFrames) :
    ∃ eh', describe (σ := σ) par d files sections p input header eh = ok (.Ok (),eh') ∧ eh'.frags = eh.frags ∧ Sized (σ := σ) files sections.val eh.size eh'.size ∧
      (eh'.table ≠ .Omit → eh'.fde_count = eh.fde_count) := by
  let pred := describe.closure.Insts.CoreOpsFunctionFnMutTupleShared6InputSectionIdBool (σ := σ)
  have tells : ∀ s ∈ sections.val, ∃ b, pred.call_mut files s = ok (b,files) ∧ (b = true → Ends (σ := σ) files s) := by
    intro s m
    obtain ⟨obj,head,data,a,b,c⟩ := (there s m).read
    refine ⟨((Array.repeat 4#usize 0#u8).to_slice.val.map UScalar.val).isPrefixOf (data.val.map UScalar.val),?_,fun h => ⟨obj,data,a,c,?_⟩⟩
    · simp only [pred,describe.closure.Insts.CoreOpsFunctionFnMutTupleShared6InputSectionIdBool.call_mut,bald_input_types.InputSectionId.impl.section,
        bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,bald_input_types.FileId.index,bind_ok,a]
      simp only [c,bind_ok,core.result.Result.is_ok_and,describe.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared10SliceU8Bool.call_once,lift,core.slice.Slice.starts_with_u8]
    · obtain ⟨rest,h⟩ := List.isPrefixOf_iff_prefix.mp h
      have zeros : (data.val.map UScalar.val).take 4 = [0,0,0,0] := by
        rw [← h]; simp [Array.repeat,Array.to_slice,List.replicate]
      refine List.map_injective_iff.mpr (fun a b => UScalar.eq_of_val_eq) ?_
      rw [List.map_take,zeros]; rfl
  obtain ⟨found_,it,looks,shown⟩ := finds_any pred files sections sections.val 0 rfl fun s m => (tells s m).imp fun _ h => h.1
  obtain ⟨n,size,sized⟩ : ∃ n, (if eh.size = 0#u64 then do
      let i1 ← core.slice.Slice.iter sections
      let (b, _) ← core.slice.iter.IteratorSliceIter.any describe.closure.Insts.CoreOpsFunctionFnMutTupleShared6InputSectionIdBool i1 files
      if b then ok 4#u64 else ok eh.size
    else ok eh.size) = ok n ∧ Sized (σ := σ) files sections.val eh.size n := by
    have start : core.slice.Slice.iter sections = ok ⟨sections,0⟩ := rfl
    simp only [pred] at looks
    split
    · rename_i zero
      simp only [start,bind_ok,looks,uncurry]
      cases found_ with
      | false => exact ⟨_,rfl,.inl rfl⟩
      | true =>
        obtain ⟨s,m,yes⟩ := shown rfl
        obtain ⟨b,run,ends⟩ := tells s m
        rw [run] at yes
        exact ⟨4#u64,rfl,.inr ⟨by rw [zero]; rfl,rfl,s,m,ends (by simpa using yes)⟩⟩
    · exact ⟨_,rfl,.inl rfl⟩
  have power : ∃ m, rayon.iter.ParallelIterator.max.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator
      (rayon.slice.Iter.Insts.RayonIterParallelIteratorSharedDataT InputSectionId) (describe.closure_1.Insts.CoreOpsFunctionFnTupleShared6InputSectionIdU8 (σ := σ)))
      core.cmp.OrdU8 ⟨⟨par,sections⟩,files⟩ = ok m := by
    obtain ⟨ys,run,_⟩ := ParLaws.each_ok ((describe.closure_1.Insts.CoreOpsFunctionFnTupleShared6InputSectionIdU8 (σ := σ)).call files) (fun _ _ => True)
      sections.val fun s m => by
        obtain ⟨obj,head,data,a,b,_⟩ := (there s m).read
        simp only [describe.closure_1.Insts.CoreOpsFunctionFnTupleShared6InputSectionIdU8.call,bald_input_types.InputSectionId.impl.section,
          bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,bald_input_types.FileId.index,bind_ok,a,b,lift]
        exact ⟨_,rfl,trivial⟩
    obtain ⟨r,drive,all⟩ := ParLaws.gives_map _ files (ParLaws.gives_iter par sections) run
    have most : ∀ (xs : List Std.U8) x, ∃ y, xs.foldlM (rayon.iter.ParallelIterator.larger core.cmp.OrdU8) x = ok y := by
      intro xs
      induction xs with
      | nil => exact fun x => ⟨x,rfl⟩
      | cons y ys ih =>
        intro x
        obtain ⟨z,run⟩ : ∃ z, rayon.iter.ParallelIterator.larger core.cmp.OrdU8 x y = ok z := by
          simp [rayon.iter.ParallelIterator.larger]
        obtain ⟨w,rest⟩ := ih z
        exact ⟨w,by rw [List.foldlM_cons,run]; exact (bind_ok _ _).trans rest⟩
    simp only [rayon.iter.ParallelIterator.max.default,drive,bind_ok]
    cases r.all with
    | nil => exact ⟨none,rfl⟩
    | cons x xs =>
      obtain ⟨y,run⟩ := most xs x
      exact ⟨some y,by simp only [run,bind_ok]⟩
  obtain ⟨m,power⟩ := power
  have kind : ∃ t, core.option.Option.map_or (describe.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6InputSectionIdU32 (σ := σ))
      sections.val[0]? bald_elf_types.SHT_PROGBITS files = ok t := by
    cases h : sections.val[0]? with
    | none => exact ⟨_,rfl⟩
    | some s =>
      obtain ⟨obj,head,data,a,b,_⟩ := (there s (List.mem_of_getElem? h)).read
      simp only [core.option.Option.map_or,describe.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6InputSectionIdU32.call_once,
        bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,bald_input_types.FileId.index,
        bind_ok,a,b]
      exact ⟨_,rfl⟩
  obtain ⟨t,kind⟩ := kind
  have first : core.slice.Slice.first sections = ok sections.val[0]? := by simp [core.slice.Slice.first,List.head?_eq_getElem?]
  have flag : ∃ i, bald_eh_frame_policy.input (core.convert.num.FromUsizeBool.from input.cfi) p.lld = ok i := by
    unfold bald_eh_frame_policy.input; split <;> [skip;split] <;> exact ⟨_,rfl⟩
  obtain ⟨i,flag⟩ := flag
  unfold describe
  simp only [size,bald_par.Par.iter,rayon.iter.IntoParallelRefIterator.Blanket,SharedDataSlice.Insts.RayonIterIntoParallelIteratorIterSharedDataT,
    rayon.iter.ParallelIterator.map.default,bind_ok,power,first,kind,lift,flag,plain,Bool.false_eq_true,ite_false]
  have same : ∀ a b, bald_eh_frame_policy.Table.Insts.CoreCmpPartialEqTable.eq a b = ok (decide (a = b)) := by
    intro a b; cases a <;> cases b <;> simp [bald_eh_frame_policy.Table.Insts.CoreCmpPartialEqTable.eq,Aeneas.Std.Discriminant.read_discriminant,
      bald_eh_frame_policy.Table.read_discriminant]
  obtain ⟨t',type⟩ : ∃ t', (if p.lld = true then ok bald_elf_types.SHT_PROGBITS else ok t) = ok t' := by split <;> exact ⟨_,rfl⟩
  simp only [type,bind_ok]
  have last {r : Result (core.result.Result Unit anyhow.Error × bald_layout_script_types.EhFrames)}
      (h : ∃ eh', r = ok (.Ok (),eh') ∧ eh'.frags = eh.frags ∧ eh'.size = n ∧ (eh'.table ≠ .Omit → eh'.fde_count = eh.fde_count)) :
      ∃ eh', r = ok (.Ok (),eh') ∧ eh'.frags = eh.frags ∧ Sized (σ := σ) files sections.val eh.size eh'.size ∧ (eh'.table ≠ .Omit → eh'.fde_count = eh.fde_count) :=
    h.imp fun _ h => ⟨h.1,h.2.1,by rw [h.2.2.1]; exact sized,h.2.2.2⟩
  refine last ?_
  have settle : ∀ eh1 : bald_layout_script_types.EhFrames, eh1.frags = eh.frags ∧ eh1.size = n ∧ (eh1.table ≠ .Omit → eh1.fde_count = eh.fde_count) →
      ∀ rest : bald_layout_script_types.EhFrames → Result (core.result.Result Unit anyhow.Error × bald_layout_script_types.EhFrames),
      (∃ eh', rest eh1 = ok (.Ok (),eh') ∧ (eh' = eh1 ∨ eh1.table ≠ .Omit ∧ eh' = {eh1 with table := .Unique, count_estimated := true})) →
      ∃ eh', rest eh1 = ok (.Ok (),eh') ∧ eh'.frags = eh.frags ∧ eh'.size = n ∧ (eh'.table ≠ .Omit → eh'.fde_count = eh.fde_count) := by
    rintro eh1 ⟨a,b,c⟩ rest ⟨eh',run,rfl | ⟨some_,rfl⟩⟩
    · exact ⟨_,run,a,b,c⟩
    · exact ⟨_,run,a,b,fun _ => c some_⟩
  have mid : ∀ (first : Result bald_layout_script_types.EhFrames) (rest : bald_layout_script_types.EhFrames → Result (core.result.Result Unit anyhow.Error × bald_layout_script_types.EhFrames)),
      (∃ eh1, first = ok eh1 ∧ eh1.frags = eh.frags ∧ eh1.size = n ∧ (eh1.table ≠ .Omit → eh1.fde_count = eh.fde_count)) →
      (∀ eh1, ∃ eh', rest eh1 = ok (.Ok (),eh') ∧ (eh' = eh1 ∨ eh1.table ≠ .Omit ∧ eh' = {eh1 with table := .Unique, count_estimated := true})) →
      ∃ eh', (first >>= rest) = ok (.Ok (),eh') ∧ eh'.frags = eh.frags ∧ eh'.size = n ∧ (eh'.table ≠ .Omit → eh'.fde_count = eh.fde_count) := by
    rintro _ rest ⟨eh1,rfl,keeps⟩ last
    rw [bind_tc_ok]
    exact settle eh1 keeps rest (last eh1)
  refine mid _ _ ?_ fun eh1 => ?_
  · cases input.opaque with
    | true => exact ⟨_,rfl,rfl,rfl,fun h => absurd rfl h⟩
    | false =>
      cases header with
      | none => 
        cases p.header
        · exact ⟨{eh with size := n, input_type := t', input_align_power := core.option.Option.unwrap_or m 0#u8, input := i, header_implied := p.implied},
            by simp,rfl,rfl,fun _ => rfl⟩
        · exact ⟨{eh with size := n, input_type := t', input_align_power := core.option.Option.unwrap_or m 0#u8, input := i, header_implied := p.implied, table := .Unique, count_estimated := true},
            by simp,rfl,rfl,fun _ => rfl⟩
      | some h =>
        obtain ⟨eh',run,a,b,c⟩ := plans linked d {eh with size := n, input_type := t', input_align_power := core.option.Option.unwrap_or m 0#u8, input := i, header_implied := p.implied} h
        exact ⟨eh',run,a,b,c⟩
  · obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8,table,proof,t9,t10,t11,t12⟩ := eh1
    cases p.header <;> cases p.lld <;> cases input.empty_target <;> cases table <;> rcases proof with _ | ⟨x,y,_ | _⟩ <;>
      simp [same,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.Option.as_ref,core.option.Option.is_some_and,
        describe.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared6BoxHeaderProofBool.call_once]

/-- The items of a slice and their places. -/
theorem numbered {T : Type} (s : Slice T) : ∀ (xs : List T) (i : Std.Usize), s.val.drop i.val = xs →
    ∃ rows, (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter T)).Yields ⟨⟨s,i.val⟩,i⟩ rows ∧
      rows.map (fun r => (r.2,r.1.val)) = xs.zipIdx i.val := by
  intro xs
  induction xs with
  | nil =>
    intro i at_
    exact ⟨[],.nil (t := ⟨⟨s,i.val⟩,i⟩) (by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,LoopRounds.noItem _ _ at_]),rfl⟩
  | cons x xs ih =>
    intro i at_
    obtain ⟨step,rest,_⟩ := LoopRounds.item s i.val x xs at_
    have lt : i.val < s.val.length := by
      have := congrArg List.length at_; simp at this; omega
    obtain ⟨n,add,wrap,sum⟩ := Straight.plusSize i 1#usize (by have := s.property; simp; omega)
    have sum : n.val = i.val+1 := by simpa using sum
    obtain ⟨rows,yields,are⟩ := ih n (by rw [sum]; exact rest)
    refine ⟨(i,x) :: rows,.cons (t := ⟨⟨s,n.val⟩,n⟩) ?_ yields,by simp [are,sum]⟩
    have both := And.intro add wrap
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,step,bind_ok,uncurry,both,sum]

/-- Where the link's `.eh_frame` input sections are: the file and the section of each. -/
def places (placements : List (Slice bald_layout_placement.Placement)) : List (Nat × Nat) :=
  placements.zipIdx.flatMap fun p => (p.1.val.zipIdx.filter fun q => q.1.out_sec = bald_layout_placement.EH_FRAME_SEC).map fun q => (p.2,q.2)

def place (s : InputSectionId) : Nat × Nat := (s.file.val,s.section.val)

theorem small (n : Std.Usize) (h : n.val < 2^32) : (n <= UScalar.cast .Usize core.num.U32.MAX) := by
  have : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = Std.U32.max := by
    simp [Std.U32.rMax,Std.U32.max,Std.U32.numBits]
  change n.val ≤ _
  rw [this]; simp [Std.U32.max,Std.U32.numBits]; omega

theorem checked {a : Prop} [Decidable a] (h : a) : massert a = ok () := by simp only [massert,h,ite_true]

/-- The sections of one file. -/
theorem of_file {placements : Slice (Slice bald_layout_placement.Placement)} {f : Std.Usize} {placed : Slice bald_layout_placement.Placement}
    (at_ : placements.val[f.val]? = some placed) (few : f.val < 2^32) (short : placed.val.length ≤ 2^32) :
    ∃ v, input_sections.closure.Insts.CoreOpsFunctionFnTupleUsizeVecInputSectionId.call placements f = ok v ∧
      v.val.map place = (placed.val.zipIdx.filter fun q => q.1.out_sec = bald_layout_placement.EH_FRAME_SEC).map fun q => (f.val,q.2) := by
  have get : Slice.index_usize placements f = ok placed := by simp [Slice.index_usize,at_]
  obtain ⟨rows,yields,are⟩ := numbered placed placed.val 0#usize rfl
  have one := yields.filter input_sections.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeShared5PlacementBool ()
    (fun r => decide (r.2.out_sec = bald_layout_placement.EH_FRAME_SEC)) (fun r _ => by
      simp only [input_sections.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeShared5PlacementBool.call_mut,uncurry,
        bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,bind_ok])
  have low : ∀ r ∈ rows, r.1.val < 2^32 := fun r m => by
    have : (r.2,r.1.val) ∈ placed.val.zipIdx := by
      have := List.mem_map_of_mem (f := fun r : Std.Usize × bald_layout_placement.Placement => (r.2,r.1.val)) m
      rw [are] at this; simpa using this
    have := List.snd_lt_of_mem_zipIdx this
    omega
  have two := one.map input_sections.closure.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared5PlacementInputSectionId f
    (fun r => (⟨UScalar.cast .U32 f,UScalar.cast .U32 r.1⟩ : InputSectionId)) (fun r m => by
      have h1 := small f few
      have h2 := small r.1 (low r (List.mem_filter.mp m).1)
      have pure_ {α : Type} (x : α) : lift x = ok x := rfl
      have both := And.intro (And.intro (checked h1) (checked h2)) @pure_
      simp only [input_sections.closure.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared5PlacementInputSectionId.call_mut,uncurry,
        bald_input_types.InputSectionId.from_usize_unchecked,bald_input_types.FileId.from_usize_unchecked,
        bald_input_types.SectionId.from_usize_unchecked,bald_input_types.InputSectionId.new,both,bind_ok])
  have count : rows.length = placed.val.length := by have := congrArg List.length are; simpa using this
  obtain ⟨v,run,is⟩ := two.collect (by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [count]; exact placed.property))
  refine ⟨v,?_,?_⟩
  · simp only [input_sections.closure.Insts.CoreOpsFunctionFnTupleUsizeVecInputSectionId.call,get,bind_ok,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
      core.iter.traits.iterator.Iterator.filter.default,
      core.iter.traits.iterator.Iterator.map.default]
    exact run
  · rw [is,List.map_map]
    have : placed.val.zipIdx = rows.map fun r => (r.2,r.1.val) := by rw [are]; rfl
    rw [this,List.filter_map,List.map_map]
    refine List.map_congr_left fun r m => ?_
    have lt := low r (List.mem_filter.mp m).1
    simp only [Function.comp,place]
    refine Prod.ext ?_ ?_
    · exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 f (by scalar_tac)
    · exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 r.1 (by scalar_tac)

/-- `input_sections` finds the sections that the layout placed in `.eh_frame`, in the order of the link. -/
theorem inputs (linked : Linked σ) (par : bald_par.Par) (placements : Slice (Slice bald_layout_placement.Placement)) (few : placements.val.length ≤ 2^32)
    (short : ∀ p ∈ placements.val, p.val.length ≤ 2^32) (room : (places placements.val).length ≤ Std.Usize.max) :
    ∃ v, input_sections (σ := σ) par placements = ok v ∧ v.val.map place = places placements.val := by
  let here (p : Slice bald_layout_placement.Placement × Nat) : List (Nat × Nat) :=
    (p.1.val.zipIdx.filter fun q => q.1.out_sec = bald_layout_placement.EH_FRAME_SEC).map fun q => (p.2,q.2)
  let numbers := rayon.range.IterUsize.items ⟨0#usize,Slice.len placements⟩
  have len : numbers.length = placements.val.length := by simp [numbers,rayon.range.IterUsize.items]
  have nth : ∀ i (h : i < numbers.length), numbers[i].val = i := fun i h => by simp [numbers,rayon.range.IterUsize.items]
  obtain ⟨ys,run,rel⟩ := ParLaws.each_ok (input_sections.closure.Insts.CoreOpsFunctionFnTupleUsizeVecInputSectionId.call placements)
    (fun f v => ∃ placed, placements.val[f.val]? = some placed ∧ v.val.map place = here (placed,f.val)) numbers fun f m => by
      obtain ⟨i,h,rfl⟩ := List.getElem_of_mem m
      have lt : i < placements.val.length := by omega
      have at_ : placements.val[numbers[i].val]? = some placements.val[i] := by rw [nth]; exact List.getElem?_eq_getElem lt
      obtain ⟨v,run,is⟩ := of_file at_ (by rw [nth]; omega) (short _ (List.getElem_mem lt))
      exact ⟨v,run,_,at_,is⟩
  have same : ys.map (fun v => v.val.map place) = placements.val.zipIdx.map here := by
    refine List.ext_getElem (by simp [← rel.length_eq,len]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1
    have h0 : i < numbers.length := by rw [rel.length_eq]; exact h1
    obtain ⟨placed,at_,is⟩ := (List.forall₂_iff_get.mp rel).2 i h0 h1
    simp only [List.get_eq_getElem] at at_ is
    rw [nth] at at_ is
    have : placed = placements.val[i]'(by omega) := by
      rw [List.getElem?_eq_getElem (by omega)] at at_; exact (Option.some.inj at_).symm
    simp [is,this]
  obtain ⟨v,got,vals⟩ := ParLaws.collect_ok (ParLaws.gives_map
    input_sections.closure.Insts.CoreOpsFunctionFnTupleUsizeVecInputSectionId placements (ParLaws.gives_numbers par ⟨0#usize,Slice.len placements⟩) run)
    (by rw [← rel.length_eq,len]; exact placements.property)
  have whole : ((v.val.map (·.val)).flatten).map place = places placements.val := by
    rw [vals,List.map_flatten,List.map_map,places,List.flatMap_def]
    exact congrArg List.flatten same
  obtain ⟨w,flat,is⟩ := linked.flatten par v (by
    have := congrArg List.length whole
    rw [List.length_map] at this; omega)
  refine ⟨w,?_,by rw [is]; exact whole⟩
  simp only [input_sections,bald_par.Par.into_iter,core.ops.range.Range.Insts.RayonIterIntoParallelIteratorIterClause0_Item,bind_ok,
    rayon.iter.ParallelIterator.map.default,got,flat]

theorem workers (n : Std.Usize) :
    ∃ up, bald_performance_policy.unwind.PRODUCTION = ok up ∧ up.parallel_fragments n = ok (decide (65536 ≤ n.val)) := by
  obtain ⟨m,shift,is⟩ : ∃ m, (1#usize <<< 16#i32 : Result Std.Usize) = ok m ∧ m.val = 65536 := by
    have wide : 16 < UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    refine ⟨_,Straight.shl 1#usize 16#i32 ⟨by simp,by simpa using wide⟩,?_⟩
    change ((1#usize : Std.Usize).bv <<< 16).toNat = 65536
    have one : BitVec.toNat (1#usize : Std.Usize).bv = 1 := rfl
    rw [BitVec.toNat_shiftLeft,one]
    rw [Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (by omega) wide)
  unfold bald_performance_policy.unwind.PRODUCTION
  refine ⟨⟨m⟩,by simp only [shift,bind_ok],?_⟩
  have : n ≥ m ↔ 65536 ≤ n.val := by change m.val ≤ n.val ↔ _; rw [is]
  simp [bald_performance_policy.unwind.UnwindPolicy.parallel_fragments,this]

/-- The collector for this number of records, which is one for large links from 65,536 records on. -/
def collector (σ : Type) [Foreign σ] [Calls σ] (par : bald_par.Par) (records : Nat) (sections : Slice InputSectionId) (kept : alloc.vec.Vec Keys) :
    Result (core.result.Result bald_layout_script_types.EhFrames anyhow.Error) :=
  if 65536 ≤ records then bald_eh_frame.bald_eh_frame_collect.parallel.collect_parallel (σ := σ) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash par sections kept.deref
  else bald_eh_frame.bald_eh_frame_collect.collect_serial (σ := σ) CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash sections kept

/-- **`collect_with_policy` gives the collector what it parsed of each `.eh_frame` input section**, in the order of
the link, and leaves the records alone. -/
theorem collected (linked : Linked σ) (nothing : bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := σ) = ok ⟨false,false,false,false,false⟩)
    (par : bald_par.Par) (d : bald_args_diagnostics.Diagnostics) (files : Slice bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution)
    (placements : Slice (Slice bald_layout_placement.Placement)) (p : bald_eh_frame.bald_eh_frame_policy.Policy) {sections : alloc.vec.Vec InputSectionId}
    (inputs : input_sections (σ := σ) par placements = ok sections) (there : ∀ s ∈ sections.val, There (σ := σ) files s) {xs : List (Parsed σ)}
    (parsed : List.Forall₂ (fun s x => parse_input (σ := σ) (p.header && !p.lld) d files resolution placements s p = ok (.Ok x) ∧ Plain x) sections.val xs)
    {header last : Option bald_eh_frame_policy.HeaderPlanBuilder}
    (begins : core.bool.Bool.then (P.Insts.CoreOpsFunctionFnOnceTupleBox (σ := σ) bald_eh_frame_policy.HeaderPlanBuilder.Insts.CoreDefaultDefault) (p.header && !p.lld)
      (Box.Insts.CoreDefaultDefault.default bald_eh_frame_policy.HeaderPlanBuilder.Insts.CoreDefaultDefault) = ok header)
    (joins : Joins header xs last) (few : (xs.map (·.1.val.length)).sum < 2^32) (kept : alloc.vec.Vec Keys) (same : kept.val = xs.map keys)
    {eh : bald_layout_script_types.EhFrames}
    (made : collector σ par (xs.map (·.1.val.length)).sum sections.deref kept = ok (.Ok eh)) :
    ∃ eh', collect_with_policy (σ := σ) par d files resolution placements p = ok (.Ok eh') ∧ eh'.frags = eh.frags ∧ Sized (σ := σ) files sections.val eh.size eh'.size ∧
      (eh'.table ≠ .Omit → eh'.fde_count = eh.fde_count) := by
  have here : sections.deref.val = sections.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨rs,runs,are⟩ := ParLaws.each_ok
    ((collect_with_policy.closure.Insts.CoreOpsFunctionFnTupleShared5InputSectionIdResultTupleVecRecVecCieKeyFoundOptionBoxTrackerError (σ := σ)).call
      (p.header && !p.lld,d,files,resolution,placements,p)) (fun s r => ∃ x, r = .Ok x ∧ parse_input (σ := σ) (p.header && !p.lld) d files resolution placements s p = ok (.Ok x))
    sections.deref.val fun s m => by
      rw [here] at m
      obtain ⟨i,h,rfl⟩ := List.getElem_of_mem m
      obtain ⟨run,_⟩ := (List.forall₂_iff_get.mp parsed).2 i h (by rw [← parsed.length_eq]; exact h)
      exact ⟨_,run,_,rfl,run⟩
  have results : rs = xs.map .Ok := by
    have len := are.length_eq
    refine List.ext_getElem (by rw [← len,here,List.length_map,parsed.length_eq]) fun i h1 h2 => ?_
    obtain ⟨x,is,run⟩ := (List.forall₂_iff_get.mp are).2 i (by omega) h1
    obtain ⟨run',_⟩ := (List.forall₂_iff_get.mp parsed).2 i (by rw [← here]; omega) (by simpa using h2)
    simp only [List.get_eq_getElem,here] at is run run'
    rw [run] at run'
    simp only [ok.injEq,core.result.Result.Ok.injEq] at run'
    rw [is,List.getElem_map,run']
  obtain ⟨all,collects,vals⟩ := ParLaws.collect_ok (ParLaws.gives_map
    (collect_with_policy.closure.Insts.CoreOpsFunctionFnTupleShared5InputSectionIdResultTupleVecRecVecCieKeyFoundOptionBoxTrackerError (σ := σ))
    (p.header && !p.lld,d,files,resolution,placements,p) (ParLaws.gives_iter par sections.deref) runs) (by rw [← are.length_eq]; exact sections.deref.property)
  obtain ⟨g,gathers,k,n,l,x,y,z⟩ := gathering (σ := σ) xs sections.val sections.deref 0 all header last ⟨false,false,false,false,false⟩ (.new _) 0#usize
    (.with_capacity Keys all.len) (by simp [here]) (by rw [vals,results]) parsed.length_eq (fun x m => by
      obtain ⟨i,h,rfl⟩ := List.getElem_of_mem m
      exact ((List.forall₂_iff_get.mp parsed).2 i (by rw [parsed.length_eq]; exact h) h).2) joins (by simp; scalar_tac) (by
        have := sections.property; rw [parsed.length_eq] at this; simpa [alloc.vec.Vec.with_capacity] using this) (by
        have := sections.property; rw [parsed.length_eq] at this; simpa using this)
  have is : g.kept = kept := by
    have : g.kept.val = kept.val := by rw [k,same]; simp [alloc.vec.Vec.with_capacity]
    exact alloc.vec.Vec.ext _ _ this
  have records : g.records.val = (xs.map (·.1.val.length)).sum := by rw [n]; simp
  obtain ⟨up,production,choice⟩ := workers g.records
  rw [records] at choice
  obtain ⟨eh',describes,a,b,c⟩ := described linked par d files sections.deref (by rw [here]; exact there) p g.input x g.header eh
  refine ⟨{eh' with unsorted := g.unsorted},?_,a,here ▸ b,c⟩
  have track : (if p.header = true then ok (decide ¬p.lld = true) else ok false) = ok (p.header && !p.lld) := by
    cases p.header <;> cases p.lld <;> rfl
  have gather_ : gather (σ := σ) sections.deref all (p.header && !p.lld) = ok (.Ok g) := by
    have zipped : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter InputSectionId)
        (core.iter.traits.collect.IntoIteratorVec (core.result.Result (Parsed σ) anyhow.Error)) ⟨sections.deref,0⟩ all = ok ⟨⟨sections.deref,0⟩,all⟩ := by
      simp only [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,alloc.vec.IntoIteratorVec.into_iter]
      exact bind_ok _ _
    unfold gather
    simp only [begins,nothing,bind_ok,core.slice.Slice.iter,zipped]
    exact gathers
  have slice : sections.slice = sections.deref := by
    cases sections; simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]
  obtain ⟨tidy,empty⟩ : ∃ b, g.unsorted.is_empty = ok b := ⟨_,rfl⟩
  unfold collect_with_policy
  simp only [inputs,bind_ok,track,bald_par.Par.iter,rayon.iter.IntoParallelRefIterator.Blanket,SharedDataVec.Insts.RayonIterIntoParallelIteratorIterSharedDataT,
    rayon.iter.ParallelIterator.map.default,slice,collects,gather_,core.result.Result.Insts.CoreOpsTry.branch,production,choice,is]
  have hidden := linked.hidden d files g.unsorted.deref fun s h => there s ((z s (by simpa [alloc.vec.Vec.deref] using h)).resolve_left (by simp))
  unfold collector at made
  split at made <;> rename_i many <;> simp [many,made,describes,uncurry,empty,hidden]

#print axioms gathering
#print axioms inputs
#print axioms collected
#print axioms described
end FrameOutput
