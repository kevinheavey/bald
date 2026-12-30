import PreparedFile
import RecordGroups

/-! What section GC knows about all files, from the shipped driver: `precompute` makes the tables of every file in parallel, and `assemble` puts them together in
the order of the files. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_pre bald_par
open bald_input_storage (par_collect_ok unwrap_results)
open bald_input_types (InputSectionId ObjectFile)
open core.iter.traits.iterator
open ScanFrames (split)
open PartialLoop (Gives pushed)
open ParLaws
namespace AssembledTables
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys →
    ys.length = xs.length ∧ ∀ (i : Nat) (x : α) (y : β), xs[i]? = some x → ys[i]? = some y → f x = ok y
  | [], ys, run => by
    obtain rfl : [] = ys := by simpa [each] using run
    simp
  | x :: xs, ys, run => by
    unfold each at run
    obtain ⟨y,one,run⟩ := split run
    obtain ⟨zs,more,run⟩ := split run
    obtain rfl : y :: zs = ys := by simpa using run
    obtain ⟨len,at_⟩ := each_at more
    refine ⟨by simp [len],fun i a b ha hb => ?_⟩
    cases i with
    | zero => cases ha; cases hb; exact one
    | succ i => exact at_ i a b (by simpa using ha) (by simpa using hb)

private theorem each_same {α : Type} {f : α → Result α} (same : ∀ x y, f x = ok y → y = x) {xs ys : List α} (run : each f xs = ok ys) : ys = xs := by
  obtain ⟨len,at_⟩ := each_at run
  refine List.ext_getElem len fun i h h' => ?_
  exact same _ _ (at_ i _ _ (List.getElem?_eq_getElem h') (List.getElem?_eq_getElem h))

/-! ### Collecting results -/

/-- The serial loops of `unwrap_results`. -/
private theorem walked {T : Type} {body : alloc.vec.into_iter.IntoIter (core.result.Result T anyhow.Error) × alloc.vec.Vec T → Result (ControlFlow _ (core.result.Result (alloc.vec.Vec T) anyhow.Error))}
    (is : ∀ it out, body (it,out) = (do
      let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next it
      match o with
      | none => ok (.done (.Ok out))
      | some r =>
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let out1 ← alloc.vec.Vec.push out val
          ok (.cont (iter1, out1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec T) (core.convert.FromSame anyhow.Error) residual
          ok (.done r1)))
    {tmp : alloc.vec.Vec (core.result.Result T anyhow.Error)} {start out : alloc.vec.Vec T} (empty : start.val = [])
    (run : loop body (tmp,start) = ok (.Ok out)) : tmp.val = out.val.map .Ok := by
  refine PartialLoop.returns (inv := fun x => tmp.val = x.2.val.map .Ok ++ x.1.val)
    (post := fun r => ∀ o, r = .Ok o → tmp.val = o.val.map .Ok) ?_ (by simp [empty]) run _ rfl
  rintro ⟨it,out⟩ r here one
  rw [is] at one
  obtain ⟨⟨x,it'⟩,step,one⟩ := split one
  unfold alloc.vec.into_iter.IteratorIntoIter.next at step
  split at step
  · rename_i stop
    cases ok_injective step
    cases ok_injective one
    rintro _ ⟨rfl⟩
    simpa [stop] using here
  · rename_i hd tl more
    cases ok_injective step
    cases hd with
    | Ok y =>
      obtain ⟨cf,go,one⟩ := split one
      cases ok_injective go
      obtain ⟨out1,push,one⟩ := split one
      cases ok_injective one
      dsimp only at here ⊢
      refine here.trans ?_
      rw [pushed _ push,alloc.vec.Vec.from_val,List.map_append,List.append_assoc]
      exact congrArg _ more
    | Err e =>
      obtain ⟨cf,go,one⟩ := split one
      cases ok_injective go
      obtain ⟨r1,back,one⟩ := split one
      cases ok_injective one
      have : r1 = .Err e := by simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] using back.symm
      rw [this]; rintro _ ⟨⟩

set_option hygiene false in
local macro "in_turn" : tactic => `(tactic| (
  rw [ite_eq_left rfl] at run
  obtain ⟨iter,same,run⟩ := split run
  cases ok_injective same
  exact walked (fun _ _ => rfl) rfl run))
set_option hygiene false in
local macro "at_once" : tactic => `(tactic| (
  obtain ⟨m,into,run⟩ := split run
  obtain ⟨m',same,run⟩ := split run
  cases ok_injective same
  obtain ⟨v,ran,run⟩ := split run
  cases ok_injective run
  exact parallel into ran))

private theorem unwrapped {T : Type} {par : Par} {tmp : alloc.vec.Vec (core.result.Result T anyhow.Error)} {failed : Bool} {out : alloc.vec.Vec T}
    (run : unwrap_results par tmp failed = ok (.Ok out)) : tmp.val = out.val.map .Ok := by
  have parallel {m v} (into : Par.into_iter (alloc.vec.Vec.Insts.RayonIterIntoParallelIteratorIntoIterT (core.result.Result T anyhow.Error)) par tmp = ok m)
      (ran : rayon.iter.ParallelIterator.collect.default (rayon.iter.map.Map.Insts.RayonIterParallelIterator (rayon.vec.IntoIter.Insts.RayonIterParallelIterator _)
        (unwrap_results.closure.Insts.CoreOpsFunctionFnTupleResultTErrorT T)) (alloc.vec.Vec.Insts.RayonIterFromParallelIterator T) ⟨m,()⟩ = ok v) :
      tmp.val = v.val.map .Ok := by
    cases ok_injective into
    obtain ⟨len,at_⟩ := each_at (collect_map (gives_vec par tmp) _ _ ran)
    refine List.ext_getElem (by simp [len]) fun i h h' => ?_
    have := at_ i _ _ (List.getElem?_eq_getElem h) (List.getElem?_eq_getElem (by simpa using h'))
    rw [List.getElem_map]
    revert this
    cases tmp.val[i] with
    | Ok y => intro this; exact congrArg _ (ok_injective this)
    | Err e =>
      intro this
      exact absurd this (by simp [unwrap_results.closure.Insts.CoreOpsFunctionFnTupleResultTErrorT,unwrap_results.closure.Insts.CoreOpsFunctionFnTupleResultTErrorT.call,
        core.result.Result.unwrap_or_else,unwrap_results.closure.closure.Insts.CoreOpsFunctionFnOnceTupleErrorT,unwrap_results.closure.closure.Insts.CoreOpsFunctionFnOnceTupleErrorT.call_once])
  unfold unwrap_results at run
  obtain ⟨b,_,run⟩ := split run
  cases b
  · obtain ⟨_,_,run⟩ := split run
    obtain ⟨_,_,run⟩ := split run
    split at run
    · obtain ⟨_,_,run⟩ := split run
      obtain ⟨_,_,run⟩ := split run
      split at run
      · obtain ⟨ii,same,run⟩ := split run
        cases ok_injective same
        exact PreparedFile.collected run
      · cases failed
        · at_once
        · in_turn
    · cases failed
      · at_once
      · in_turn
  · cases failed
    · at_once
    · in_turn

/-- If `par_collect_ok` returns no error, it has all results of the iterator, in order. -/
theorem collected {T I : Type} {inst : rayon.iter.IndexedParallelIterator I (core.result.Result T anyhow.Error)} {par : Par} {i : I} {out : alloc.vec.Vec T}
    (run : par_collect_ok inst par i = ok (.Ok out)) : ∃ r, inst.ParallelIteratorInst.drive i = ok r ∧ r.all = out.val.map .Ok := by
  unfold par_collect_ok at run
  obtain ⟨flag,_,run⟩ := split run
  obtain ⟨m,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨tmp,ran,run⟩ := split run
  obtain ⟨failed,_,run⟩ := split run
  have all := unwrapped run
  obtain ⟨r,drive,made⟩ := split ran
  obtain ⟨r',drive',calls⟩ := driven_map _ _ drive
  refine ⟨r',drive',?_⟩
  have := each_same (fun x y h => ?_) calls
  · rw [← this,← all]; exact (vec_val made).symm
  · change par_collect_ok.closure.Insts.CoreOpsFunctionFnTupleResultTErrorResultTError.call inst _ x = _ at h
    unfold par_collect_ok.closure.Insts.CoreOpsFunctionFnTupleResultTErrorResultTError.call at h
    obtain ⟨b,_,h⟩ := split h
    split at h
    · obtain ⟨_,_,h⟩ := split h; exact (ok_injective h).symm
    · exact (ok_injective h).symm

private theorem driven_par {Self Item F R : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (h : ParLaws.Gives inst i xs)
    (fn : Nested F Item R) (f : F) {r : Items R} (ran : (rayon.iter.map.Map.Insts.RayonIterParallelIterator inst fn).drive ⟨i,f⟩ = ok r) :
    List.Forall₂ (fun x y => ∃ par, fn.fn.call f (par,x) = ok y) xs r.all := by
  obtain ⟨r0,drive,rfl⟩ := h
  simp only [rayon.iter.map.Map.Insts.RayonIterParallelIterator,drive,bind_ok,Items.mapRuns,Maps.run] at ran
  obtain ⟨r',one,ran⟩ := split ran
  cases ok_injective ran
  exact (mapRuns_at_calls _ _ _ one).imp fun _ _ ⟨_,call⟩ => ⟨_,call⟩

/-! ### Every file -/

private theorem run_on {I T : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) : ∀ {v w : alloc.vec.Vec T},
    loop (alloc.vec.Vec.extendStep it) (v,i) = ok w → w.val = v.val ++ xs := by
  induction h with
  | nil stop =>
    intro v w run
    rw [LoopRounds.last (y := v) (by simp [alloc.vec.Vec.extendStep,stop])] at run
    simp [← ok_injective run]
  | @cons s t x xs step _ ih =>
    intro v w run
    cases push : alloc.vec.Vec.push v x using Result.cases with
    | ret u =>
      rw [LoopRounds.more (y := (u,t)) (by simp [alloc.vec.Vec.extendStep,step,push])] at run
      rw [ih run,pushed _ push]; simp
    | vis e k => rw [loop.eq_def] at run; simp [alloc.vec.Vec.extendStep,step,push] at run
    | div => rw [loop.eq_def] at run; simp [alloc.vec.Vec.extendStep,step,push] at run

/-- `extend` with what a closure makes of a slice. -/
private theorem grown {T F U : Type} {fn : core.ops.function.FnMut F T U} {f : F} (g : T → U) {s : Slice T} (call : ∀ x, fn.call_mut f x = ok (g x,f))
    {v w : alloc.vec.Vec U} (run : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIterator.Blanket (IteratorMap (IteratorSliceIter T) fn)) v ⟨⟨s,0⟩,f⟩ = ok w) :
    w.val = v.val ++ s.val.map g := by
  obtain ⟨i,same,run⟩ := split run
  cases ok_injective same
  exact run_on ((Iterator.Yields.ofSlice s 0).map fn f g fun x _ => call x) run

/-- The number of a file, as Bald has it. -/
def file (i : Nat) : bald_input_types.FileId := (⟨BitVec.ofNat 32 i⟩ : Std.U32)

private theorem file_of {i : Std.Usize} (few : i.val < 2^32) : bald_input_types.FileId.from_usize_unchecked i = ok (file i.val) := by
  have same : (UScalar.cast .U32 i : Std.U32) = file i.val := by
    refine UScalar.eq_of_val_eq ?_
    rw [UScalar.cast_val_eq]
    rfl
  have low : i.val ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val := by
    have : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32-1 := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (show 32 ≤ UScalarTy.numBits .Usize by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega)))
    omega
  have low' : i.val ≤ U32.rMax := by rw [show U32.rMax = 2^32-1 from rfl]; omega
  unfold bald_input_types.FileId.from_usize_unchecked
  simp [lift,same,massert,UScalar.le_equiv,low,low']

private theorem file_val {i : Nat} (few : i < 2^32) : (file i : Std.U32).val = i := Nat.mod_eq_of_lt few

private theorem looped {iter : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter FilePre)} {fs : List FilePre} (fs_ : iter.iter.val = fs) (few : iter.count.val + fs.length < 2^32)
    {a b c d e f g} {out} (run : assemble_loop iter a b c d e f g = ok out) :
    out.1.val = a.val ++ fs.map (·.edges) ∧ out.2.1.val = b.val ++ fs.map (·.referenced) ∧ out.2.2.1.val = c.val ++ fs.map (·.rank) ∧
      out.2.2.2.1.val = d.val ++ fs.map (·.fdes) ∧
      out.2.2.2.2.1.val = e.val ++ (fs.zipIdx iter.count.val).flatMap (fun (x,i) => x.pinned.val.map (⟨file i,·⟩)) ∧
      out.2.2.2.2.2.1.val = f.val ++ (fs.zipIdx iter.count.val).flatMap (fun (x,i) => x.personalities.val.map (file i,·)) ∧
      out.2.2.2.2.2.2.val = g.val ++ fs.map (·.collectable) := by
  unfold assemble_loop at run
  induction fs generalizing iter a b c d e f g with
  | nil =>
    rw [LoopRounds.last (y := (a,b,c,d,e,f,g)) (by
      simp only [assemble_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,alloc.vec.into_iter.IteratorIntoIter.next]
      split <;> simp_all)] at run
    simp [← ok_injective run]
  | cons x fs ih =>
    rw [loop.eq_def] at run
    obtain ⟨r,one,run⟩ := split run
    change assemble_loop.body iter a b c d e f g = _ at one
    unfold assemble_loop.body at one
    obtain ⟨⟨o,iter1⟩,step,one⟩ := split one
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at step
    obtain ⟨⟨o',rest⟩,taken,step⟩ := split step
    have taken_ : o' = some x ∧ rest.val = fs := by
      change alloc.vec.into_iter.IteratorIntoIter.next iter.iter = _ at taken
      unfold alloc.vec.into_iter.IteratorIntoIter.next at taken
      split at taken
      · rename_i stop; rw [fs_] at stop; cases stop
      · rename_i hd tl more
        rw [fs_] at more
        cases more
        cases ok_injective taken
        exact ⟨rfl,by simp⟩
    obtain ⟨rfl,rest_⟩ := taken_
    obtain ⟨n,up,step⟩ := split step
    cases ok_injective step
    simp only [List.length_cons] at few
    have n_ : n.val = iter.count.val + 1 := WriterTables.next_up (by scalar_tac) (by first | exact .inl up | exact .inr (ok_injective up))
    obtain ⟨a1,p1,one⟩ := split one
    obtain ⟨b1,p2,one⟩ := split one
    obtain ⟨c1,p3,one⟩ := split one
    obtain ⟨d1,p4,one⟩ := split one
    obtain ⟨_,same,one⟩ := split one
    cases ok_injective same
    obtain ⟨_,same,one⟩ := split one
    cases ok_injective same
    obtain ⟨e1,p5,one⟩ := split one
    obtain ⟨_,same,one⟩ := split one
    cases ok_injective same
    obtain ⟨_,same,one⟩ := split one
    cases ok_injective same
    obtain ⟨f1,p6,one⟩ := split one
    obtain ⟨g1,p7,one⟩ := split one
    cases ok_injective one
    have here : iter.count.val < 2^32 := by omega
    have p5 := grown (fun s => (⟨file iter.count.val,s⟩ : InputSectionId)) (fun s => by
      simp [assemble.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U32InputSectionId,assemble.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U32InputSectionId.call_mut,
        file_of here,bald_input_types.SectionId.from_u32,InputSectionId.new]) p5
    have p6 := grown (fun s => ((file iter.count.val,s) : bald_input_types.FileId × bald_input_types.SymbolId)) (fun s => by
      simp [assemble.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2U32PairFileIdSymbolId,assemble.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2U32PairFileIdSymbolId.call_mut,
        file_of here,bald_input_types.SymbolId.from_u32]) p6
    have := ih (iter := ⟨rest,n⟩) rest_ (by dsimp only; omega) run
    dsimp only at this
    rw [pushed _ p1,pushed _ p2,pushed _ p3,pushed _ p4,p5,p6,pushed _ p7,n_] at this
    simpa [List.zipIdx_cons] using this

private abbrev all (T : Type) := IteratorFlatten (IteratorVecIntoIter (alloc.vec.Vec T)) (core.iter.traits.collect.IntoIteratorVec T) (IteratorVecIntoIter T)

private theorem stepped {T : Type} {s : core.iter.adapters.flatten.Flatten (alloc.vec.into_iter.IntoIter (alloc.vec.Vec T)) (alloc.vec.Vec T) T (alloc.vec.into_iter.IntoIter T)} {r}
    (h : core.iter.adapters.flatten.FlatMap.next (IteratorVecIntoIter (alloc.vec.Vec T)) (core.iter.traits.collect.IntoIteratorVec T)
      (core.iter.adapters.flatten.Flatten.identity (alloc.vec.Vec T)) ⟨s.outer,(),s.inner⟩ = r) :
    (all T).next s = (do let p ← r; ok (p.1,⟨p.2.outer,p.2.inner⟩)) := by
  subst h; rfl

private theorem flattened {T : Type} (v : alloc.vec.Vec (alloc.vec.Vec T)) : (all T).Yields ⟨some v,none⟩ (v.val.map (·.val)).flatten := by
  have inner (o : Option (alloc.vec.into_iter.IntoIter (alloc.vec.Vec T))) (rest : List T) (after : (all T).Yields ⟨o,none⟩ rest)
      {w : alloc.vec.into_iter.IntoIter T} {xs : List T} (h : (IteratorVecIntoIter T).Yields w xs) : (all T).Yields ⟨o,some w⟩ (xs ++ rest) := by
    induction h with
    | nil stop =>
      exact after.same ((stepped (core.iter.adapters.flatten.FlatMap.skipEmpty _ _ _ _ _ _ _ stop)).trans (stepped rfl).symm)
    | cons step _ ih =>
      exact .cons ((stepped (core.iter.adapters.flatten.FlatMap.yieldItem _ _ _ _ _ _ _ _ step)).trans (bind_tc_ok _ _)) ih
  have outer := Iterator.Yields.ofVec v
  generalize v.val = vs at outer
  induction outer with
  | nil stop => exact .nil (t := ⟨none,none⟩) ((stepped (core.iter.adapters.flatten.FlatMap.finish _ _ _ _ _ _ stop)).trans (bind_tc_ok _ _))
  | @cons s t x xs step _ ih =>
    exact (inner _ _ ih (.ofVec x)).same ((stepped (core.iter.adapters.flatten.FlatMap.mapNext _ _ _ _ _ _ _ x x x step rfl rfl)).trans (stepped rfl).symm)

private theorem listed {I T : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) {v : alloc.vec.Vec T}
    (run : Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec T) i = ok v) : v.val = xs := by
  simp only [Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at run
  rw [h.contents] at run
  simp only [bind_ok,List.reverse_nil,List.nil_append] at run
  split at run
  · rw [← ok_injective run]; simp
  · simp at run

private theorem fits {n : Std.Usize} {u : Unit} (run : validate_fde_capacity n = ok (.Ok u)) : n.val < 2^32 := by
  by_contra big
  have : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Err ()) := by
    simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar]
    simp; scalar_tac
  unfold validate_fde_capacity at run
  rw [this] at run
  obtain ⟨_,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨_,failed,run⟩ := split run
  obtain ⟨_,made,failed⟩ := split failed
  cases ok_injective failed
  obtain ⟨_,same,run⟩ := split run
  cases ok_injective same
  exact absurd run (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])

private theorem fresh {T : Type} : (alloc.vec.Vec.new T).val = [] := by simp

/-- **`assemble` puts the tables of the files together in their order.** Its groups have all unwind records of each file. -/
theorem together {par : Par} {files : Slice ObjectFile} {fs : alloc.vec.Vec FilePre} {pre : GcPre} (few : fs.val.length < 2^32)
    (run : assemble par files fs = ok (.Ok pre)) :
    pre.per_file.val = fs.val.map (·.edges) ∧ pre.referenced.val = fs.val.map (·.referenced) ∧ pre.rank.val = fs.val.map (·.rank) ∧
      pre.fdes.val = fs.val.map (·.fdes) ∧ pre.collectable.val = fs.val.map (·.collectable) ∧
      pre.pinned.val = fs.val.zipIdx.flatMap (fun (f,i) => f.pinned.val.map (⟨file i,·⟩)) ∧
      ∃ groups : List (alloc.vec.Vec FdeGroup), pre.fde_groups.val = (groups.map (·.val)).flatten ∧ groups.length = fs.val.length ∧
        ∀ (i : Nat) f g, fs.val[i]? = some f → groups[i]? = some g → f.fdes.val.length < 2^32 ∧ record_groups (file i) f.fdes = ok g := by
  unfold assemble at run
  obtain ⟨i5,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨e,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨m,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨r,results,run⟩ := split run
  obtain ⟨cf,go,run⟩ := split run
  cases r with
  | Err e =>
    cases ok_injective go
    exact absurd run (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  | Ok gs =>
  cases ok_injective go
  obtain ⟨rs,drive,all⟩ := collected results
  obtain ⟨rs',drive',calls⟩ := driven_map _ _ drive
  obtain ⟨ys,numbered_,items,places⟩ := numbered_ok fs.val 0 (by have := fs.property; omega)
  have ys_ := driven (gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT _) (gives_iter par fs.slice) numbered_) drive'
  rw [ys_,all] at calls
  obtain ⟨count,call⟩ := each_at calls
  obtain ⟨_,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨_,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨v5,flat,run⟩ := split run
  obtain ⟨_,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨_,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨⟨v6,v7,v8,v9,v10,v11,v12⟩,looped_,run⟩ := split run
  cases ok_injective run
  obtain ⟨one,two,three,four,five,-,six⟩ := looped rfl (by simpa using few) looped_
  simp only [alloc.vec.Vec.with_capacity,fresh,List.nil_append] at one two three four five six
  refine ⟨one,two,three,four,six,five,gs.val,listed (flattened gs) flat,?_,fun i f g hf hg => ?_⟩
  · have := congrArg List.length items
    simp at this count
    omega
  have number := congrArg (·[i]?) places
  have item := congrArg (·[i]?) items
  obtain ⟨low,-⟩ := List.getElem?_eq_some_iff.mp hf
  have count' : ys.length = fs.val.length := by rw [← items]; simp
  have at_ : ys[i]? = some ys[i] := List.getElem?_eq_getElem (by omega)
  simp only [List.getElem?_map,at_,Option.map_some,hf,Option.some.injEq] at item number
  rw [List.getElem?_range' (by omega)] at number
  have number : ys[i].1.val = i := by simpa using number
  have ran := call i _ _ at_ (by rw [List.getElem?_map,hg]; rfl)
  change assemble.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared2FilePreResultVecFdeGroupError.call files ys[i] = _ at ran
  rw [show ys[i] = (ys[i].1,f) from Prod.ext rfl item] at ran
  unfold assemble.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared2FilePreResultVecFdeGroupError.call at ran
  dsimp only at ran
  obtain ⟨r,fit,ran⟩ := split ran
  obtain ⟨r1,same,ran⟩ := split ran
  cases ok_injective same
  obtain ⟨cf,go,ran⟩ := split ran
  cases r with
  | Err e =>
    cases ok_injective go
    exact absurd ran (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  | Ok u =>
  cases ok_injective go
  obtain ⟨n,named,ran⟩ := split ran
  obtain ⟨v,cut_,ran⟩ := split ran
  cases ok_injective ran
  rw [file_of (by omega),number] at named
  cases ok_injective named
  exact ⟨fits fit,cut_⟩

private theorem chosen {α β γ : Type} {R : α → β → Prop} {P : α → β → γ → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    (∀ x ∈ xs, ∀ y, R x y → ∃ z, P x y z) → ∃ zs : List γ, zs.length = xs.length ∧
      ∀ (i : Nat) x y z, xs[i]? = some x → ys[i]? = some y → zs[i]? = some z → P x y z
  | _, _, .nil, _ => ⟨[],rfl,by simp⟩
  | x :: xs, y :: ys, .cons one more, h => by
    obtain ⟨z,first⟩ := h x (by simp) y one
    obtain ⟨zs,len,rest⟩ := chosen more fun x mem => h x (List.mem_cons_of_mem _ mem)
    refine ⟨z :: zs,by simp [len],fun i a b c ha hb hc => ?_⟩
    cases i with
    | zero => cases ha; cases hb; cases hc; exact first
    | succ i => exact rest i a b c (by simpa using ha) (by simpa using hb) (by simpa using hc)

private theorem by_part {α β γ : Type} (a : α → γ) (h : γ → Nat → List β) (xs : List α) :
    xs.zipIdx.flatMap (fun (x,i) => h (a x) i) = (xs.map a).zipIdx.flatMap (fun (v,i) => h v i) := by
  rw [List.zipIdx_map,List.flatMap_map]
  rfl

/-- What section GC knows about one file, if `w` is what the scan of it left. -/
structure Known (pre : GcPre) (i : Nat) (obj : ObjectFile) (w : Writers) (words : Slice Std.U64) (records : Slice Std.U32) : Prop where
  edges : ∃ g, pre.per_file.val[i]? = some g ∧ PreparedScan.Made obj w g
  referenced : pre.referenced.val[i]? = some words ∧ words = w.referenced.words
  rank : ∃ rank, pre.rank.val[i]? = some rank ∧ DenseRank.Ranked words.val rank.val
  /-- Each symbol of the file has a bit. -/
  room : obj.symbols.val.length ≤ 64 * words.val.length
  fdes : pre.fdes.val[i]? = some records ∧ records.val = w.fdes.val
  few : records.val.length < 2^32
  collectable : ∃ col, pre.collectable.val[i]? = some col ∧ group_companions obj w.collectable.words = ok col

/-- What section GC knows of all files after one scan of each. `ws` are the results of the scans. -/
def Kept (pre : GcPre) (files : List ObjectFile) : Prop :=
  ∃ ws : List Writers, ws.length = files.length ∧
    (∀ (i : Nat) obj w, files[i]? = some obj → ws[i]? = some w → ∃ words records, Known pre i obj w words records) ∧
    pre.pinned.val = ws.zipIdx.flatMap (fun (w,i) => w.pinned.val.map (⟨file i,·⟩)) ∧
    ∃ groups : List (alloc.vec.Vec FdeGroup), pre.fde_groups.val = (groups.map (·.val)).flatten ∧ groups.length = files.length ∧
      ∀ (i : Nat) records g, pre.fdes.val[i]? = some records → groups[i]? = some g → record_groups (file i) records = ok g

/-- `f` is what `file_pre` makes of a file, with any number of threads. -/
def Scan (storage : bald_input_storage.LinkStorage (σ := σ)) (cache : bald_input_cache_state.CacheRecorder) (obj : ObjectFile) (f : FilePre) : Prop :=
  ∃ par, file_pre par storage cache obj = ok (.Ok f)

/-- What the proof of a scan needs of a file. The cache has nothing about it. -/
structure Fine (cache : bald_input_cache_state.CacheRecorder) (obj : ObjectFile) : Prop where
  cold : PreparedFile.Uncached cache obj
  sound : ScanRows.Sound obj
  under : ∀ si : Std.Usize, si.val < obj.sections.val.length → ScanSection.Under (σ := σ) obj si

theorem from_scans {par : Par} {storage : bald_input_storage.LinkStorage (σ := σ)} {cache : bald_input_cache_state.CacheRecorder} {files : Slice ObjectFile} {fs : alloc.vec.Vec FilePre}
    {pre : GcPre} (few : files.val.length < 2^32) (fine : ∀ obj ∈ files.val, Fine cache obj) (calls : List.Forall₂ (Scan storage cache) files.val fs.val)
    (run : assemble par files fs = ok (.Ok pre)) : Kept pre files.val := by
  have count : files.val.length = fs.val.length := calls.length_eq
  obtain ⟨ws,len,scans⟩ := chosen (P := fun obj f w => PreparedFile.Prepared obj f w) calls fun obj mem f ⟨par,ran⟩ =>
    PreparedFile.file_made (fine obj mem).cold (fine obj mem).sound (fine obj mem).under ran
  obtain ⟨one,two,three,four,five,six,groups,seven,total,cuts⟩ := together (by omega) run
  have file_ {i : Nat} (low : i < files.val.length) : ∃ f, fs.val[i]? = some f := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  refine ⟨ws,len,fun i obj w ho hw => ?_,?_,groups,seven,by omega,fun i records g hr hg => ?_⟩
  · obtain ⟨f,hf⟩ := file_ (List.getElem?_eq_some_iff.mp ho).choose
    have p := scans i obj f w ho hf hw
    obtain ⟨g,hg⟩ : ∃ g, groups[i]? = some g := ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp hf).choose; omega)⟩
    refine ⟨f.referenced,f.fdes,⟨f.edges,?_,p.made⟩,⟨?_,p.referenced⟩,⟨f.rank,?_,p.ranked⟩,p.room,⟨?_,p.fdes⟩,(cuts i f g hf hg).1,⟨f.collectable,?_,p.companions⟩⟩
    · rw [one,List.getElem?_map,hf]; rfl
    · rw [two,List.getElem?_map,hf]; rfl
    · rw [three,List.getElem?_map,hf]; rfl
    · rw [four,List.getElem?_map,hf]; rfl
    · rw [five,List.getElem?_map,hf]; rfl
  · let row (v : List Std.U32) (i : Nat) : List InputSectionId := v.map (⟨file i,·⟩)
    refine six.trans ((by_part (fun f : FilePre => f.pinned.val) row fs.val).trans (Eq.trans ?_ (by_part (fun w : Writers => w.pinned.val) row ws).symm))
    congr 2
    refine List.ext_getElem (by simp; omega) fun i h h' => ?_
    simp only [List.length_map] at h h'
    simp only [List.getElem_map]
    exact (scans i _ _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem h) (List.getElem?_eq_getElem h')).pinned
  · rw [four,List.getElem?_map] at hr
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp hr
    exact (cuts i f g hf hg).2

/-- What `par_collect_ok` returns for one scan of each file. -/
theorem all_scanned {par : Par} {storage : bald_input_storage.LinkStorage (σ := σ)} {cache : bald_input_cache_state.CacheRecorder} {files : Slice ObjectFile} {F : Type}
    {fn : core.ops.function.Fn F (Par × ObjectFile) (core.result.Result FilePre anyhow.Error)} {f : F} {fs : alloc.vec.Vec FilePre}
    (calls_ : ∀ p o, fn.call f (p,o) = file_pre p storage cache o)
    (results : par_collect_ok (rayon.iter.map.Map.Insts.RayonIterIndexedParallelIterator (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT ObjectFile)
      (ParIteratorExt.map_par.closure.Insts.CoreOpsFunctionFnTupleClause0_Clause0_ItemR (rayon.slice.Iter ObjectFile) fn)) par ⟨⟨par,files⟩,f⟩ = ok (.Ok fs)) :
    List.Forall₂ (Scan storage cache) files.val fs.val := by
  obtain ⟨rs,drive,all⟩ := collected results
  have calls := driven_par (gives_iter par files) _ _ drive
  rw [all,List.forall₂_map_right_iff] at calls
  exact calls.imp fun _ _ ⟨p,h⟩ => ⟨p,(calls_ _ _).symm.trans h⟩

/-- **`precompute` scans each file once and keeps what it finds in the order of the files.** -/
theorem precomputed {par : Par} {storage : bald_input_storage.LinkStorage (σ := σ)} {cache : bald_input_cache_state.CacheRecorder} {files : Slice ObjectFile} {pre : GcPre}
    (few : files.val.length < 2^32) (fine : ∀ obj ∈ files.val, Fine cache obj) (run : precompute par storage cache files = ok (.Ok pre)) : Kept pre files.val := by
  unfold precompute at run
  obtain ⟨_,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨_,same,run⟩ := split run
  cases ok_injective same
  obtain ⟨r,results,run⟩ := split run
  obtain ⟨cf,go,run⟩ := split run
  cases r with
  | Err e =>
    cases ok_injective go
    exact absurd run (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  | Ok fs =>
  cases ok_injective go
  exact from_scans few fine (all_scanned (fun _ _ => rfl) results) run

#print axioms precomputed
end AssembledTables
