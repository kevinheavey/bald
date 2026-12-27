import CollectedUses

/-! Normal collection for a two-file job with a mask and no linker script. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose bald_undefined_collect
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Foreign FnMut implementation for Option::is_some on the discarded masks. -/
def MaskCall (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ x : Option (alloc.vec.Vec Bool),
    (P.Insts.CoreOpsFunctionFnMutTupleShared0OptionBool (σ := σ) (alloc.vec.Vec Bool)).call_mut
      (fun o => ok (core.option.Option.is_some o)) x =
      ok (x.isSome, fun o => ok (core.option.Option.is_some o))

private theorem bindJoin {α β : Type} (m : Result α) (f : α → Result β) {x y}
    (ran : m = ok x) (last : f x = ok y) : m >>= f = ok y := by
  simpa [ran] using last

theorem collectReturn {inputs : Inputs (σ := σ)} (par : bald_par.Par) (isSome : MaskCall σ)
    (script : inputs.script = none) (two : inputs.files.val.length = 2)
    (masked : ∃ mask, inputs.discarded.val[0]? = some (some mask))
    (reads : ∀ (k : Nat) o, inputs.files.val[k]? = some o →
      ∃ out, file_references inputs (true,none) (numbered k) o = ok out)
    (room : ∀ files, Read inputs true none files → (joined 0 files.val).length ≤ Std.Usize.max) :
    ∃ found, collect par inputs = ok found ∧
      ∃ files, Read inputs true none files ∧ join files inputs.ld_lld = ok found := by
  obtain ⟨mask,head⟩ := masked
  have any : inputs.discarded.val.any Option.isSome = true :=
    List.any_eq_true.mpr ⟨some mask,List.mem_of_getElem? head,rfl⟩
  have scan := core.slice.iter.IteratorSliceIter.any_eq
    (P.Insts.CoreOpsFunctionFnMutTupleShared0OptionBool (σ := σ) (alloc.vec.Vec Bool))
    (fun o => ok (core.option.Option.is_some o)) Option.isSome isSome inputs.discarded 0
  simp only [List.drop_zero,any] at scan
  obtain ⟨a,b,pair⟩ : ∃ a b, inputs.files.val = [a,b] := by
    revert two
    generalize inputs.files.val = xs
    rintro h
    match xs with
    | [a,b] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp at h
  obtain ⟨x,hx⟩ := reads 0 a (by rw [pair]; rfl)
  obtain ⟨y,hy⟩ := reads 1 b (by rw [pair]; rfl)
  have indices : bald_par.numbered 0 inputs.files.val =
      ok [(numbered 0,a),(numbered 1,b)] := by
    rw [pair]
    obtain ⟨i,hi,vi⟩ := ParLaws.index_ok (n := 0) (by scalar_tac)
    obtain ⟨j,hj,vj⟩ := ParLaws.index_ok (n := 1) (by scalar_tac)
    simp [bald_par.numbered,hi,hj,numbered_val vi,numbered_val vj]
  let fn := collect.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared3Shared4ObjectFilePairVecTupleGlobalIdUsizeU64VecGlobalId (σ := σ)
  have mapRun : bald_par.each (fn.call (inputs,true,none)) [(numbered 0,a),(numbered 1,b)] =
      ok [x,y] := by
    change bald_par.each (fun p => file_references inputs (true,none) p.1 p.2)
      [(numbered 0,a),(numbered 1,b)] = _
    simp [bald_par.each,hx,hy]
  obtain ⟨files,made,val⟩ := ParLaws.collect_ok (ParLaws.gives_map fn (inputs,true,none)
    (ParLaws.gives_enumerate (ParLaws.gives_iter par inputs.files) indices) mapRun)
    (by simp; scalar_tac)
  have read : Read inputs true none files := by
    refine ⟨by simp [val,two],fun k o get => ?_⟩
    rw [pair] at get
    rw [val]
    match k with
    | 0 => cases get; exact ⟨x,rfl,hx⟩
    | 1 => cases get; exact ⟨y,rfl,hy⟩
    | k+2 => simp at get
  obtain ⟨first,dead,all,last,_⟩ := join_exact files inputs.ld_lld (room files read)
  refine ⟨_,?_,files,read,last⟩
  simp only [collect,core.slice.Slice.iter,bind_ok,scan,script,core.option.Option.filter,
    bald_par.Par.iter,rayon.iter.IndexedParallelIterator.enumerate.default,
    rayon.iter.ParallelIterator.map.default,rayon.iter.IntoParallelRefIterator.Blanket,
    SharedDataSlice.Insts.RayonIterIntoParallelIteratorIterSharedDataT]
  exact bindJoin _ (fun fs => join fs inputs.ld_lld) made last

#print axioms collectReturn
end LinkReference.Equivalence.DriverRefusalReturns
