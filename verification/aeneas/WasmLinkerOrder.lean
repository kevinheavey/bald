import WasmLinkerCode
import Straight
import ParLaws
import WasmLinkBegins

/-! The constructors that `__wasm_call_ctors` runs, and their order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_linker_code
open Aeneas.Std.core.iter.traits.iterator (Iterator)
namespace WasmLinkerOrder

abbrev Row := Std.Usize × Std.Usize
abbrev Listed := Std.U32 × Std.Usize
variable {E I F : Type}

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem equal {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← equal h]; simp
  · simp at h

/-- `answer` is what the link says that a listed symbol stands for, if anything. -/
def Answers (fn : core.ops.function.Fn F Row (core.result.Result (Option Row) E)) (f : F) (answer : Row → Option Row) : Prop :=
  ∀ r a, fn.call f r = ok (.Ok a) → a = answer r

/-- The constructors of one file, as it lists them. -/
def ofFile (answer : Row → Option Row) (file : Std.Usize) (listed : List Listed) : List (Std.U32 × Row) :=
  listed.filterMap fun c => (answer (file,c.2)).map (c.1,·)

private theorem one {fn : core.ops.function.Fn F Row (core.result.Result (Option Row) E)} {f : F} {answer} (knows : Answers fn f answer)
    {file : Std.Usize} (s : Slice Listed) : ∀ (n i : Nat) (found : alloc.vec.Vec (Std.U32 × Row)) {out}, s.val.length - i = n →
    constructors_loop0_loop0 fn ⟨s,i⟩ f found file = ok out →
    match out.2 with
    | none => out.1.val = found.val ++ ofFile answer file (s.val.drop i)
    | some r => ∃ e, r = .Err e := by
  intro n
  induction n with
  | zero =>
    intro i found out left ran
    have h : ¬ i < s.val.length := by omega
    rw [constructors_loop0_loop0,loop.eq_def] at ran
    have next : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter Listed) = ok (none,⟨s,i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,h]
    simp only [constructors_loop0_loop0.body,next,bind_ok,uncurry] at ran
    cases equal ran
    simp [ofFile,List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]
  | succ n ih =>
    intro i found out left ran
    have h : i < s.val.length := by omega
    have next : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter Listed) = ok (some s.val[i],⟨s,i+1⟩) := by
      simp only [core.slice.iter.IteratorSliceIter.next]
      exact dite_eq_left h
    rw [constructors_loop0_loop0,loop.eq_def] at ran
    rw [List.drop_eq_getElem_cons h]
    generalize s.val[i] = c at next ⊢
    obtain ⟨p,x⟩ := c
    obtain ⟨c,body,ran⟩ := unbind ran
    simp only [constructors_loop0_loop0.body,next,bind_ok] at body
    obtain ⟨r,called,body⟩ := unbind body
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
      obtain ⟨r1,same,body⟩ := unbind body
      cases equal body
      cases equal ran
      obtain ⟨e',-,same⟩ := unbind same
      cases equal same
      exact ⟨_,rfl⟩
    | Ok a =>
      have is := knows _ _ called
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
      cases a with
      | none =>
        cases equal body
        have := ih (i+1) found (by omega) ran
        simpa [ofFile,← is] using this
      | some g =>
        obtain ⟨found1,put,body⟩ := unbind body
        cases equal body
        have := ih (i+1) found1 (by omega) ran
        rw [pushed put] at this
        simpa [ofFile,← is] using this

/-- The constructors of all files, file by file. -/
def listed (answer : Row → Option Row) (files : List (Std.Usize × Slice Listed)) : List (Std.U32 × Row) :=
  files.flatMap fun f => ofFile answer f.1 f.2.val

/-- Priorities decide the order, and otherwise it stays. -/
def ordered (cs : List (Std.U32 × Row)) : List (Std.U32 × Row) := cs.mergeSort fun a b => decide (a.1.val ≤ b.1.val)

/-- **All constructors, once and in order.** `constructors` gives every one that a file lists and the link has a function for,
by priority and then in the order of the files and of their lists, unless one of them is refused. -/
theorem constructors_ordered {it : Iterator I (Std.Usize × Slice Listed)} {fn : core.ops.function.Fn F Row (core.result.Result (Option Row) E)}
    {f : F} {answer} (knows : Answers fn f answer) {i : I} {files} (yields : it.Yields i files) {v} (ran : constructors it fn i f = ok (.Ok v)) :
    v.val = ordered (listed answer files) := by
  have go : ∀ {i files}, it.Yields i files → ∀ {found : alloc.vec.Vec (Std.U32 × Row)}, constructors_loop0 it fn i f found = ok (.Ok v) →
      v.val = ordered (found.val ++ listed answer files) := by
    intro i files yields
    induction yields with
    | nil step =>
      intro found ran
      rw [constructors_loop0,loop.eq_def] at ran
      obtain ⟨c,body,ran⟩ := unbind ran
      simp only [constructors_loop0.body,step,bind_ok,uncurry,alloc.vec.Vec.deref_mut,lift,alloc.slice.Slice.sort_by_key] at body
      obtain ⟨out,sort,is⟩ := ParLaws.stable_ok (s := found.slice) (ParLaws.order_nat (fun c : Std.U32 × Row => c.1.val)
        (cmp := fun a b => do
          let (x,_) ← (constructors.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32PairUsizeUsizeU32 it fn).call_mut () a
          let (y,_) ← (constructors.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32PairUsizeUsizeU32 it fn).call_mut () b
          core.cmp.OrdU32.cmp x y)
        fun ⟨_,_⟩ _ ⟨_,_⟩ _ => by
          simp only [constructors.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32PairUsizeUsizeU32.call_mut,bind_ok,uncurry])
      obtain ⟨s1,sorted,body⟩ := unbind body
      cases equal body
      cases equal ran
      cases equal (sort.symm.trans sorted)
      change out.val = _
      rw [is]
      simp only [listed,List.flatMap_nil,List.append_nil,ordered]
      exact ParLaws.mergeSort_congr _ _ _ fun a _ b _ => by simp [← decide_not]
    | cons step rest ih =>
      rename_i i j x xs
      intro found ran
      rw [constructors_loop0,loop.eq_def] at ran
      obtain ⟨c,body,ran⟩ := unbind ran
      obtain ⟨file,l⟩ := x
      simp only [constructors_loop0.body,step,bind_ok,uncurry,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at body
      obtain ⟨⟨found1,early⟩,inner,body⟩ := unbind body
      have is := one knows l _ 0 found rfl inner
      cases early with
      | some r =>
        obtain ⟨e,rfl⟩ := is
        cases equal body
        cases equal ran
      | none =>
        cases equal body
        have := ih (found := found1) ran
        rw [this,is]
        simp [listed]
  simpa using go yields ran

/-- **The call of each constructor** is what `call` says of its function, in the same order. -/
theorem calls_ok {fn : core.ops.function.Fn F Row (core.result.Result (Std.U32 × Std.Usize) E)} {f : F} {s : Slice (Std.U32 × Row)} {v}
    (ran : calls fn s f = ok (.Ok v)) : List.Forall₂ (fun c r => fn.call f c.2 = ok (.Ok r)) s.val v.val := by
  have go : ∀ (n i : Nat) (found : alloc.vec.Vec (Std.U32 × Std.Usize)), s.val.length - i = n → calls_loop fn ⟨s,i⟩ f found = ok (.Ok v) →
      ∃ rest, v.val = found.val ++ rest ∧ List.Forall₂ (fun c r => fn.call f c.2 = ok (.Ok r)) (s.val.drop i) rest := by
    intro n
    induction n with
    | zero =>
      intro i found left ran
      have h : ¬ i < s.val.length := by omega
      rw [calls_loop,loop.eq_def] at ran
      have next : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter (Std.U32 × Row)) = ok (none,⟨s,i⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next,h]
      simp only [calls_loop.body,next,bind_ok,uncurry] at ran
      cases equal ran
      exact ⟨[],by simp,by rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]; exact .nil⟩
    | succ n ih =>
      intro i found left ran
      have h : i < s.val.length := by omega
      have next : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter (Std.U32 × Row)) = ok (some s.val[i],⟨s,i+1⟩) := by
        simp only [core.slice.iter.IteratorSliceIter.next]
        exact dite_eq_left h
      rw [calls_loop,loop.eq_def] at ran
      rw [List.drop_eq_getElem_cons h]
      generalize s.val[i] = c at next ⊢
      obtain ⟨p,x⟩ := c
      obtain ⟨c,body,ran⟩ := unbind ran
      simp only [calls_loop.body,next,bind_ok] at body
      obtain ⟨r,called,body⟩ := unbind body
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
        obtain ⟨r1,same,body⟩ := unbind body
        cases equal body
        cases equal ran
        obtain ⟨_,-,same⟩ := unbind same
        cases equal same
      | Ok a =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
        obtain ⟨found1,put,body⟩ := unbind body
        cases equal body
        obtain ⟨rest,is,all⟩ := ih (i+1) found1 (by omega) ran
        rw [pushed put] at is
        exact ⟨a::rest,by simpa using is,.cons called all⟩
  have ran : calls_loop fn ⟨s,0⟩ f (alloc.vec.Vec.with_capacity _ s.len) = ok (.Ok v) := by
    simpa only [calls,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] using ran
  obtain ⟨rest,is,all⟩ := go _ 0 _ rfl ran
  rw [is]
  simpa [alloc.vec.Vec.with_capacity] using all

#print axioms calls_ok
#print axioms constructors_ordered

/-- What a file lists, as numbers. -/
def numbers (listed : List Listed) : List (Nat × Nat) := listed.map fun c => (c.1.val,c.2.val)

def row (r : Row) : WasmLink.Meaning.Row := (r.1.val,r.2.val)

/-- **These are the constructors that the claim asks for.** Bald looks at the files in the order of the link, and has a function for
exactly the symbols that the claim counts. Then `rows` are the constructors that have to run, in order, and Bald gives the function of each. -/
theorem constructors_running {it : Iterator I (Std.Usize × Slice Listed)} {fn : core.ops.function.Fn F Row (core.result.Result (Option Row) E)}
    {f : F} {answer} (knows : Answers fn f answer) {i : I} {files} (yields : it.Yields i files) {v} (ran : constructors it fn i f = ok (.Ok v))
    {l : WasmLink.Meaning.Link} {live : List Nat} {kept : WasmLink.Meaning.Thing → Bool}
    (same : files.map (fun f => (f.1.val,numbers f.2.val)) = l.listed.map fun f => (f,(l.files[f]?.map (·.inits)).getD []))
    (counts : ∀ f ∈ files, ∀ c ∈ f.2.val, (answer (f.1,c.2)).isSome = (l.lists (f.1.val,c.2.val) && l.runs live kept (f.1.val,c.2.val))) :
    ∃ rows : List Row, l.running live kept = rows.map row ∧ rows.map answer = v.val.map fun c => some c.2 := by
  let joint := files.flatMap fun f => f.2.val.filterMap fun c => (answer (f.1,c.2)).map fun g => (c.1,(f.1,c.2),g)
  have mine : listed answer files = joint.map fun j => (j.1,j.2.2) := by
    simp only [joint,listed,ofFile,List.map_flatMap,List.map_filterMap,Option.map_map]
    rfl
  have theirs : (l.listed.flatMap fun f => (l.listing f).filter (l.runs live kept ∘ (·.2))) = joint.map fun j => (j.1.val,row j.2.1) := by
    have : (l.listed.flatMap fun f => (l.listing f).filter (l.runs live kept ∘ (·.2))) =
        (files.map fun f => (f.1.val,numbers f.2.val)).flatMap fun f => f.2.filterMap fun c =>
          if l.lists (f.1,c.2) && l.runs live kept (f.1,c.2) then some (c.1,f.1,c.2) else none := by
      rw [same,List.flatMap_map]
      refine List.flatMap_congr fun f _ => ?_
      simp only [WasmLink.Meaning.Link.listing,List.filter_filterMap]
      refine List.filterMap_congr fun c _ => ?_
      cases l.lists (f,c.2) <;> cases b : l.runs live kept (f,c.2) <;> simp [b,Option.filter]
    rw [this,List.flatMap_map,List.map_flatMap]
    refine List.flatMap_congr fun f m => ?_
    simp only [numbers,List.filterMap_map,List.map_filterMap]
    refine List.filterMap_congr fun c m' => ?_
    have := counts f m c m'
    simp only [Function.comp,← this,row]
    cases answer (f.1,c.2) <;> rfl
  have answers : ∀ j ∈ joint, answer j.2.1 = some j.2.2 := by
    intro j m
    simp only [joint,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff] at m
    obtain ⟨f,-,c,-,g,is,rfl⟩ := m
    exact is
  let sorted := joint.mergeSort fun a b => decide (a.1.val ≤ b.1.val)
  refine ⟨sorted.map (·.2.1),?_,?_⟩
  · rw [l.running_eq,theirs,← List.map_mergeSort (r := fun a b => decide (a.1.val ≤ b.1.val)) (fun _ _ _ _ => rfl),List.map_map,List.map_map]
    rfl
  · rw [constructors_ordered knows yields ran,ordered,mine,
      ← List.map_mergeSort (r := fun a b => decide (a.1.val ≤ b.1.val)) (fun _ _ _ _ => rfl),List.map_map,List.map_map]
    exact List.map_congr_left fun j m => answers j ((List.mergeSort_perm _ _).mem_iff.mp m)

#print axioms constructors_running

end WasmLinkerOrder
