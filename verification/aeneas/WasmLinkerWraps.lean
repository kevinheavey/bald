import WasmLinkerBodies

/-! The functions that wrap commands: one for each, at the numbers that others use for them. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_linker_code LinkBytes
open WasmLink.Meaning (Link Image Thing functionAt typeAt ops?)
namespace WasmLinkerWraps
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Row := Std.Usize × Std.Usize
abbrev Function := Std.U32 × alloc.vec.Vec Std.U8
variable {E F : Type}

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

theorem same_row (a b : Row) : core.tuple.PartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize a b = ok (decide (a = b)) := by
  obtain ⟨a,c⟩ := a
  obtain ⟨b,d⟩ := b
  by_cases h : a = b <;> by_cases k : c = d <;> simp [core.tuple.PartialEqPair.eq,h,k]

theorem has_key (m : List (Row × Std.U32)) (r : Row) :
    hashbrown_1.map.HashMap.contains_key (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize)
      (Pair.Insts.CoreHashHash Usize.Insts.CoreHashHash Usize.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
      allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
      (Pair.Insts.CoreHashHash Usize.Insts.CoreHashHash Usize.Insts.CoreHashHash)
      (equivalent.Equivalent.Blanket (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize) (core.borrow.Borrow.Blanket Row)) m r =
      ok (decide (r ∈ m.map (·.1))) := by
  unfold hashbrown_1.map.HashMap.contains_key
  induction m with
  | nil => rfl
  | cons x m ih =>
    simp only [List.foldr_cons,equivalent.Equivalent.Blanket.equivalent,core.borrow.Borrow.Blanket.borrow,bind_ok,same_row] at ih ⊢
    simp only [decide_eq_true_eq] at ih ⊢
    by_cases h : r = x.1 <;> simp [h,ih]

theorem add_key (m : List (Row × Std.U32)) (r : Row) (n : Std.U32) : ∃ old,
    hashbrown_1.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize)
      (Pair.Insts.CoreHashHash Usize.Insts.CoreHashHash Usize.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
      allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator m r n = ok (old,(r,n)::m) := by
  unfold hashbrown_1.map.HashMap.insert
  suffices ∃ old, m.foldr (fun (l, w) rest => do
      let same ← (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize).partialEqInst.eq r l
      if same then ok (some w) else rest) (ok none) = ok old by
    obtain ⟨old,h⟩ := this
    exact ⟨old,by rw [h,bind_ok]⟩
  induction m with
  | nil => exact ⟨none,rfl⟩
  | cons x m ih =>
    simp only [List.foldr_cons,same_row,bind_ok]
    by_cases h : r = x.1
    · exact ⟨_,by simp [h]; rfl⟩
    · obtain ⟨old,ih⟩ := ih
      exact ⟨old,by simpa [h,same_row] using ih⟩

/-- `functions` are those that wrap the commands with a number in `numbers`, which starts with the last one. -/
structure Wrap (fn : core.ops.function.Fn F Row (core.result.Result Function E)) (f : F) (first : Nat) (functions : List Function)
    (numbers : List (Row × Std.U32)) : Prop where
  once : (numbers.map (·.1)).Nodup
  count : functions.length = numbers.length
  there : ∀ c n, (c,n) ∈ numbers → first ≤ n.val ∧ ∃ w, functions[n.val-first]? = some w ∧ fn.call f c = ok (.Ok w)

private theorem place {first i n : Std.U32} {k : Std.Usize} (c : lift (UScalar.cast .U32 k) = ok i) (h : first + i = ok n ∨ lift (Std.U32.wrapping_add first i) = ok n)
    (room : first.val+k.val < 2^32) : n.val = first.val+k.val := by
  have i_ : i.val = k.val := by
    rw [← equal c]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 k (by simp; omega)
  rcases h with h | h
  · have spec := UScalar.add_equiv first i
    rw [h] at spec
    rw [spec.2.1,i_]
  · simp only [lift,ok.injEq] at h
    rw [← h,U32.wrapping_add_val_eq,show UScalar.size .U32 = 2^32 by simp [Std.U32.size,Std.U32.numBits],i_]
    exact Nat.mod_eq_of_lt room

/-- **Each command has a function around it, at its number.** -/
theorem wrappers_ok {fn : core.ops.function.Fn F Row (core.result.Result Function E)} {f : F} {s : Slice Row} {first : Std.U32} {functions numbers}
    (ran : wrappers fn s first f = ok (.Ok (functions,numbers))) (room : first.val+s.val.length < 2^32) :
    Wrap fn f first.val functions.val numbers ∧ ∀ c, c ∈ s.val ↔ c ∈ List.map (·.1) numbers := by
  have go : ∀ (k i : Nat) (fs : alloc.vec.Vec Function) (ns : List (Row × Std.U32)), s.val.length - i = k → i ≤ s.val.length →
      Wrap fn f first.val fs.val ns → (∀ c, c ∈ s.val.take i ↔ c ∈ ns.map (·.1)) → fs.val.length ≤ i →
      wrappers_loop fn ⟨s,i⟩ first f fs ns = ok (.Ok (functions,numbers)) →
      Wrap fn f first.val functions.val numbers ∧ ∀ c, c ∈ s.val ↔ c ∈ List.map (·.1) numbers := by
    intro k
    induction k with
    | zero =>
      intro i fs ns left le wrap all few ran
      have h : ¬ i < s.val.length := by omega
      rw [wrappers_loop,loop.eq_def] at ran
      have next : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter Row) = ok (none,⟨s,i⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next,h]
      simp only [wrappers_loop.body,next,bind_ok,uncurry] at ran
      cases equal ran
      rw [List.take_of_length_le (by omega)] at all
      exact ⟨wrap,all⟩
    | succ k ih =>
      intro i fs ns left le wrap all few ran
      have h : i < s.val.length := by omega
      have next : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter Row) = ok (some s.val[i],⟨s,i+1⟩) := by
        simp only [core.slice.iter.IteratorSliceIter.next]
        exact dite_eq_left h
      rw [wrappers_loop,loop.eq_def] at ran
      have take := List.take_succ_eq_append_getElem h
      generalize s.val[i] = c at next take
      obtain ⟨r,body,ran⟩ := unbind ran
      simp only [wrappers_loop.body,next,bind_ok,has_key,uncurry] at body
      by_cases old : c ∈ ns.map (·.1)
      · simp only [old,decide_true,ite_true] at body
        cases equal body
        refine ih (i+1) fs ns (by omega) h wrap (fun d => ?_) (by omega) ran
        rw [take,List.mem_append,List.mem_singleton,all d]
        exact ⟨fun h => h.elim id fun e => e ▸ old,.inl⟩
      · simp only [old,decide_false,Bool.false_eq_true,ite_false] at body
        obtain ⟨j,cast,body⟩ := unbind body
        obtain ⟨n,sum,body⟩ := unbind body
        obtain ⟨o,put⟩ := add_key ns c n
        rw [put] at body
        simp only [bind_ok,uncurry] at body
        obtain ⟨w,called,body⟩ := unbind body
        cases w with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
          obtain ⟨r1,same,body⟩ := unbind body
          cases equal body
          cases equal ran
          obtain ⟨_,-,same⟩ := unbind same
          cases equal same
        | Ok w =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
          obtain ⟨fs1,push,body⟩ := unbind body
          cases equal body
          have at_ : n.val = first.val+fs.val.length := by
            have few : first.val+(alloc.vec.Vec.len fs).val < 2^32 := by simp; omega
            have := place cast (by first | exact .inl sum | exact .inr sum) few
            simpa using this
          refine ih (i+1) fs1 ((c,n)::ns) (by omega) h ⟨?_,?_,?_⟩ (fun d => ?_) ?_ ran
          · exact List.nodup_cons.mpr ⟨old,wrap.once⟩
          · rw [pushed push]; simp [wrap.count]
          · intro d m mem
            rw [pushed push]
            rcases List.mem_cons.mp mem with e | mem
            · cases e
              exact ⟨by omega,w,by rw [show n.val-first.val = fs.val.length by omega]; simp,called⟩
            · obtain ⟨le,v,there,is⟩ := wrap.there d m mem
              exact ⟨le,v,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1,there],is⟩
          · rw [take,List.mem_append,List.mem_singleton,all d,List.map_cons,List.mem_cons]
            exact Or.comm
          · rw [pushed push]; simp; omega
  have ran : wrappers_loop fn ⟨s,0⟩ first f (alloc.vec.Vec.new Function) [] = ok (.Ok (functions,numbers)) := by
    simpa only [wrappers,hashbrown_1.map.HashMapKVRandomStateGlobal.new,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] using ran
  exact go _ 0 _ _ rfl (Nat.zero_le _) ⟨by simp,by simp,by simp⟩ (by simp) (by simp) ran

/-- **Each exported command is a function that the claim wants** (`Link.Placed`): it runs the constructors, the command and the destructors. `command_made` gives
`right`, and `written` is that the module has these functions at their places. -/
theorem wrapped_ok {fn : core.ops.function.Fn F Row (core.result.Result Function E)} {f : F} {first : Nat} {functions numbers} (wrap : Wrap fn f first functions numbers)
    {l : Link} {im : Image} {out : WasmLink.Module} {thing : Row → Thing}
    (named : ∀ t n, im.at (.command t) = some n → ∃ c x, (c,x) ∈ numbers ∧ x.val = n ∧ thing c = t)
    (right : ∀ c w, fn.call f c = ok (.Ok w) → ∃ type code, l.typeOf (thing c) = some type ∧ typeAt out w.1.val = some type ∧
      ops? (bytes w.2.val).toList = some code ∧ l.IsCommand im (thing c) type code)
    (written : ∀ (i : Nat) w, functions[i]? = some w → functionAt out (first+i) = (typeAt out w.1.val).map (·,(bytes w.2.val).toList)) :
    ∀ t n, im.at (.command t) = some n → l.Placed out im n (.command t) := by
  intro t n at_
  obtain ⟨c,x,mem,rfl,rfl⟩ := named t n at_
  obtain ⟨le,w,there,called⟩ := wrap.there c x mem
  obtain ⟨type,code,declared,same,read,is⟩ := right c w called
  refine ⟨type,_,code,declared,?_,read,is⟩
  have := written _ w there
  rw [show first+(x.val-first) = x.val by omega,same] at this
  exact this

#print axioms wrappers_ok
#print axioms wrapped_ok
end WasmLinkerWraps
