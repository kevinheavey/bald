import ElfReplaceDynsym
import PartialLoop
import Straight
import YieldLoop

/-! Where the symbols of `.dynsym` are after a relink made the table again. A relocation names its symbol by the row, so
`numbers_exact` is what keeps each one on the same symbol. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_dynsym
open PartialLoop (Gives)
open YieldLoop (along numbered)
namespace Renumbered
-- Addition is a different function with and without overflow checks.
set_option linter.unusedSimpArgs false

/-- What the marker for a row that went is. -/
theorem gone : bald_elf_replace_unbind.GONE = 4294967295#u32 := by
  rw [bald_elf_replace_unbind.GONE]; rfl

/-- The new table: the old row that each of its rows comes from. New rows come from none. -/
def rows (stay : List Std.Usize) (imports : Nat) (entries : List Entry) : List (Option Nat) :=
  stay.map (fun i => some i.val) ++ List.replicate imports none ++ entries.map fun e => e.old.map (·.val)

/-- The number that `out` gives to `i` is that of its row, or the one it had if no entry has a place for it. -/
def Placed (place : Entry → Option Std.Usize) (entries : List Entry) (exported : Nat) (before out : List Std.U32) : Prop :=
  out.length = before.length ∧ ∀ i : Nat, (out[i]? = before[i]? ∧ ∀ e ∈ entries, (place e).map (·.val) ≠ some i) ∨
    ∃ x n e, out[i]? = some x ∧ entries[n]? = some e ∧ (place e).map (·.val) = some i ∧ x.val = exported + n

section
variable {T : Type} (fn : core.ops.function.Fn T Entry (Option Std.Usize)) (f : T) (place : Entry → Option Std.Usize)

private theorem mapped (asks : ∀ e, fn.call f e = ok (place e)) (index : Slice Std.U32) (entries : Slice Entry)
    (exported : Std.Usize) (small : exported.val + entries.val.length ≤ 2^32) : Gives (map_exports fn index entries exported f) fun r =>
      r.1 = some () → Placed place entries.val exported.val index.val r.2.val := by
  obtain ⟨xs,yields,are,places⟩ := numbered entries
  unfold map_exports
  refine Gives.step fun it start => Gives.step fun it' start' => ?_
  obtain rfl : (⟨entries,0⟩ : core.slice.iter.Iter Entry) = it := by simpa [core.slice.Slice.iter] using start
  obtain rfl : (⟨⟨entries,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Entry)) = it' := by
    simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default] using start'
  unfold map_exports_loop
  refine along yields (fun i (now : Slice Std.U32) => (i,now)) (fun before now => now.val.length = index.val.length ∧
    ∀ i : Nat, (now.val[i]? = index.val[i]? ∧ ∀ p ∈ before, (place p.2).map (·.val) ≠ some i) ∨
      ∃ x n e, now.val[i]? = some x ∧ entries.val[n]? = some e ∧ (place e).map (·.val) = some i ∧ x.val = exported.val + n)
    ?_ ?_ ⟨rfl,fun i => .inl ⟨rfl,by simp⟩⟩
  · rintro i j ⟨n,e⟩ now before next here ⟨len,all_⟩
    have at_ := places _ here
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Entry) i =
      ok (some (n,e),j) := next
    unfold map_exports_loop.body
    simp only [next,bind_ok,uncurry,asks]
    cases is : place e with
    | none =>
      refine Gives.ret ⟨now,rfl,len,fun i => (all_ i).imp (fun ⟨a,b⟩ => ⟨a,?_⟩) id⟩
      simp only [List.forall_mem_append,List.forall_mem_singleton]
      exact ⟨b,by simp [is]⟩
    | some k =>
      have lt : n.val < entries.val.length := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨sum,run,wrap,sum_⟩ := Straight.plusSize exported n (by scalar_tac)
      simp only [run,wrap,lift,bind_ok]
      obtain ⟨r,conv,fits,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec sum)
      obtain ⟨val,rfl,val_⟩ := fits (by scalar_tac)
      simp only [conv,bind_ok,core.result.Result.ok,core.option.Try.branch]
      refine Gives.step fun s set => ?_
      obtain ⟨inside,s_⟩ : k.val < now.val.length ∧ s.val = now.val.set k.val val := by
        unfold Slice.update at set
        split at set
        · simp at set
        · rename_i there
          have := show _ = s by simpa using set
          exact ⟨(List.getElem?_eq_some_iff.mp there).1,by rw [← this]; simp⟩
      refine Gives.ret ⟨s,rfl,by rw [s_]; simpa using len,fun i => ?_⟩
      by_cases same : i = k.val
      · refine .inr ⟨val,n.val,e,?_,at_,by simp [is,same],by omega⟩
        rw [s_,same]; simp [inside]
      · rcases all_ i with ⟨a,b⟩ | ⟨x,m,e',a,b⟩
        · refine .inl ⟨by rw [s_,List.getElem?_set_ne (fun h => same h.symm)]; exact a,?_⟩
          simp only [List.forall_mem_append,List.forall_mem_singleton]
          exact ⟨b,by simpa [is] using fun h : k.val = i => same h.symm⟩
        · exact .inr ⟨x,m,e',by rw [s_,List.getElem?_set_ne (fun h => same h.symm)]; exact a,b⟩
  · rintro i j now next ⟨len,all_⟩
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Entry) i =
      ok (none,j) := next
    unfold map_exports_loop.body
    simp only [next,bind_ok,uncurry]
    refine Gives.ret fun _ => ⟨len,fun i => (all_ i).imp (fun ⟨a,b⟩ => ⟨a,fun e he => ?_⟩) id⟩
    rw [← are] at he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact b p hp
end

private theorem same_value {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

private theorem extended {α : Type} (v w : alloc.vec.Vec α) :
    Gives (alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec α) v w) fun u => u.val = v.val ++ w.val := by
  unfold alloc.vec.Vec.extend
  refine Gives.step fun it start => ?_
  obtain rfl := same_value start
  refine along (core.iter.traits.iterator.Iterator.Yields.ofVec w) (fun i (u : alloc.vec.Vec α) => (u,i))
    (fun before u => u.val = v.val ++ before) ?_ ?_ (by simp)
  · intro i j x u before next _ here
    have next : alloc.vec.into_iter.IteratorIntoIter.next i = ok (some x,j) := next
    unfold alloc.vec.Vec.extendStep
    show Gives (alloc.vec.into_iter.IteratorIntoIter.next i >>= _) _
    rw [Straight.pass next]
    refine Gives.step fun u' add => Gives.ret ⟨u',rfl,?_⟩
    rw [show u'.val = _ from PartialLoop.pushed _ add,here,List.append_assoc]
  · intro i j u next here
    have next : alloc.vec.into_iter.IteratorIntoIter.next i = ok (none,j) := next
    unfold alloc.vec.Vec.extendStep
    show Gives (alloc.vec.into_iter.IteratorIntoIter.next i >>= _) _
    rw [Straight.pass next]
    exact Gives.ret here

/-- The rows that stay get their numbers. -/
private theorem kept (stay : Slice Std.Usize) (index : alloc.vec.Vec Std.U32) (few : stay.val.length ≤ 2^32) :
    Gives (symbol_indices_loop0 ⟨⟨stay,0⟩,0#usize⟩ index) fun out => out.val.length = index.val.length ∧
      ∀ i : Nat, (out.val[i]? = index.val[i]? ∧ ∀ o ∈ stay.val, o.val ≠ i) ∨
        ∃ x n o, out.val[i]? = some x ∧ stay.val[n]? = some o ∧ o.val = i ∧ x.val = n := by
  obtain ⟨xs,yields,are,places⟩ := numbered stay
  unfold symbol_indices_loop0
  refine along yields (fun i (now : alloc.vec.Vec Std.U32) => (i,now)) (fun before now => now.val.length = index.val.length ∧
    ∀ i : Nat, (now.val[i]? = index.val[i]? ∧ ∀ p ∈ before, p.2.val ≠ i) ∨
      ∃ x n o, now.val[i]? = some x ∧ stay.val[n]? = some o ∧ o.val = i ∧ x.val = n) ?_ ?_ ⟨rfl,fun i => .inl ⟨rfl,by simp⟩⟩
  · rintro i j ⟨n,o⟩ now before next here ⟨len,all_⟩
    have at_ : stay.val[n.val]? = some o := places _ here
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.Usize) i =
      ok (some (n,o),j) := next
    unfold symbol_indices_loop0.body
    simp only [next,bind_ok,uncurry,lift]
    refine Gives.step fun ⟨x,back⟩ got => Gives.ret ⟨_,rfl,?_⟩
    obtain ⟨there,set⟩ := PartialLoop.got_mut _ got
    dsimp only at there set
    have inside : o.val < now.val.length := (List.getElem?_eq_some_iff.mp there).1
    refine ⟨by rw [set]; simpa using len,fun i => ?_⟩
    by_cases same : i = o.val
    · refine .inr ⟨UScalar.cast .U32 n,n.val,o,by rw [set,same]; simp [inside],at_,same.symm,?_⟩
      have lt : n.val < stay.val.length := (List.getElem?_eq_some_iff.mp at_).1
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt few)
    · have away : (now.val.set o.val (UScalar.cast .U32 n))[i]? = now.val[i]? :=
        List.getElem?_set_ne (fun h => same h.symm)
      rcases all_ i with ⟨a,b⟩ | ⟨x,m,o',a,b⟩
      · refine .inl ⟨by rw [set,away]; exact a,?_⟩
        simp only [List.forall_mem_append,List.forall_mem_singleton]
        exact ⟨b,fun h => same h.symm⟩
      · exact .inr ⟨x,m,o',by rw [set,away]; exact a,b⟩
  · rintro i j now next ⟨len,all_⟩
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.Usize) i =
      ok (none,j) := next
    unfold symbol_indices_loop0.body
    simp only [next,bind_ok,uncurry]
    refine Gives.ret ⟨len,fun i => (all_ i).imp (fun ⟨a,b⟩ => ⟨a,fun o ho => ?_⟩) id⟩
    rw [← are] at ho
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ho
    exact b p hp

/-- The new imports get the numbers after those. -/
private theorem added (lo hi : Std.Usize) (index : alloc.vec.Vec Std.U32) (small : hi.val ≤ 2^32) :
    Gives (symbol_indices_loop1 ⟨lo,hi⟩ index) fun out => ∃ l : List Std.U32, out.val = index.val ++ l ∧
      l.map (·.val) = List.range' lo.val (hi.val - lo.val) := by
  obtain ⟨xs,yields,are⟩ := core.iter.traits.iterator.Iterator.Yields.range lo hi
  unfold symbol_indices_loop1
  rw [← are]
  refine along yields (fun i (now : alloc.vec.Vec Std.U32) => (i,now)) (fun before now => ∃ l : List Std.U32,
    now.val = index.val ++ l ∧ l.map (·.val) = before.map UScalar.val) ?_ ?_ ⟨[],by simp,rfl⟩
  · rintro i j x now before next here ⟨l,is,vals⟩
    have next : core.iter.range.IteratorRange.next core.iter.range.StepUsize i = ok (some x,j) := next
    unfold symbol_indices_loop1.body
    simp only [next,bind_ok,uncurry,lift]
    refine Gives.step fun out push => Gives.ret ⟨out,rfl,l ++ [UScalar.cast .U32 x],?_,?_⟩
    · rw [show out.val = _ from PartialLoop.pushed _ push,is,List.append_assoc]
    · have lt : x.val < hi.val := by
        have := List.mem_map_of_mem (f := UScalar.val) here
        rw [are,List.mem_range'_1] at this
        omega
      simp only [List.map_append,vals,List.map_cons,List.map_nil]
      rw [UScalar.cast_val_eq]
      exact congrArg (fun k => _ ++ [k]) (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt small))
  · rintro i j now next here
    have next : core.iter.range.IteratorRange.next core.iter.range.StepUsize i = ok (none,j) := next
    unfold symbol_indices_loop1.body
    simp only [next,bind_ok,uncurry]
    exact Gives.ret here

/-- **Each number that relocations use for a symbol leads to the row that now has it.** The old rows come first, then the new
imports, and then `named`, the new exports that relocations already name. A symbol that went has the marker. -/
theorem numbers_exact (count named exported : Std.Usize) (stay : Slice Std.Usize) (entries : Slice Entry)
    (small : exported.val + entries.val.length ≤ 2^32) (first : stay.val.length ≤ exported.val) :
    Gives (symbol_indices count named stay exported entries) fun r => ∀ v, r = some v →
      let imports := exported.val - stay.val.length
      let new := rows stay.val imports entries.val
      v.val.length = count.val + imports + named.val ∧
      (∀ i < count.val, ∃ x, v.val[i]? = some x ∧
        (new[x.val]? = some (some i) ∨ x = 4294967295#u32 ∧ some i ∉ new)) ∧
      (∀ k < imports, ∃ x, v.val[count.val + k]? = some x ∧ x.val = stay.val.length + k) ∧
      (∀ k < named.val, ∃ x, v.val[count.val + imports + k]? = some x ∧
        ((∃ n e, entries.val[n]? = some e ∧ e.numbered.map (·.val) = some k ∧ x.val = exported.val + n) ∨
          x = 4294967295#u32 ∧ ∀ e ∈ entries.val, e.numbered.map (·.val) ≠ some k)) := by
  have filled (n : Std.Usize) : Gives (alloc.vec.from_elem_global core.clone.CloneU32 4294967295#u32 n) fun v =>
      v.val = List.replicate n.val 4294967295#u32 := by
    intro v ran
    obtain ⟨u,run,val,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 4294967295#u32 n rfl)
    rw [ran] at run
    obtain rfl := same_value run
    exact val
  unfold symbol_indices
  simp only [gone]
  refine Gives.step fun index made => ?_
  have made := filled count index made
  refine Gives.step fun it start => Gives.step fun it' start' => ?_
  obtain rfl : (⟨stay,0⟩ : core.slice.iter.Iter Std.Usize) = it := by simpa [core.slice.Slice.iter] using start
  obtain rfl : (⟨⟨stay,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize)) = it' := by
    simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default] using start'
  refine Gives.step fun index1 ran => ?_
  obtain ⟨len1,all1⟩ := kept stay index (by omega) index1 ran
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut]
  refine Gives.step fun ⟨o,s1⟩ ran => ?_
  have placed := mapped _ () (·.old) (fun _ => rfl) index1.slice entries exported small _ ran
  dsimp only at placed
  cases o with
  | none =>
    refine Gives.step fun cf way => ?_
    obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := same_value way
    intro r ran v h
    obtain rfl : none = r := same_value ran
    simp at h
  | some u =>
  obtain ⟨len2,all2⟩ := placed rfl
  refine Gives.step fun cf way => ?_
  obtain rfl : core.ops.control_flow.ControlFlow.Continue u = cf := same_value way
  refine Gives.step fun index3 ran => ?_
  obtain ⟨l,is3,vals⟩ := added stay.len exported _ (by omega) index3 ran
  refine Gives.step fun numbers made' => ?_
  have made' := filled named numbers made'
  refine Gives.step fun ⟨o,s3⟩ ran => ?_
  have placed := mapped _ () (·.numbered) (fun _ => rfl) numbers.slice entries exported small _ ran
  dsimp only at placed
  cases o with
  | none =>
    refine Gives.step fun cf way => ?_
    obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := same_value way
    intro r ran v h
    obtain rfl : none = r := same_value ran
    simp at h
  | some u =>
  obtain ⟨len4,all4⟩ := placed rfl
  refine Gives.step fun cf way => ?_
  obtain rfl : core.ops.control_flow.ControlFlow.Continue u = cf := same_value way
  refine Gives.step fun v ran => Gives.ret fun v' h => ?_
  obtain rfl : v = v' := by simpa using h
  have is := extended _ _ v ran
  replace is : v.val = (s1.val ++ l) ++ s3.val := by rw [is,is3]; rfl
  have c1 : s1.val.length = count.val := by
    rw [len2]; show index1.val.length = _; rw [len1,made]; simp
  have c3 : s3.val.length = named.val := by rw [len4]; show numbers.val.length = _; rw [made']; simp
  have cl : l.length = exported.val - stay.val.length := by simpa using congrArg List.length vals
  refine ⟨by rw [is]; simp [c1,c3,cl]; omega,fun i hi => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · have at_ : v.val[i]? = s1.val[i]? := by
      rw [is,List.append_assoc,List.getElem?_append_left (by omega)]
    rcases all2 i with ⟨a,b⟩ | ⟨x,n,e,a,b,c,d⟩
    · rcases all1 i with ⟨a',b'⟩ | ⟨x,n,o,a',b',c',d'⟩
      · refine ⟨4294967295#u32,?_,.inr ⟨rfl,?_⟩⟩
        · rw [at_,a]; show index1.val[i]? = _; rw [a',made]; simp [hi]
        · simp only [rows,List.mem_append,List.mem_map,List.mem_replicate,Option.some.injEq,not_or]
          refine ⟨⟨fun ⟨o,ho,same⟩ => b' o ho same,by simp⟩,fun ⟨e,he,same⟩ => b e he same⟩
      · refine ⟨x,by rw [at_,a]; exact a',.inl ?_⟩
        have lt := (List.getElem?_eq_some_iff.mp b').1
        simp only [rows,List.append_assoc]
        rw [d',List.getElem?_append_left (by simpa using lt)]
        simp [b',c']
    · refine ⟨x,by rw [at_,a],.inl ?_⟩
      simp only [rows]
      rw [d,List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append,List.length_map,List.length_replicate]
      rw [show exported.val + n - (stay.val.length + (exported.val - stay.val.length)) = n by omega]
      simp [b,c]
  · have lt : k < l.length := by omega
    refine ⟨l[k],?_,?_⟩
    · rw [is,List.append_assoc,List.getElem?_append_right (by omega),show count.val + k - s1.val.length = k by omega,
        List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
    · have := congrArg (·[k]?) vals
      simpa [lt,hk] using this
  · have at_ : v.val[count.val + (exported.val - stay.val.length) + k]? = s3.val[k]? := by
      rw [is,List.getElem?_append_right (by simp [c1,cl])]
      simp only [List.length_append,c1,cl]
      rw [show count.val + (exported.val - stay.val.length) + k - (count.val + (exported.val - stay.val.length)) = k by omega]
    rcases all4 k with ⟨a,b⟩ | ⟨x,n,e,a,b,c,d⟩
    · refine ⟨4294967295#u32,?_,.inr ⟨rfl,b⟩⟩
      rw [at_,a]; show numbers.val[k]? = _; rw [made']; simp [hk]
    · exact ⟨x,by rw [at_,a],.inl ⟨n,e,b,c,d⟩⟩

#print axioms numbers_exact
end Renumbered
