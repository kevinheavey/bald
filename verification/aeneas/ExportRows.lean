import LayoutDynGnuOrder
import LoopRounds
import ParLaws
import PartialLoop

/-! The parts of `order` that move the rows of the dynamic symbol tables. Each takes the new order as a list of old positions. -/
open Aeneas Aeneas.Std Result ControlFlow
open PartialLoop (Gives bound)
open bald_layout_dyn_gnu_order
open bald_layout_types (CopyAlias DynStringOffset DynamicSymbolHash DynsymMap)
open bald_input_types (GlobalId DynamicSymbolId)
namespace ExportRows
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev symbol (s : DynamicSymbolId) : Nat := UScalar.val (ty := .U32) s

/-- A numbered item of a slice. -/
theorem numbered {α : Type} (s : Slice α) (k : Std.Usize) (h : k.val < s.val.length) : ∃ k' : Std.Usize, k'.val = k.val + 1 ∧
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,k.val⟩,k⟩ =
      ok (some (k,s.val[k.val]),⟨⟨s,k'.val⟩,k'⟩) := by
  obtain ⟨k',one,_,k_⟩ := Straight.plusSize k 1#usize (by have := s.property; simp; omega)
  have k_ : k'.val = k.val + 1 := k_
  refine ⟨k',k_,?_⟩
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,h,one,k_]
  rfl

theorem numbered_end {α : Type} (s : Slice α) (k : Std.Usize) (h : ¬ k.val < s.val.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,k.val⟩,k⟩ =
      ok (none,⟨⟨s,k.val⟩,k⟩) := by
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,h]

theorem named (n : Std.Usize) (small : n.val < 2^32) : Gives (DynamicSymbolId.from_usize_unchecked n) fun s => symbol s = n.val := by
  unfold DynamicSymbolId.from_usize_unchecked
  have cast_ : (UScalar.cast .U32 n : Std.U32).val = n.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  simp only [lift,bind_ok,bind_tc_ok]
  first
  | exact Gives.ret cast_
  | exact Gives.step fun _ _ => Gives.ret cast_

theorem global_index (g : GlobalId) : ∃ i, GlobalId.index g = ok i ∧ i.val = UScalar.val (ty := .U32) g := by
  refine ⟨_,rfl,?_⟩
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (UScalar.hBounds (ty := .U32) g) (by scalar_tac))

/-- The aliases get consecutive rows. -/
def Numbered (old : List CopyAlias) (row : Nat) (new : List CopyAlias) : Prop :=
  new.length = old.length ∧ ∀ j a, old[j]? = some a → ∃ s, symbol s = row + j ∧ new[j]? = some { a with index := s }

theorem aliases_numbered (aliases : Slice CopyAlias) (row : Std.Usize) (small : row.val + aliases.val.length ≤ 2^32) :
    Gives (number_aliases aliases row) fun r => Numbered aliases.val row.val r.val := by
  unfold number_aliases number_aliases_loop
  let inv (q : core.ops.range.Range Std.Usize × Slice CopyAlias) : Prop :=
    ∃ k : Std.Usize, q.1 = ⟨k,Slice.len aliases⟩ ∧ k.val ≤ aliases.val.length ∧ q.2.val.length = aliases.val.length ∧
      ∀ j a, aliases.val[j]? = some a → if j < k.val then ∃ s, symbol s = row.val + j ∧ q.2.val[j]? = some { a with index := s }
        else q.2.val[j]? = some a
  refine Gives.loops inv ?_ ⟨0#usize,rfl,Nat.zero_le _,rfl,fun j a at_ => by simpa using at_⟩
  rintro ⟨it,now⟩ ⟨k,rfl,le,size,each_⟩
  dsimp only at size each_ ⊢
  unfold number_aliases_loop.body
  have len_ : (Slice.len aliases).val = aliases.val.length := by simp
  by_cases more : k.val < aliases.val.length
  case neg =>
    simp only [LoopRounds.noNumber k (Slice.len aliases) (by omega),bind_ok,uncurry]
    refine Gives.ret ⟨size,fun j a at_ => ?_⟩
    have := each_ j a at_
    rwa [ite_eq_left (by have := (List.getElem?_eq_some_iff.mp at_).1; omega)] at this
  obtain ⟨k',k_,next⟩ := LoopRounds.number k (Slice.len aliases) (by omega)
  obtain ⟨n,a1,b1,v1⟩ := Straight.plusSize row k (by scalar_tac)
  simp only [next,bind_ok,uncurry,lift,a1,b1]
  refine Gives.step fun s made => ?_
  have s_ := named n (by omega) s made
  obtain ⟨⟨a,back⟩,got,a_,back_⟩ := Straight.result (Slice.index_mut_usize_spec now k (by show k.val < now.val.length; omega))
  have a_ : a = now.val[k.val] := a_
  have back_ : back = fun y => now.set k y := back_
  simp only [got,bind_ok,uncurry]
  refine Gives.ret ⟨k',rfl,by omega,by rw [back_]; simpa using size,fun j b at_ => ?_⟩
  have was := each_ j b at_
  rw [back_]
  have set_ : (now.set k { a with index := s }).val = now.val.set k.val { a with index := s } := by simp
  dsimp only
  rw [set_,k_]
  by_cases here : j = k.val
  · subst here
    rw [ite_eq_right (Nat.lt_irrefl _),List.getElem?_eq_getElem (by omega),Option.some.injEq,← a_] at was
    rw [ite_eq_left (by omega),List.getElem?_set_self (by omega)]
    exact ⟨s,by rw [s_,v1],by rw [was]⟩
  · rw [List.getElem?_set_ne (fun h => here h.symm)]
    by_cases lt : j < k.val
    · rw [ite_eq_left lt] at was; rwa [ite_eq_left (by omega)]
    · rw [ite_eq_right lt] at was; rwa [ite_eq_right (by omega)]

theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → ys.length = xs.length ∧
    ∀ (i : Nat) (h : i < xs.length) (h' : i < ys.length), f xs[i] = ok ys[i]
  | [], ys, ran => by
    obtain rfl : [] = ys := by simpa [bald_par.each] using ran
    exact ⟨rfl,fun i h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, ys, ran => by
    obtain ⟨y,one,ran⟩ := bound (m := f x) ran
    obtain ⟨zs,rest,ran⟩ := bound (m := bald_par.each f xs) ran
    obtain rfl : y :: zs = ys := by simpa using ran
    obtain ⟨len,at_⟩ := each_at rest
    refine ⟨by simp [len],fun i h h' => ?_⟩
    cases i with
    | zero => exact one
    | succ i => exact at_ i (by simpa using h) (by simpa using h')

/-- `table` from `start` in the new order. -/
def Permuted {T : Type} (old : List T) (start : Nat) (entries : List Std.U32) (new : List T) : Prop :=
  new.length = old.length ∧ ∀ j, new[j]? = if j < start then old[j]? else match entries[j-start]? with
    | some p => old[start+p.val]?
    | none => old[j]?

theorem cut_to {T : Type} (v : alloc.vec.Vec T) (n : Std.Usize) :
    Gives (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v { «end» := n }) fun s => n.val ≤ v.val.length ∧ s.val = v.val.take n.val := by
  intro s ran
  unfold alloc.vec.Vec.index at ran
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index] at ran
  split at ran
  · rename_i fits
    have := show _ = s by simpa using ran
    exact ⟨fits,by rw [← this]; simp [List.slice]; rfl⟩
  · simp at ran

theorem cut_from {T : Type} (v : alloc.vec.Vec T) (n : Std.Usize) :
    Gives (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := n }) fun s => n.val ≤ v.val.length ∧ s.val = v.val.drop n.val := by
  intro s ran
  unfold alloc.vec.Vec.index at ran
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at ran
  split at ran
  · rename_i fits
    have := show _ = s by simpa using ran
    exact ⟨fits,by rw [← this]; simp; rfl⟩
  · simp at ran

theorem by_ref {T : Type} (par : bald_par.Par) (s : Slice T) : (rayon.iter.IntoParallelRefIterator.Blanket
    (SharedDataSlice.Insts.RayonIterIntoParallelIteratorIterSharedDataT T)).par_iter par s = ok ⟨par,s⟩ := rfl

/-- Reading one entry. -/
theorem entry_read {T : Type} (copy : core.marker.Copy T) (table : alloc.vec.Vec T) (start : Std.Usize) (p : Std.U32)
    (room : start.val+p.val ≤ Std.Usize.max) :
    Gives ((permute.closure.Insts.CoreOpsFunctionFnTupleShared3U32T copy).call (table,start) p) fun x => table.val[start.val+p.val]? = some x := by
  have cast_ : (UScalar.cast .Usize p : Std.Usize).val = p.val := by simp
  obtain ⟨i,a1,b1,v1⟩ := Straight.plusSize start (UScalar.cast .Usize p) (by rw [cast_]; exact room)
  have read_ : (permute.closure.Insts.CoreOpsFunctionFnTupleShared3U32T copy).call (table,start) p =
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) table i := by
    simp only [permute.closure.Insts.CoreOpsFunctionFnTupleShared3U32T,permute.closure.Insts.CoreOpsFunctionFnTupleShared3U32T.call,lift,bind_ok,bind_tc_ok]
    first
    | exact (by rw [a1,bind_tc_ok] : (start + (UScalar.cast .Usize p : Std.Usize) >>= fun i => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) table i) =
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) table i)
    | exact congrArg (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) table) b1
  rw [read_]
  refine Gives.imp PartialLoop.got fun x at_ => ?_
  rwa [v1,cast_] at at_

theorem permuted {T : Type} (copy : core.marker.Copy T) (par : bald_par.Par) (table : alloc.vec.Vec T) (start : Std.Usize) (entries : Slice Std.U32)
    (room : start.val+entries.val.length ≤ table.val.length) (inside : ∀ p ∈ entries.val, start.val+p.val < table.val.length) :
    Gives (permute copy par table start entries) fun r => Permuted table.val start.val entries.val r.val := by
  have top := table.property
  have count_ : (Slice.len entries).val = entries.val.length := by simp
  obtain ⟨stop,a1,b1,v1⟩ := Straight.plusSize start (Slice.len entries) (by omega)
  unfold permute
  refine Gives.step fun head cut => ?_
  obtain ⟨fits,head_⟩ := cut_to _ _ head cut
  simp only [bald_par.Par.iter,rayon.iter.ParallelIterator.copied.default,rayon.iter.ParallelIterator.map.default,by_ref,bind_ok,bind_tc_ok,lift,a1,b1]
  refine Gives.step fun one ran1 => ?_
  obtain ⟨_,rfl⟩ := ParLaws.chained (fun _ => _) (fun _ => rfl) ran1
  refine Gives.step fun rest cut' => ?_
  obtain ⟨fits',rest_⟩ := cut_from _ _ rest cut'
  refine Gives.step fun two ran2 => ?_
  obtain ⟨_,rfl⟩ := ParLaws.chained (fun _ => _) (fun _ => rfl) ran2
  simp only [rayon.iter.IndexedParallelIterator.with_min_len.default,bind_ok,bind_tc_ok]
  intro r ran
  unfold rayon.iter.IndexedParallelIterator.collect_into_vec.default at ran
  obtain ⟨all,drove,made⟩ := bound ran
  obtain ⟨x,y,left,right,join⟩ := ParLaws.driven_chain drove
  obtain ⟨u,w,first_,second,join'⟩ := ParLaws.driven_chain left
  obtain ⟨es,items_,mid⟩ := ParLaws.driven_map _ _ second
  have a := ParLaws.driven (ParLaws.gives_copied copy (ParLaws.gives_iter par head)) first_
  have b := ParLaws.driven (ParLaws.gives_iter par entries) items_
  have c := ParLaws.driven (ParLaws.gives_copied copy (ParLaws.gives_iter par rest)) right
  rw [ParLaws.vec_val made,join,join',a,c]
  rw [b] at mid
  obtain ⟨many,each_⟩ := each_at mid
  rw [head_,rest_,v1,count_]
  refine ⟨by simp only [List.length_append,List.length_take,List.length_drop,many]; omega,fun j => ?_⟩
  by_cases before_ : j < start.val
  · rw [ite_eq_left before_,List.append_assoc,List.getElem?_append_left (by rw [List.length_take]; omega),List.getElem?_take_of_lt before_]
  rw [ite_eq_right before_,List.append_assoc,List.getElem?_append_right (by rw [List.length_take]; omega),List.length_take,Nat.min_eq_left fits]
  by_cases in_ : j - start.val < entries.val.length
  · rw [List.getElem?_eq_getElem in_,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    exact (entry_read copy table start _ (by have := inside _ (List.getElem_mem in_); omega) _ (each_ _ in_ (by omega))).symm
  · rw [List.getElem?_append_right (by omega),many,List.getElem?_drop,List.getElem?_eq_none (l := entries.val) (by omega)]
    dsimp only; congr 1; omega

/-! ## The aliases -/

/-- How many of these positions are aliases. -/
def late (g : Nat) (es : List Std.U32) : Nat := es.countP (g ≤ ·.val)

theorem late_next (g : Nat) (es : List Std.U32) (k : Nat) (h : k < es.length) :
    late g (es.take (k+1)) = late g (es.take k) + if g ≤ es[k].val then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h,late,List.countP_append,← late]
  simp

theorem late_mono (g : Nat) (es : List Std.U32) {j k : Nat} (h : j ≤ k) :
    late g (es.take j) ≤ late g (es.take k) ∧ late g (es.take k) ≤ late g (es.take j) + (k - j) := by
  have cut : es.take k = es.take j ++ (es.drop j).take (k-j) := by rw [← List.take_add]; congr 1; omega
  have few : late g ((es.drop j).take (k-j)) ≤ k - j := Nat.le_trans List.countP_le_length (by rw [List.length_take]; omega)
  have both : late g (es.take j ++ (es.drop j).take (k-j)) = late g (es.take j) + late g ((es.drop j).take (k-j)) := List.countP_append
  rw [cut,both]
  omega

theorem late_le (g : Nat) (es : List Std.U32) (k : Nat) : late g (es.take k) ≤ k :=
  Nat.le_trans List.countP_le_length (by rw [List.length_take]; omega)

structure Dealt (old : List CopyAlias) (entries : List Std.U32) (g row : Nat) (k : Nat) (kept : List Std.U32) (new : List CopyAlias) : Prop where
  size : new.length = old.length
  few : kept.length = k - late g (entries.take k)
  global : ∀ j p, j < k → entries[j]? = some p → p.val < g → kept[j - late g (entries.take j)]? = some p
  copy : ∀ j p, j < k → entries[j]? = some p → g ≤ p.val → ∃ a s, old[p.val-g]? = some a ∧ symbol s = row + j ∧
    new[late g (entries.take j)]? = some { a with index := s }
  low : ∀ p ∈ kept, p.val < g
  rising : ((new.take (late g (entries.take k))).map (symbol ·.index)).Pairwise (· < ·)
  within : ∀ a ∈ new.take (late g (entries.take k)), row ≤ symbol a.index ∧ symbol a.index < row + k
  count : ∀ j ≤ k, (new.take (late g (entries.take k))).countP (symbol ·.index < row + j) = late g (entries.take j)

/-- All that were moved have earlier rows than a later entry. -/
theorem all_before {l : List CopyAlias} {row k m : Nat} (within : ∀ a ∈ l, row ≤ symbol a.index ∧ symbol a.index < row + k) (le : k ≤ m) :
    l.countP (symbol ·.index < row + m) = l.length := by
  rw [List.countP_eq_length]
  intro a _
  have := (within a ‹_›).2
  simp; omega

theorem aliases_moved (aliases : Slice CopyAlias) (entries : Slice Std.U32) (globals row : Std.Usize) (small : row.val + entries.val.length ≤ 2^32) :
    Gives (move_aliases aliases entries globals row) fun r =>
      Dealt aliases.val entries.val globals.val row.val entries.val.length r.1.val r.2.val := by
  unfold move_aliases
  obtain ⟨old,copied,old_⟩ := Straight.result (alloc.slice.Slice.to_vec_spec CopyAlias.Insts.CoreCloneClone aliases (fun _ _ => rfl))
  have old_ : old.val = aliases.val := by rw [old_]; rfl
  simp only [copied,bind_ok,bind_tc_ok,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  unfold move_aliases_loop
  let inv (q : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U32) × Slice CopyAlias × Std.Usize × alloc.vec.Vec Std.U32) : Prop :=
    ∃ k : Std.Usize, q.1 = ⟨⟨entries,k.val⟩,k⟩ ∧ k.val ≤ entries.val.length ∧ q.2.2.1.val = late globals.val (entries.val.take k.val) ∧
      Dealt aliases.val entries.val globals.val row.val k.val q.2.2.2.val q.2.1.val
  refine Gives.loops inv (x := (⟨⟨entries,0⟩,0#usize⟩,aliases,0#usize,alloc.vec.Vec.with_capacity Std.U32 globals)) ?_
    ⟨0#usize,rfl,Nat.zero_le _,by simp [late],⟨rfl,by simp [late,alloc.vec.Vec.with_capacity],fun j p lt => absurd lt (Nat.not_lt_zero _),
    fun j p lt => absurd lt (Nat.not_lt_zero _),by simp [alloc.vec.Vec.with_capacity],by simp [late],by simp [late],fun j le => by
      obtain rfl : j = 0 := by simpa using le
      simp [late]⟩⟩
  rintro ⟨it,now,moved,kept⟩ ⟨k,rfl,le,moved_,size,few,global,copy,low,rising,within,count⟩
  dsimp only at moved_ size few global copy low rising within count ⊢
  unfold move_aliases_loop.body
  by_cases more : k.val < entries.val.length
  case neg =>
    simp only [numbered_end entries k more,bind_ok,uncurry]
    have full : k.val = entries.val.length := by omega
    exact Gives.ret (full ▸ ⟨size,few,global,copy,low,rising,within,count⟩)
  obtain ⟨k',k_,next⟩ := numbered entries k more
  have grow := late_next globals.val entries.val k.val more
  have most := late_le globals.val entries.val k.val
  simp only [next,bind_ok,uncurry,lift]
  generalize entry : entries.val[k.val] = p at grow ⊢
  have cast_ : (UScalar.cast .Usize p : Std.Usize).val = p.val := by simp
  by_cases here : p.val < globals.val
  · have here_ : (UScalar.cast .Usize p : Std.Usize) < globals := by show (UScalar.cast .Usize p : Std.Usize).val < _; omega
    rw [ite_eq_right (by omega)] at grow
    simp only [here_,ite_true]
    refine Gives.step fun kept' pushed => Gives.ret ⟨k',rfl,by omega,?_,size,?_,fun j q lt at_ g_ => ?_,fun j q lt at_ g_ => ?_,?_,?_,?_,?_⟩
    · dsimp only; rw [k_,moved_,grow]; rfl
    · dsimp only; rw [PartialLoop.pushed _ pushed,List.length_append,few,k_,grow]; simp; omega
    · dsimp only; rw [PartialLoop.pushed _ pushed]
      by_cases last : j = k.val
      · subst last
        obtain rfl : p = q := by rw [List.getElem?_eq_getElem more,entry] at at_; simpa using at_
        rw [List.getElem?_append_right (by omega),few]; simp
      · have was := global j q (by omega) at_ g_
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp was).1]; exact was
    · have : j ≠ k.val := by
        rintro rfl
        rw [List.getElem?_eq_getElem more,entry] at at_
        have : p = q := by simpa using at_
        subst this; omega
      exact copy j q (by omega) at_ g_
    · dsimp only; rw [PartialLoop.pushed _ pushed]
      intro q m
      rcases List.mem_append.mp m with m | m
      · exact low q m
      · obtain rfl := List.mem_singleton.mp m; exact here
    · dsimp only; rw [k_,grow]; exact rising
    · dsimp only; rw [k_,grow]; intro a m; have := within a m; omega
    · dsimp only; rw [k_,grow]; intro j le'
      by_cases last : j = k.val + 1
      · have := count k.val (Nat.le_refl _)
        rw [all_before within (Nat.le_refl _)] at this
        rw [last,grow]
        simp only [Nat.add_zero]
        rw [all_before within (show k.val ≤ k.val + 1 by omega)]; exact this
      · exact count j (by omega)
  · have here_ : ¬ (UScalar.cast .Usize p : Std.Usize) < globals := by show ¬ (UScalar.cast .Usize p : Std.Usize).val < _; omega
    rw [ite_eq_left (by omega)] at grow
    obtain ⟨i,a1,b1,v1⟩ := Straight.minusSize (UScalar.cast .Usize p) globals (by omega)
    obtain ⟨n,a2,b2,v2⟩ := Straight.plusSize row k (by scalar_tac)
    simp only [here_,ite_false,a1,b1,a2,b2,bind_ok]
    refine Gives.step fun a got => Gives.step fun s made => Gives.step fun new put => ?_
    have got := PartialLoop.got a got
    have s_ := named n (by omega) s made
    rw [old_,v1,cast_] at got
    obtain ⟨room,new_⟩ : moved.val < now.val.length ∧ new.val = now.val.set moved.val { a with index := s } := by
      unfold Slice.update at put
      split at put
      · simp at put
      · rename_i y at_
        have := show _ = new by simpa using put
        exact ⟨(List.getElem?_eq_some_iff.mp at_).1,by rw [← this]; simp⟩
    have more_ : new.val.take (late globals.val (entries.val.take k.val) + 1) = now.val.take (late globals.val (entries.val.take k.val)) ++ [{ a with index := s }] := by
      rw [← moved_,new_,List.take_succ_eq_append_getElem (by rw [List.length_set]; exact room),List.take_set_of_le (Nat.le_refl _),List.getElem_set_self]
    have s_ : symbol s = row.val + k.val := by rw [s_,v2]
    obtain ⟨m',a3,b3,v3⟩ := Straight.plusSize moved 1#usize (by have := now.property; simp; omega)
    simp only [a3,b3,bind_ok]
    refine Gives.ret ⟨k',rfl,by omega,?_,by dsimp only; rw [new_]; simpa using size,?_,fun j q lt at_ g_ => ?_,fun j q lt at_ g_ => ?_,low,?_,?_,?_⟩
    · dsimp only; rw [k_,v3,moved_,grow]; rfl
    · dsimp only; rw [few,k_,grow]; omega
    · have : j ≠ k.val := by
        rintro rfl
        rw [List.getElem?_eq_getElem more,entry] at at_
        have : p = q := by simpa using at_
        subst this; omega
      exact global j q (by omega) at_ g_
    · dsimp only; rw [new_]
      by_cases last : j = k.val
      · subst last
        obtain rfl : p = q := by rw [List.getElem?_eq_getElem more,entry] at at_; simpa using at_
        exact ⟨a,s,got,s_,by rw [← moved_]; exact List.getElem?_set_self room⟩
      · obtain ⟨b,s',is,row_,was⟩ := copy j q (by omega) at_ g_
        refine ⟨b,s',is,row_,?_⟩
        have lt := (List.getElem?_eq_some_iff.mp at_).1
        have one := late_next globals.val entries.val j lt
        have two := (late_mono globals.val entries.val (show j+1 ≤ k.val by omega)).1
        rw [List.getElem?_eq_getElem lt,Option.some.injEq] at at_
        rw [at_,ite_eq_left g_] at one
        rw [List.getElem?_set_ne (by omega)]; exact was
    all_goals
      dsimp only
      rw [k_,grow,more_]
    · rw [List.map_append,List.pairwise_append]
      refine ⟨rising,by simp,fun x mx y my => ?_⟩
      obtain ⟨a',ma,rfl⟩ := List.mem_map.mp mx
      obtain rfl := by simpa using my
      show symbol a'.index < symbol s
      have := within a' ma; omega
    · intro b m
      rcases List.mem_append.mp m with m | m
      · have := within b m; omega
      · obtain rfl := List.mem_singleton.mp m
        show row.val ≤ symbol s ∧ symbol s < _
        omega
    · intro j le'
      rw [List.countP_append]
      by_cases last : j = k.val + 1
      · rw [last,all_before within (show k.val ≤ k.val + 1 by omega),grow,List.length_take,Nat.min_eq_left (by omega)]
        have : symbol s < row.val + (k.val+1) := by omega
        simp [this]
      · rw [count j (by omega)]
        have : ¬ symbol s < row.val + j := by omega
        simp [this]

/-! ## The map -/

/-- The row of a global. -/
def rowAt (m : DynsymMap) (g : GlobalId) : Option DynamicSymbolId := match m with
  | .Sparse m => (m.entries.find? (fun e => decide (e.1 = g))).map (·.2)
  | .Dense v => v.val[UScalar.val (ty := .U32) g]?

theorem inserted (m : DynsymMap) (g : GlobalId) (d : DynamicSymbolId) :
    Gives (DynsymMap.insert m g d) fun m' => rowAt m' g = some d ∧ ∀ g', g' ≠ g → rowAt m' g' = rowAt m g' := by
  unfold DynsymMap.insert
  cases m with
  | Sparse m =>
    simp only [std.collections.hash.map.HashMap.insert]
    refine Gives.step fun ⟨old,m'⟩ ran => Gives.ret ?_
    obtain ⟨_,_,ran⟩ := bound ran
    simp only [ok.injEq,Prod.mk.injEq] at ran
    obtain ⟨-,rfl⟩ := ran
    exact ⟨by simp [rowAt],fun g' ne => by simp [rowAt,List.find?_cons,Ne.symm ne]⟩
  | Dense v =>
    obtain ⟨i,at_,i_⟩ := global_index g
    simp only [at_,bind_ok]
    refine Gives.step fun ⟨old,back⟩ ran => Gives.ret ?_
    obtain ⟨was,back_⟩ := PartialLoop.got_mut _ ran
    have room := (List.getElem?_eq_some_iff.mp was).1
    simp only [rowAt,back_]
    rw [i_] at room ⊢
    refine ⟨List.getElem?_set_self room,fun g' ne => List.getElem?_set_ne fun same => ne ?_⟩
    exact (UScalar.eq_of_val_eq (ty := .U32) same).symm

/-- After the first `n` entries. -/
def Renumbered (m : DynsymMap) (tail : List GlobalId) (row : Nat) (entries : List Std.U32) (n : Nat) (m' : DynsymMap) : Prop :=
  (∀ (k : Nat) (p : Std.U32) (g : GlobalId), k < n → entries[k]? = some p → tail[p.val]? = some g → ∃ s, rowAt m' g = some s ∧ symbol s = row + k) ∧
    ∀ g, g ∉ tail → rowAt m' g = rowAt m g

theorem Renumbered.next {m now new : DynsymMap} {tail : List GlobalId} {row n : Nat} {entries : List Std.U32} (h : Renumbered m tail row entries n now)
    (once : tail.Nodup) (each_ : (entries.map (·.val)).Nodup) {p : Std.U32} {g : GlobalId} {s : DynamicSymbolId} (at_ : entries[n]? = some p)
    (is : tail[p.val]? = some g) (s_ : symbol s = row + n) (put : rowAt new g = some s ∧ ∀ g', g' ≠ g → rowAt new g' = rowAt now g') :
    Renumbered m tail row entries (n+1) new := by
  refine ⟨fun k q g' lt at' is' => ?_,fun g' out => ?_⟩
  · by_cases same : k = n
    · subst same
      obtain rfl : p = q := by rw [at_] at at'; simpa using at'
      obtain rfl : g = g' := by rw [is] at is'; simpa using is'
      exact ⟨s,put.1,s_⟩
    · have : g' ≠ g := by
        rintro rfl
        have a := (once.getElem?_inj (List.getElem?_eq_some_iff.mp is).1).mp (is.trans is'.symm)
        refine same ((each_.getElem?_inj (i := k) (j := n) (by simpa using (List.getElem?_eq_some_iff.mp at').1)).mp ?_)
        rw [List.getElem?_map,List.getElem?_map,at_,at']; simp [a]
      rw [put.2 g' this]
      exact h.1 k q g' (by omega) at' is'
  · rw [put.2 g' (fun same => out (same ▸ List.mem_of_getElem? is))]
    exact h.2 g' out

theorem Renumbered.skip {m now : DynsymMap} {tail : List GlobalId} {row n : Nat} {entries : List Std.U32} (h : Renumbered m tail row entries n now)
    {p : Std.U32} (at_ : entries[n]? = some p) (none_ : tail[p.val]? = none) : Renumbered m tail row entries (n+1) now := by
  refine ⟨fun k q g lt at' is => ?_,h.2⟩
  by_cases same : k = n
  · subst same
    obtain rfl : p = q := by rw [at_] at at'; simpa using at'
    rw [none_] at is; simp at is
  · exact h.1 k q g (by omega) at' is

theorem index_is {n : Nat} {i : Std.Usize} (ran : bald_par.index n = ok i) : i.val = n := by
  unfold bald_par.index at ran
  split at ran
  · have := show _ = i by simpa using ran
    rw [← this]; simp
  · simp at ran

theorem dense_go (m : DynsymMap) (tail : Slice GlobalId) (row : Nat) (entries : List Std.U32) (once : tail.val.Nodup)
    (each_ : (entries.map (·.val)).Nodup) (small : row + entries.length ≤ 2^32) : ∀ (rest : List Std.U32) (n : Nat) (dense : Slice DynamicSymbolId),
    entries.drop n = rest → Renumbered m tail.val row entries n (.Dense ⟨dense⟩) →
    Gives (renumber_dense.go tail row n rest dense) fun r => Renumbered m tail.val row entries entries.length (.Dense ⟨r⟩)
  | [], n, dense, eq, h => by
    unfold renumber_dense.go
    have := List.drop_eq_nil_iff.mp eq
    exact Gives.ret ⟨fun k p g lt at_ is => h.1 k p g (by omega) at_ is,h.2⟩
  | p :: rest, n, dense, eq, h => by
    have at_ : entries[n]? = some p := by have := congrArg (·[0]?) eq; simpa using this
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have next : entries.drop (n+1) = rest := by rw [← List.tail_drop,eq]; rfl
    unfold renumber_dense.go
    split
    · rename_i none_
      exact dense_go m tail row entries once each_ small rest (n+1) dense next (h.skip at_ none_)
    · rename_i g is
      obtain ⟨i,index_,i_⟩ := global_index g
      simp only [index_,bind_ok]
      refine Gives.step fun number number_ => Gives.step fun s made => Gives.step fun new put => ?_
      have number_ := index_is number_
      have s_ := named number (by omega) s made
      refine dense_go m tail row entries once each_ small rest (n+1) new next (h.next once each_ at_ is (by rw [s_,number_]) ?_)
      unfold Slice.update at put
      split at put
      · simp at put
      · rename_i y was
        have new_ : new.val = dense.val.set i.val s := by
          have := show _ = new by simpa using put
          rw [← this]; simp
        have room := (List.getElem?_eq_some_iff.mp was).1
        show new.val[_]? = _ ∧ ∀ g', g' ≠ g → new.val[_]? = dense.val[_]?
        rw [new_]
        rw [i_] at room ⊢
        exact ⟨List.getElem?_set_self room,fun g' ne => List.getElem?_set_ne fun same => ne (UScalar.eq_of_val_eq (ty := .U32) same).symm⟩

theorem renumbered (par : bald_par.Par) (m : DynsymMap) (tail : Slice GlobalId) (row : Std.Usize) (entries : Slice Std.U32)
    (once : tail.val.Nodup) (each_ : (entries.val.map (·.val)).Nodup) (small : row.val + entries.val.length ≤ 2^32) :
    Gives (renumber par m tail row entries) (Renumbered m tail.val row.val entries.val entries.val.length) := by
  unfold renumber
  cases m with
  | Dense v =>
    simp only [DynsymMap.dense_mut,lift,bind_ok,bind_tc_ok,uncurry]
    unfold renumber_dense
    refine Gives.step fun r ran => Gives.ret ?_
    exact dense_go (.Dense v) tail row.val entries.val once each_ small entries.val 0 v.slice rfl ⟨fun _ _ _ lt => absurd lt (Nat.not_lt_zero _),fun _ _ => rfl⟩ r ran
  | Sparse v =>
    simp only [DynsymMap.dense_mut,bind_ok,bind_tc_ok,uncurry,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    unfold renumber_loop
    let inv (q : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U32) × DynsymMap) : Prop :=
      ∃ k : Std.Usize, q.1 = ⟨⟨entries,k.val⟩,k⟩ ∧ k.val ≤ entries.val.length ∧ Renumbered (.Sparse v) tail.val row.val entries.val k.val q.2
    refine Gives.loops inv (x := (⟨⟨entries,0⟩,0#usize⟩,.Sparse v)) ?_
      ⟨0#usize,rfl,Nat.zero_le _,⟨fun _ _ _ lt => absurd lt (Nat.not_lt_zero _),fun _ _ => rfl⟩⟩
    rintro ⟨it,now⟩ ⟨k,rfl,le,h⟩
    dsimp only at h ⊢
    unfold renumber_loop.body
    by_cases more : k.val < entries.val.length
    case neg =>
      simp only [numbered_end entries k more,bind_ok,uncurry]
      have full : k.val = entries.val.length := by omega
      exact Gives.ret (full ▸ h)
    obtain ⟨k',k_,next⟩ := numbered entries k more
    have at_ := List.getElem?_eq_getElem more
    simp only [next,bind_ok,uncurry,lift]
    generalize entries.val[k.val] = p at at_ ⊢
    have cast_ : (UScalar.cast .Usize p : Std.Usize).val = p.val := by simp
    have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice GlobalId) tail (UScalar.cast .Usize p) = ok (tail.val[p.val]?) := by
      rw [← cast_]; rfl
    rw [look]
    simp only [bind_ok,bind_tc_ok]
    cases is : tail.val[p.val]? with
    | none => exact Gives.ret ⟨k',rfl,by omega,by rw [k_]; exact h.skip at_ is⟩
    | some g =>
      obtain ⟨n,a2,b2,v2⟩ := Straight.plusSize row k (by scalar_tac)
      simp only [a2,b2,bind_ok]
      refine Gives.step fun s made => Gives.step fun new put => Gives.ret ⟨k',rfl,by omega,?_⟩
      rw [k_]
      exact h.next once each_ at_ is (by rw [named n (by omega) s made,v2]) (inserted now g s new put)

/-! ## The hashes -/

/-- The hashes of the string at an offset. -/
def HashOf (strings : Slice Std.U8) (sysv : Bool) (at_ : DynStringOffset) (h : DynamicSymbolHash) : Prop :=
  ∃ text : Slice Std.U8, text.val = strings.val.drop (UScalar.val (ty := .U32) at_) ∧ name_hash text sysv = ok h

theorem hashed (par : bald_par.Par) (strings : Slice Std.U8) (names : Slice DynStringOffset) (aliases : Slice CopyAlias) (sysv : Bool) :
    Gives (name_hashes par strings names aliases sysv) fun r => r.val.length = names.val.length + aliases.val.length ∧
      ∀ (i : Nat) at_ h, (names.val ++ aliases.val.map (·.«name»))[i]? = some at_ → r.val[i]? = some h → HashOf strings sysv at_ h := by
  unfold name_hashes
  simp only [bald_par.Par.iter,rayon.iter.ParallelIterator.copied.default,rayon.iter.ParallelIterator.map.default,by_ref,bind_ok,bind_tc_ok]
  refine Gives.step fun one ran1 => ?_
  obtain ⟨_,rfl⟩ := ParLaws.chained (fun _ => _) (fun _ => rfl) ran1
  intro r ran
  unfold rayon.iter.ParallelIterator.collect.default at ran
  obtain ⟨all,drove,made⟩ := bound ran
  obtain ⟨es,items_,each_⟩ := ParLaws.driven_map _ _ drove
  obtain ⟨x,y,left,right,join⟩ := ParLaws.driven_chain items_
  obtain ⟨u,from_,names_⟩ := ParLaws.driven_map _ _ right
  have a := ParLaws.driven (ParLaws.gives_copied DynStringOffset.Insts.CoreMarkerCopy (ParLaws.gives_iter par names)) left
  have b := ParLaws.driven (ParLaws.gives_iter par aliases) from_
  have names_ : bald_par.each (fun a : CopyAlias => ok a.«name») u.all = ok y.all := names_
  have pure_ := ParLaws.each_pure (fun a : CopyAlias => ok a.«name») (·.«name») u.all fun _ _ => rfl
  rw [pure_,b] at names_
  have names_ : aliases.val.map (·.«name») = y.all := by simpa using names_
  rw [join,a,← names_] at each_
  have is : r.val = all.all := ParLaws.vec_val made
  obtain ⟨many,each_⟩ := each_at each_
  refine ⟨by rw [is,many]; simp,fun i at_ h e got => ?_⟩
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp e
  rw [is] at got
  obtain ⟨lt',rfl⟩ := List.getElem?_eq_some_iff.mp got
  have one := each_ i lt lt'
  generalize (names.val ++ aliases.val.map (·.«name»))[i] = at_ at one ⊢
  generalize all.all[i] = h at one ⊢
  change (DynStringOffset.index at_ >>= fun n => core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) strings
    { start := n } >>= fun text => name_hash text sysv) = ok h at one
  obtain ⟨n,index_,one⟩ := bound one
  obtain ⟨text,cut,one⟩ := bound one
  refine ⟨text,?_,one⟩
  have n_ : n.val = UScalar.val (ty := .U32) at_ := by
    have : (UScalar.cast .Usize (show Std.U32 from at_) : Std.Usize) = n := by simpa [DynStringOffset.index,lift] using index_
    rw [← this]; simp
  unfold core.slice.index.Slice.index at cut
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at cut
  split at cut
  · have := show _ = text by simpa using cut
    rw [← this,← n_]; simp
  · simp at cut

theorem bucketed (par : bald_par.Par) (hashes : Slice DynamicSymbolHash) (nbucket : Std.U32) :
    Gives (buckets_of par hashes nbucket) fun r => r.val.length = hashes.val.length ∧ ∀ b ∈ r.val, b.val < nbucket.val := by
  unfold buckets_of
  simp only [bald_par.Par.iter,rayon.iter.ParallelIterator.map.default,by_ref,bind_ok,bind_tc_ok]
  intro r ran
  obtain ⟨many,each_⟩ := each_at (ParLaws.collect_map (ParLaws.gives_iter par hashes) _ _ ran)
  refine ⟨many,fun b mem => ?_⟩
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have one := each_ i (by omega) lt
  generalize r.val[i] = b at one ⊢
  change (hashes.val[i].gnu % nbucket) = ok b at one
  by_cases zero : nbucket.val = 0
  · change UScalar.rem hashes.val[i].gnu nbucket = ok b at one
    simp [UScalar.rem,zero] at one
  · obtain ⟨c,ran,is⟩ := Straight.result (UScalar.rem_spec hashes.val[i].gnu zero)
    rw [ran] at one
    obtain rfl : c = b := by simpa using one
    have : c.val = hashes.val[i].gnu.val % nbucket.val := by simpa using is
    rw [this]; exact Nat.mod_lt _ (by omega)

#print axioms aliases_numbered
#print axioms permuted
#print axioms aliases_moved
#print axioms renumbered
#print axioms hashed
#print axioms bucketed
end ExportRows
