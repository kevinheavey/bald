import PeQueueFirsts
import PeQueueLibrary
import PeQueuePlaces
import PeQueueNear

/-! Bald reads several large libraries together (`read_libraries`): every name gets its member from the first library that has it, and the members that were
asked for come into the queue in the order of the libraries. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
open bald_pe_extract_level.providers (Providers)
namespace PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member)
open PeLevelRust (saturates add_checked add_usize)

/-- An entry of a library's index. -/
abbrev Entry := Std.Usize × (Std.Usize × Std.U64)
/-- A library's slot and index. -/
abbrev Shelf := Std.Usize × bald_pe_library_index.LibraryIndex

/-- All entries of some libraries. -/
def shelved (l : List Shelf) : List Entry := l.flatMap fun x => x.2.entries.val

theorem shelved_append (a b : List Shelf) : shelved (a ++ b) = shelved a ++ shelved b := List.flatMap_append

/-- **`entries_of`** -/
theorem entries_ok {libraries : Slice Shelf} {lists : alloc.vec.Vec (Slice Entry)} {starts : alloc.vec.Vec Std.Usize} {total : Std.Usize}
    (h : entries_of libraries = ok (lists,starts,total)) : lists.val.map (·.val) = libraries.val.map (·.2.entries.val) ∧ starts.val.length = libraries.val.length ∧
      ∀ (k : Nat) (x : Std.Usize), starts.val[k]? = some x → x.val = min Std.Usize.max (shelved (libraries.val.take k)).length := by
  unfold entries_of at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  unfold entries_of_loop at h
  have whole : ForLoops.left (⟨libraries,0⟩ : core.slice.iter.Iter Shelf) = libraries.val := by simp [ForLoops.left]
  rw [← whole]
  refine ForLoops.over (rem := ForLoops.left)
    (inv := fun seen (x : alloc.vec.Vec (Slice Entry) × alloc.vec.Vec Std.Usize × Std.Usize) => x.1.val.map (·.val) = seen.map (·.2.entries.val) ∧ x.2.1.val.length = seen.length ∧
      x.2.2.val = min Std.Usize.max (shelved seen).length ∧
      ∀ (k : Nat) (y : Std.Usize), x.2.1.val[k]? = some y → y.val = min Std.Usize.max (shelved (seen.take k)).length)
    (post := fun x : alloc.vec.Vec (Slice Entry) × alloc.vec.Vec Std.Usize × Std.Usize => x.1.val.map (·.val) = (ForLoops.left (⟨libraries,0⟩ : core.slice.iter.Iter Shelf)).map (·.2.entries.val) ∧
      x.2.1.val.length = (ForLoops.left (⟨libraries,0⟩ : core.slice.iter.Iter Shelf)).length ∧
      ∀ (k : Nat) (y : Std.Usize), x.2.1.val[k]? = some y → y.val = min Std.Usize.max (shelved ((ForLoops.left (⟨libraries,0⟩ : core.slice.iter.Iter Shelf)).take k)).length)
    h ⟨by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity],by simp [shelved],by simp [alloc.vec.Vec.with_capacity]⟩ ?_
  rintro seen jt ⟨ls,ss,t⟩ r cut ⟨one,size,sum,all⟩ run
  dsimp only at one size sum all run
  unfold entries_of_loop.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads _ _ _ next
  cases o with
  | none => cases same run; exact ⟨next,fun x => ⟨x.1,x.2.1,x.2.2.2⟩⟩
  | some x =>
    obtain ⟨slot,library⟩ := x
    obtain ⟨s,index,run⟩ := bind_ok.mp run
    have index : s.val = library.entries.val := by
      simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFullSlice.index] at index
      cases same index; rfl
    obtain ⟨ls1,push1,run⟩ := bind_ok.mp run
    obtain ⟨ss1,push2,run⟩ := bind_ok.mp run
    obtain ⟨t1,add,run⟩ := bind_ok.mp run
    cases same add
    cases same run
    have push1 := PartialLoop.pushed _ push1
    have push2 := PartialLoop.pushed _ push2
    refine ⟨_,next,by rw [push1,List.map_append,one]; simp [index],by rw [push2]; simp [size],?_,fun k y get => ?_⟩
    · show (core.num.Usize.saturating_add _ _).val = _
      rw [saturates,sum,shelved_append,List.length_append,show (shelved [(slot,library)]).length = library.entries.val.length by simp [shelved],show (alloc.vec.Vec.len library.entries).val = library.entries.val.length by simp]
      omega
    · dsimp only at get
      rw [push2] at get
      by_cases lt : k < ss.val.length
      · rw [List.getElem?_append_left lt] at get
        rw [List.take_append_of_le_length (by omega)]
        exact all k y get
      · have : k = ss.val.length := by
          have := (List.getElem?_eq_some_iff.mp get).1
          simp at this; omega
        subst this
        simp only [List.getElem?_concat_length,Option.some.injEq] at get
        subst get
        rw [size,List.take_left]; exact sum

/-- The member of an entry of all libraries. -/
def memberAt (l : List Entry) (e : Nat) : Nat × Nat := ((l[e]?).map fun x => plainly x.2).getD (0,0)

variable {F : Type} {name_ : core.ops.function.Fn F (Std.Usize × Std.Usize) (Slice Std.U8)}

/-- The lookup of an entry's member. -/
theorem member_ok (wide : System.Platform.numBits = 64) {libraries : List Shelf} {lists : alloc.vec.Vec (Slice Entry)} {starts : alloc.vec.Vec Std.Usize}
    (lists_ : lists.val.map (·.val) = libraries.map (·.2.entries.val))
    (starts_ : ∀ (k : Nat) (x : Std.Usize), starts.val[k]? = some x → x.val = min Std.Usize.max (shelved (libraries.take k)).length) (small : (shelved libraries).length < 2^32)
    {e : Std.U32} {m : Std.Usize × Std.U64} (h : read_libraries.closure_2.Insts.CoreOpsFunctionFnTupleU32PairUsizeU64.call name_ (starts,lists) e = ok m) :
    plainly m = memberAt (shelved libraries) e.val := by
  unfold read_libraries.closure_2.Insts.CoreOpsFunctionFnTupleU32PairUsizeU64.call at h
  dsimp only at h
  obtain ⟨i,cut_,h⟩ := bind_ok.mp h
  obtain ⟨k,less,h⟩ := bind_ok.mp h
  obtain ⟨s,get1,h⟩ := bind_ok.mp h
  obtain ⟨n,cast,h⟩ := bind_ok.mp h
  obtain ⟨x,get2,h⟩ := bind_ok.mp h
  obtain ⟨j,minus,h⟩ := bind_ok.mp h
  obtain ⟨⟨id,m1⟩,get3,h⟩ := bind_ok.mp h
  cases same h
  have max_ : Std.Usize.max = 2^64-1 := by simp only [Std.Usize.max,Std.Usize.numBits,UScalarTy.numBits,wide]
  have n_ : n.val = e.val := by
    rw [← same cast,UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have : e.val < 2^32 := by simpa using e.hBounds
    simp only [UScalarTy.numBits,wide]; omega
  -- The library starts at the entry or before.
  have grows : ∀ (a b : Nat), a ≤ b → (shelved (libraries.take a)).length ≤ (shelved (libraries.take b)).length := fun a b le => by
    have : libraries.take a = (libraries.take b).take a := by rw [List.take_take,Nat.min_eq_left le]
    rw [this]
    conv => rhs; rw [← List.take_append_drop a (libraries.take b),shelved_append,List.length_append]
    exact Nat.le_add_right ..
  obtain ⟨early,_⟩ := PeRoundsRust.partition_ok (below := fun y : Std.Usize => decide (y.val ≤ e.val)) cut_ (fun y => by
      unfold read_libraries.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared10UsizeBool
        read_libraries.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared10UsizeBool.call_mut
      dsimp only
      refine bind_ok.mpr ⟨n,cast,?_⟩
      rw [← n_]; rfl) (by
      rw [deref_val,List.pairwise_iff_getElem]
      intro a b la lb lt on
      have := starts_ a _ (List.getElem?_eq_getElem la)
      have := starts_ b _ (List.getElem?_eq_getElem lb)
      have := grows a b (Nat.le_of_lt lt)
      simp only [decide_eq_true_eq] at on ⊢
      omega)
  have get1 := index_vec get1
  have get2 := index_vec get2
  have k_ : k.val + 1 = i.val := by
    by_cases zero : i.val = 0
    · exfalso
      first
      | have := UScalar.sub_equiv i 1#usize
        rw [less] at this
        have := this.1
        simp at this; omega
      | have k_ : k.val = 2^64-1 := by
          cases same less
          refine (UScalar.wrapping_sub_val_eq ..).trans ?_
          have : UScalar.size .Usize = 2^64 := PeLevelRust.size64 wide
          rw [zero,this]; rfl
        have := (List.getElem?_eq_some_iff.mp get2).1
        have := starts.property
        omega
    · first
      | have := UScalar.sub_equiv i 1#usize
        rw [less] at this
        have := this.2.1
        simp at this; omega
      | have := PeLevelRust.place_wraps less (by show 1 ≤ _; omega)
        have one : (1#usize : Std.Usize).val = 1 := rfl
        omega
  have x_ : x.val ≤ e.val := by
    have lt := (List.getElem?_eq_some_iff.mp get2).1
    have : x ∈ starts.deref.val.take i.val := by
      rw [deref_val]
      refine List.mem_of_getElem? (i := k.val) ?_
      rw [List.getElem?_take_of_lt (by omega)]; exact get2
    simpa using early x this
  have j_ : j.val = e.val - x.val := by
    rw [← n_]
    first
    | exact PeLevelRust.place_ok minus (by omega)
    | exact PeLevelRust.place_wraps minus (by omega)
  have start_ := starts_ _ _ get2
  -- Its place there.
  have here : ∃ slot library, libraries[k.val]? = some (slot,library) ∧ s.val = library.entries.val := by
    have := congrArg (·[k.val]?) lists_
    simp only [List.getElem?_map,get1,Option.map_some] at this
    obtain ⟨⟨slot,library⟩,is,e⟩ := Option.map_eq_some_iff.mp this.symm
    exact ⟨slot,library,is,e.symm⟩
  obtain ⟨slot,library,is,s_⟩ := here
  have get3 : library.entries.val[j.val]? = some (id,m) := by
    unfold Slice.index_usize at get3
    split at get3
    · simp at get3
    · rename_i y get; cases same get3; rw [← s_]; exact get
  have lt := (List.getElem?_eq_some_iff.mp get3).1
  have split_ : shelved libraries = shelved (libraries.take k.val) ++ (library.entries.val ++ shelved (libraries.drop (k.val+1))) := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp is
    conv => lhs; rw [← List.take_append_drop k.val libraries,List.drop_eq_getElem_cons lt,is,shelved_append]
    rfl
  have whole := congrArg List.length split_
  simp only [List.length_append] at whole
  have start_ : x.val = (shelved (libraries.take k.val)).length := by omega
  unfold memberAt
  rw [split_,List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show e.val - (shelved (libraries.take k.val)).length = j.val by omega,get3]
  rfl
#print axioms member_ok
#print axioms entries_ok

/-- **`first_entries`** -/
theorem first_entries_ok {par} {lists : Slice (Slice Entry)} {count : Std.Usize} {T : Type} {opf : core.ops.function.Fn T Std.Usize Bool} {opc : T} {O : Nat → Bool}
    (open_ : ∀ i b, opf.call opc i = ok b → b = O i.val) {first : alloc.vec.Vec Std.U32}
    (h : bald_pe_extract_fresh.first_entries opf par lists count opc = ok (some first)) :
    let ids := (lists.val.flatMap (·.val)).map (·.1.val)
    ids.length < 2^32 ∧ first.val.length = count.val ∧ (∀ i ∈ ids, i < count.val) ∧ (∀ i < count.val, entryAt first.val i = placeOf O ids i) ∧
      ∀ i < count.val, O i = true → ∀ k, ids.findIdx? (· = i) = some k → k < 2^32-1 := by
  unfold bald_pe_extract_fresh.first_entries at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨entries,ran,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · cases same h
  obtain ⟨bound,cast,h⟩ := bind_ok.mp h
  split at h
  · cases same h
  rename_i few
  obtain ⟨v,places,h⟩ := bind_ok.mp h
  cases same h
  have sum : entries.val = min Std.Usize.max (lists.val.flatMap (·.val)).length := by
    unfold bald_pe_extract_fresh.first_entries_loop at ran
    have whole : ForLoops.left (⟨lists,0⟩ : core.slice.iter.Iter (Slice Entry)) = lists.val := by simp [ForLoops.left]
    rw [← whole]
    refine ForLoops.over (rem := ForLoops.left) (inv := fun seen (x : Std.Usize) => x.val = min Std.Usize.max (seen.flatMap (·.val)).length)
      (post := fun x : Std.Usize => x.val = min Std.Usize.max ((ForLoops.left (⟨lists,0⟩ : core.slice.iter.Iter (Slice Entry))).flatMap (·.val)).length) ran (by simp) ?_
    rintro seen jt x r cut here run
    unfold bald_pe_extract_fresh.first_entries_loop.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads _ _ _ next
    cases o with
    | none => cases same run; exact ⟨next,fun x => x⟩
    | some l =>
      obtain ⟨t1,add,run⟩ := bind_ok.mp run
      cases same add
      cases same run
      refine ⟨l,next,?_⟩
      show (core.num.Usize.saturating_add _ _).val = _
      rw [saturates,here,List.flatMap_append,List.length_append,show ([l].flatMap (·.val)).length = l.val.length by simp,show (Slice.len l).val = l.val.length by simp]
      omega
  have := places_ok (N := fun x : Entry => x.1.val) (fun x i call => by
    obtain ⟨a,b⟩ := x
    rw [← same call]) open_ places
  refine ⟨?_,this⟩
  rw [List.length_map]
  have bound_ : bound.val ≤ 2^32-1 := by
    rw [← same cast,UScalar.cast_val_eq]
    exact Nat.mod_le ..
  have max_ : 2^32-1 ≤ Std.Usize.max := by
    simp only [Std.Usize.max,Std.Usize.numBits,UScalarTy.numBits]
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  have : entries.val < bound.val := by simpa using few
  omega

end PeQueueRust
