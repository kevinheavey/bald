import DefinedMarker

/-! The list of the markers such as `__start_x` that the link defined, and the numbers of the section names that they select. -/
open Aeneas Aeneas.Std Result bald_gc_start_stop
namespace DefinedMarker
open PartialLoop

/-- The table finds exactly the names of the list, under their places. -/
def Numbered (n : Names) : Prop :=
  ∀ (q : Slice Std.U8) (k : Std.U32), (n.index.entries.find? fun e => decide (q = e.1)).map Prod.snd = some k ↔ n.list.val[k.val]? = some q

private theorem alike (q x : Slice Std.U8) : (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq q x = ok (decide (q = x)) := by
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 q x = _
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,(List.map_injective_iff.mpr fun _ _ h => UScalar.eq_of_val_eq h).eq_iff]
  exact (Slice.eq_iff _ _).symm

private theorem compare (q x : Slice Std.U8) :
    (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)).partialEqInst.eq q x = ok (decide (q = x)) := alike q x

/-- A name gets the number of its place in the list, which stays the same later. -/
theorem add_exact (n : Names) (s : Slice Std.U8) (good : Numbered n) (few : n.list.val.length < 2^32) : Gives (Names.add n s) fun (k,n') =>
    Numbered n' ∧ n'.list.val[k.val]? = some s ∧ (∀ (i : Nat) q, n.list.val[i]? = some q → n'.list.val[i]? = some q) ∧
      n'.list.val.length ≤ n.list.val.length + 1 := by
  unfold Names.add
  simp only [lift,bind_ok]
  have wide : (UScalar.cast .U32 (alloc.vec.Vec.len n.list) : Std.U32).val = n.list.val.length := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using few)
  generalize (UScalar.cast .U32 (alloc.vec.Vec.len n.list) : Std.U32) = next at wide ⊢
  obtain ⟨e,put,found,number,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec
    (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) n.index s next (compare s)
  rw [found,bind_ok]
  change Gives (do
    let (number,back) ← e.or_insert next
    if number = next then do
      let v ← alloc.vec.Vec.push n.list s
      ok (number,({list := v,index := ⟨(back number).entries⟩} : Names))
    else ok (number,({list := n.list,index := ⟨(back number).entries⟩} : Names))) _
  rw [number,bind_ok]
  cases old : (n.index.entries.find? fun e => decide (s = e.1)).map Prod.snd with
  | some k =>
    have place := (good s k).mp old
    have low := (List.getElem?_eq_some_iff.mp place).choose
    rw [Option.getD_some]
    change Gives (if k = next then _ else ok (k,({list := n.list,index := ⟨(put k).entries⟩} : Names))) _
    rw [ite_eq_right (fun h => by rw [h,wide] at low; exact absurd low (lt_irrefl _))]
    refine .ret ⟨fun q j => ?_,place,fun _ _ h => h,Nat.le_succ _⟩
    dsimp only
    rw [after]
    by_cases same : q = s
    · subst same; rw [ite_eq_left rfl,← old]; exact good q j
    · rw [ite_eq_right same]; exact good q j
  | none =>
    rw [Option.getD_none]
    change Gives (if next = next then do
      let v ← alloc.vec.Vec.push n.list s
      ok (next,({list := v,index := ⟨(put next).entries⟩} : Names)) else _) _
    rw [ite_eq_left rfl]
    refine .step fun w ran => .ret ?_
    have list := pushed w ran
    refine ⟨fun q j => ?_,?_,fun i q h => ?_,by simp [list]⟩
    · dsimp only
      rw [after,list]
      by_cases same : q = s
      · subst same
        rw [ite_eq_left rfl,Option.some.injEq]
        constructor
        · rintro rfl; rw [wide]; simp
        · intro h
          by_cases low : j.val < n.list.val.length
          · rw [List.getElem?_append_left low] at h
            rw [(good q j).mpr h] at old; cases old
          · have := (List.getElem?_eq_some_iff.mp h).choose
            simp only [List.length_append,List.length_singleton] at this
            exact UScalar.eq_of_val_eq (by omega)
      · rw [ite_eq_right same,good]
        by_cases low : j.val < n.list.val.length
        · rw [List.getElem?_append_left low]
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt low)]
          refine iff_of_false (by simp) fun h => same ?_
          have := (List.getElem?_eq_some_iff.mp h).choose
          simp only [List.length_append,List.length_singleton] at this
          rw [show j.val = n.list.val.length by omega] at h
          simpa using h.symm
    · rw [list,wide]; simp
    · rw [list,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]; exact h

/-- The answer to a name is its number, if it is in the list. -/
theorem number_exact (n : Names) (good : Numbered n) (s : Slice Std.U8) :
    ∃ r, Names.Insts.Bald_gc_start_stopSelectionWanted.number n s = ok r ∧ ∀ k : Std.U32, r = some k ↔ (n.list.val.map bytes)[k.val]? = some (bytes s) := by
  refine ⟨(n.index.entries.find? fun e => decide (s = e.1)).map Prod.snd,?_,fun k => ?_⟩
  · unfold Names.Insts.Bald_gc_start_stopSelectionWanted.number
    rw [std.collections.hash.map.HashMap.get.spec (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) _ n.index s id (fun _ _ => rfl) (alike s),bind_ok]
    change core.option.Option.copied core.marker.CopyU32 ((n.index.entries.find? fun e => decide (s = e.1)).map Prod.snd) = _
    cases (n.index.entries.find? fun e => decide (s = e.1)) <;> rfl
  · rw [good,List.getElem?_map]
    have inj : Function.Injective bytes := fun a b h =>
      (Slice.eq_iff a b).mpr (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h)
    constructor
    · intro h; rw [h]; rfl
    · intro h
      obtain ⟨q,at_,same⟩ := Option.map_eq_some_iff.mp h
      rw [at_,inj same]

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The markers of `rows` among these globals, each with the number of its name. -/
def Listed (resolution : bald_resolve_types.Resolution (σ := σ)) (globals : List bald_input_types.GlobalId) (names : Names)
    (rows : List (bald_input_types.GlobalId × Std.U32)) : Prop :=
  (∀ gi k, (gi,k) ∈ rows → gi ∈ globals ∧ ∃ sec, Marks resolution gi sec ∧ (names.list.val.map bytes)[k.val]? = some sec) ∧
    ∀ gi ∈ globals, ∀ sec, Marks resolution gi sec → ∃ k, (gi,k) ∈ rows ∧ (names.list.val.map bytes)[k.val]? = some sec

/-- `defined_markers` lists each marker that the link defined with the number of the name that it selects, and nothing else. -/
theorem markers_exact (resolution : bald_resolve_types.Resolution (σ := σ)) (few : resolution.start_stop_defined.val.length < 2^32) :
    Gives (defined_markers false resolution) fun (markers,names) =>
      Numbered names ∧ Listed resolution resolution.start_stop_defined.val names markers.val := by
  unfold defined_markers
  refine .step fun start made => ?_
  have empty : start.list.val = [] ∧ start.index.entries = [] := by
    unfold Names.Insts.CoreDefaultDefault.default at made
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,bind_ok] at made
    rw [← ok_injective made]
    exact ⟨rfl,rfl⟩
  refine .step fun it iter => ?_
  have iter : it = ⟨alloc.vec.Vec.deref resolution.start_stop_defined,0⟩ := (ok_injective iter).symm
  refine .step fun out ran => .ret ?_
  revert ran
  subst iter
  refine Gives.loops (fun (x : core.slice.iter.Iter bald_input_types.GlobalId × Names × alloc.vec.Vec (bald_input_types.GlobalId × Std.U32)) => x.1.slice = alloc.vec.Vec.deref resolution.start_stop_defined ∧ Numbered x.2.1 ∧ x.2.1.list.val.length ≤ x.1.i ∧
      Listed resolution (resolution.start_stop_defined.val.take x.1.i) x.2.1 x.2.2.val)
    (post := fun y => Numbered ⟨y.1,y.2.1⟩ ∧ Listed resolution resolution.start_stop_defined.val ⟨y.1,y.2.1⟩ y.2.2.val) ?_ ?_ out
  · rintro ⟨it,names,markers⟩ ⟨slice,good,size,rows⟩
    dsimp only at slice good size rows
    simp only [defined_markers_loop.body]
    refine .step fun r next => ?_
    obtain ⟨slice',stop,more⟩ := next_element r next
    obtain ⟨o,it'⟩ := r
    dsimp only at slice' stop more
    cases o with
    | none =>
      have long := (stop rfl).1
      rw [slice] at long
      rw [List.take_of_length_le (by simpa [alloc.vec.Vec.deref] using long)] at rows
      exact .ret ⟨good,rows⟩
    | some gi =>
      obtain ⟨at_,step⟩ := more gi rfl
      rw [slice] at at_
      have at_ : resolution.start_stop_defined.val[it.i]? = some gi := by simpa [alloc.vec.Vec.deref] using at_
      have low := (List.getElem?_eq_some_iff.mp at_).choose
      have grown : resolution.start_stop_defined.val.take (it.i+1) = resolution.start_stop_defined.val.take it.i ++ [gi] := by
        rw [List.take_add_one,at_]; rfl
      refine .step fun found sec_ => ?_
      have exact_ := marker_exact resolution gi found sec_
      cases found with
      | none =>
        refine .ret ⟨slice'.trans slice,good,by dsimp only; omega,?_⟩
        dsimp only
        rw [step,grown]
        refine ⟨fun g k mem => ?_,fun g mem sec marks => ?_⟩
        · obtain ⟨inside,rest⟩ := rows.1 g k mem
          exact ⟨List.mem_append_left _ inside,rest⟩
        · rcases List.mem_append.mp mem with mem | mem
          · exact rows.2 g mem sec marks
          · obtain rfl := List.mem_singleton.mp mem
            exact nomatch (exact_ sec).mpr marks
      | some s =>
        refine .step fun numbered added => ?_
        obtain ⟨good',here,keeps,size'⟩ := add_exact names s good (by omega) numbered added
        obtain ⟨k,names'⟩ := numbered
        dsimp only at good' here keeps size'
        refine .step fun markers' ran => .ret ?_
        have marked : Marks resolution gi (bytes s) := (exact_ _).mp rfl
        have named : (names'.list.val.map bytes)[k.val]? = some (bytes s) := by rw [List.getElem?_map,here]; rfl
        have stays {j : Std.U32} {sec} (h : (names.list.val.map bytes)[j.val]? = some sec) : (names'.list.val.map bytes)[j.val]? = some sec := by
          rw [List.getElem?_map] at h ⊢
          obtain ⟨q,at_,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [keeps _ q at_]; rfl
        refine ⟨slice'.trans slice,good',by dsimp only; omega,?_⟩
        dsimp only
        rw [step,grown,pushed markers' ran]
        refine ⟨fun g j mem => ?_,fun g mem sec marks => ?_⟩
        · rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨inside,sec,marks,at_⟩ := rows.1 g j mem
            exact ⟨List.mem_append_left _ inside,sec,marks,stays at_⟩
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
            exact ⟨by simp,_,marked,named⟩
        · rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨j,here,at_⟩ := rows.2 g mem sec marks
            exact ⟨j,List.mem_append_left _ here,stays at_⟩
          · obtain rfl := List.mem_singleton.mp mem
            have same : bytes s = sec := Option.some.inj ((exact_ sec).mpr marks)
            exact ⟨k,by simp,by rw [← same]; exact named⟩
  · refine ⟨rfl,fun q k => ?_,by rw [empty.1]; exact Nat.zero_le _,?_⟩
    · rw [empty.1,empty.2]; simp
    · exact ⟨fun _ _ mem => absurd mem (by simp [alloc.vec.Vec.new]),fun _ mem => absurd mem (by simp)⟩

#print axioms add_exact
#print axioms number_exact
#print axioms markers_exact
end DefinedMarker
