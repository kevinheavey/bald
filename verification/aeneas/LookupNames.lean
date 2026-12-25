import SymbolNames

/-! Symbols that only take part in the lookup (`insert_participating`). They go between two rows of the table, with their names at the end of `.dynstr`
and their hashes, and all symbols are numbered again. Assumed: `splice` with an empty range inserts the items there. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_layout_dyn_info
open bald_layout_types (DynsymMap DynStringOffset DynamicSymbolHash)
open bald_input_types (GlobalId DynamicSymbolId)
open PartialLoop (Gives)
open SymbolNames (at_ closed rowAt symbol Base inserted added split)
namespace LookupNames
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Each symbol has its row. -/
theorem numbered (map : DynsymMap) (order : Slice GlobalId) (small : order.val.length + 1 < 2^32) :
    Gives (dynsym.number_rows map order) fun map' => order.val.Nodup → ∀ (i : Nat) (g : GlobalId), order.val[i]? = some g → ∃ d, rowAt map' g = some d ∧ symbol d = i+1 := by
  unfold dynsym.number_rows
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,bind_tc_ok]
  unfold dynsym.number_rows_loop
  refine Gives.loops (fun q => ∃ (n : Nat) (m : Std.Usize), q.1 = ⟨⟨order,n⟩,m⟩ ∧ m.val = n ∧ n ≤ order.val.length ∧
      (order.val.Nodup → ∀ (i : Nat) (g : GlobalId), i < n → order.val[i]? = some g → ∃ d, rowAt q.2 g = some d ∧ symbol d = i+1)) ?_
    ⟨0,0#usize,rfl,rfl,Nat.zero_le _,fun _ i g lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨it,now⟩ ⟨n,m,rfl,m_,le,was⟩
  dsimp only at was ⊢
  unfold dynsym.number_rows_loop.body
  cases rest : order.val.drop n with
  | nil =>
    have := LoopRounds.noItem order n rest
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,this,bind_ok,uncurry]
    have all_ : n = order.val.length := Nat.le_antisymm le (List.drop_eq_nil_iff.mp rest)
    exact Gives.ret fun once i g is => was once i g (by rw [all_]; exact (List.getElem?_eq_some_iff.mp is).1) is
  | cons g gs =>
    have := LoopRounds.item order n g gs rest
    have wide := order.property
    have here : order.val[n]? = some g := by
      have first : (order.val.drop n)[0]? = some g := by rw [rest]; rfl
      rw [List.getElem?_drop] at first; exact first
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨m',a0,b0,v0⟩ := Straight.plusSize m 1#usize (by simp; omega)
    have m32 : (UScalar.cast .U32 m : Std.U32).val = n := by
      rw [UScalar.cast_val_eq,m_]; exact Nat.mod_eq_of_lt (show n < 2^32 by omega)
    obtain ⟨row,a1,b1,v1⟩ := Straight.plus32 (UScalar.cast .U32 m) 1#u32 (by rw [m32]; scalar_tac)
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,this,a0,b0,a1,b1,lift,bind_ok,uncurry,
      bald_input_types.DynamicSymbolId.from_u32]
    refine Gives.step fun map' put => Gives.ret ?_
    have put := inserted _ _ _ map' put
    refine ⟨n+1,m',rfl,by rw [v0,m_]; rfl,lt,fun once i g' small is => ?_⟩
    by_cases old : i < n
    · have ne : g' ≠ g := by
        rintro rfl
        have a := List.getElem?_eq_some_iff.mp is
        have b := List.getElem?_eq_some_iff.mp here
        have := (List.Nodup.getElem_inj_iff once (hi := a.1) (hj := b.1)).mp (a.2.trans b.2.symm)
        omega
      rw [put.2 g' ne]; exact was once i g' old is
    · obtain rfl : i = n := by omega
      obtain rfl : g = g' := by rw [here] at is; simpa using is
      exact ⟨row,put.1,by show row.val = _; rw [v1,m32]; rfl⟩

/-- The names, offsets and hashes of some symbols whose names went to the end of `old`. -/
structure Joined (globals : Slice bald_resolve_types.Global) (style : bald_args_elf.HashStyle) (hashed : Bool) (old : List Std.U8) (order : List GlobalId)
    (texts : List (List Std.U8)) (table : List Std.U8) (offsets : List DynStringOffset) (hashes : List DynamicSymbolHash) : Prop where
  count : texts.length = order.length
  names : ∀ (i : Nat) (g : GlobalId) text, order[i]? = some g → texts[i]? = some text → Base (σ := σ) globals g text
  table_ : table = old ++ texts.flatMap closed
  places : offsets.length = texts.length ∧ ∀ (i : Nat) o, offsets[i]? = some o → (old ++ (texts.take i).flatMap closed).length < 2^32 →
    at_ o = (old ++ (texts.take i).flatMap closed).length
  hashes_ : if hashed then hashes.length = texts.length ∧ ∀ (i : Nat) text (h : DynamicSymbolHash), texts[i]? = some text → hashes[i]? = some h →
      ∃ label : Slice Std.U8, label.val = text ∧ bald_layout_dyn_common.dynamic_symbol_hashes (σ := σ) label style = ok (h.elf,h.gnu)
    else hashes = []

private theorem last_ {α : Type} {l : List α} {x y : α} {i : Nat} (no : ¬ i < l.length) (is : (l ++ [x])[i]? = some y) : i = l.length ∧ x = y := by
  have le := (List.getElem?_eq_some_iff.mp is).1
  simp only [List.length_append,List.length_singleton] at le
  obtain rfl : i = l.length := by omega
  exact ⟨rfl,by simpa using is⟩

theorem one_more {globals : Slice bald_resolve_types.Global} {style : bald_args_elf.HashStyle} {hashed : Bool} {old table : List Std.U8} {order : List GlobalId}
    {texts : List (List Std.U8)} {offsets : List DynStringOffset} {hashes : List DynamicSymbolHash}
    (was : Joined (σ := σ) globals style hashed old order texts table offsets hashes) {g : GlobalId} {label : Slice Std.U8} (base : Base (σ := σ) globals g label.val)
    {o : DynStringOffset} (o_ : table.length < 2^32 → at_ o = table.length) {more : List DynamicSymbolHash}
    (more_ : if hashed then ∃ h, more = [h] ∧ bald_layout_dyn_common.dynamic_symbol_hashes (σ := σ) label style = ok (h.elf,h.gnu) else more = []) :
    Joined (σ := σ) globals style hashed old (order ++ [g]) (texts ++ [label.val]) (table ++ closed label.val) (offsets ++ [o]) (hashes ++ more) := by
  obtain ⟨count,names,tab,⟨long,places⟩,hs⟩ := was
  constructor
  · simp [count]
  · intro i g' text' a b
    by_cases lt : i < order.length
    · rw [List.getElem?_append_left lt] at a
      rw [List.getElem?_append_left (by omega)] at b
      exact names i g' text' a b
    · obtain ⟨-,rfl⟩ := last_ lt a
      obtain ⟨-,rfl⟩ := last_ (by omega) b
      exact base
  · rw [tab]; simp
  · refine ⟨by simp [long],fun i o' is => ?_⟩
    by_cases lt : i < offsets.length
    · rw [List.getElem?_append_left lt] at is
      rw [List.take_append_of_le_length (by omega)]
      exact places i o' is
    · obtain ⟨rfl,rfl⟩ := last_ lt is
      rw [long,List.take_left' rfl,← tab]; exact o_
  · cases hashed with
    | false => simp only [Bool.false_eq_true,ite_false] at hs more_ ⊢; rw [hs,more_]; rfl
    | true =>
      simp only [ite_true] at hs more_ ⊢
      obtain ⟨h,rfl,ran⟩ := more_
      refine ⟨by simp [hs.1],fun i text h' a b => ?_⟩
      by_cases lt : i < texts.length
      · rw [List.getElem?_append_left lt] at a
        rw [List.getElem?_append_left (by omega)] at b
        exact hs.2 i text h' a b
      · obtain ⟨-,rfl⟩ := last_ lt a
        obtain ⟨-,rfl⟩ := last_ (by omega) b
        exact ⟨label,rfl,ran⟩

/-- The items stand before what was at `k`. -/
def spliced {α : Type} (l : List α) (k : Nat) (items : List α) : List α := l.take k ++ items ++ l.drop k

theorem put_in {α : Type} (inst : core.marker.Copy α) (v : alloc.vec.Vec α) (k : Std.Usize) (items : Slice α) :
    Gives (dynsym.insert_all inst v k items) fun w => k.val ≤ v.val.length ∧ w.val = spliced v.val k.val items.val := by
  unfold dynsym.insert_all
  split
  · rename_i h
    exact Gives.ret ⟨h.1,by simp [spliced]⟩
  · intro w ran; simp at ran

/-- The loop over the new symbols. -/
theorem joined (globals : Slice bald_resolve_types.Global) (style : bald_args_elf.HashStyle) (cache : Option (alloc.vec.Vec DynamicSymbolHash))
    (table : alloc.vec.Vec Std.U8) (order : Slice GlobalId) (offsets : alloc.vec.Vec DynStringOffset) (hashes : alloc.vec.Vec DynamicSymbolHash)
    (none_ : offsets.val = [] ∧ hashes.val = []) :
    Gives (dynsym.insert_participating_loop (σ := σ) ⟨order,0⟩ cache table globals style offsets hashes) fun r =>
      ∃ texts, Joined (σ := σ) globals style cache.isSome table.val order.val texts r.1.val r.2.1.val r.2.2.val := by
  unfold dynsym.insert_participating_loop
  refine Gives.loops (fun q => ∃ (n : Nat) (texts : List (List Std.U8)), q.1 = ⟨order,n⟩ ∧ n ≤ order.val.length ∧
      Joined (σ := σ) globals style cache.isSome table.val (order.val.take n) texts q.2.1.val q.2.2.1.val q.2.2.2.val) ?_
    ⟨0,[],rfl,Nat.zero_le _,by
      refine ⟨rfl,by simp,by simp,⟨by simp [none_.1],by simp [none_.1]⟩,?_⟩
      cases cache <;> simp [none_.2]⟩
  rintro ⟨it,now,offs,hs⟩ ⟨n,texts,rfl,le,was⟩
  dsimp only at was ⊢
  unfold dynsym.insert_participating_loop.body
  cases rest : order.val.drop n with
  | nil =>
    have := LoopRounds.noItem order n rest
    simp only [this,bind_ok,uncurry]
    have all_ : n = order.val.length := Nat.le_antisymm le (List.drop_eq_nil_iff.mp rest)
    refine Gives.ret ⟨texts,?_⟩
    rw [all_,List.take_length] at was; exact was
  | cons g gs =>
    have := LoopRounds.item order n g gs rest
    have here : order.val[n]? = some g := by
      have first : (order.val.drop n)[0]? = some g := by rw [rest]; rfl
      rw [List.getElem?_drop] at first; exact first
    have lt := (List.getElem?_eq_some_iff.mp here).1
    simp only [this,bind_ok,uncurry]
    refine Gives.step fun i index => ?_
    have i_ : i.val = UScalar.val (ty := .U32) g := by
      obtain ⟨j,run,is⟩ := SymbolNames.global_index g
      rw [index] at run
      obtain rfl : i = j := by simpa using run
      exact is
    refine Gives.step fun global got => Gives.step fun whole name_ => Gives.step fun parts cut => ?_
    have parts_ := split whole parts cut
    refine Gives.step fun placed ran => ?_
    have placed_ := added _ _ placed ran
    refine Gives.step fun offsets' pushed => ?_
    have offsets_ := PartialLoop.pushed _ pushed
    have got_ : globals.val[UScalar.val (ty := .U32) g]? = some global := by
      rw [← i_]
      simp only [Slice.index_usize] at got
      split at got
      · simp at got
      · rename_i y eq
        obtain rfl : y = global := by simpa using got
        simpa using eq
    have base : Base (σ := σ) globals g parts.1.val := ⟨global,whole,got_,name_,parts_⟩
    have taken : order.val.take (n+1) = order.val.take n ++ [g] := by rw [List.take_add_one,here]; rfl
    cases cache with
    | none =>
      simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false]
      refine Gives.ret ⟨n+1,texts ++ [parts.1.val],rfl,lt,?_⟩
      have := one_more was base placed_.1 (more := []) (by simp)
      dsimp only
      rw [taken,placed_.2,offsets_]
      simpa using this
    | some c =>
      simp only [core.option.Option.is_some,Option.isSome_some,ite_true]
      refine Gives.step fun pair hashed_ => Gives.step fun h made => Gives.step fun hs' pushed' => Gives.ret ?_
      have hs_ := PartialLoop.pushed _ pushed'
      obtain rfl : (⟨pair.1,pair.2⟩ : DynamicSymbolHash) = h := by
        simpa [core.convert.IntoFrom.into,DynamicSymbolHash.Insts.CoreConvertFromPairU32U32.from,uncurry] using made
      refine ⟨n+1,texts ++ [parts.1.val],rfl,lt,?_⟩
      have := one_more was base placed_.1 (more := [⟨pair.1,pair.2⟩]) (by simp only [Option.isSome_some,ite_true]; exact ⟨_,rfl,hashed_⟩)
      dsimp only
      rw [taken,placed_.2,offsets_,hs_]
      exact this

/-- `insert_participating` puts the symbols, their names and their hashes at the same rows, and gives every symbol its new row. -/
theorem inserted_names (old : dynsym.BuiltSymbols) (globals : Slice bald_resolve_types.Global) (order : Slice GlobalId) (k : Std.Usize) (style : bald_args_elf.HashStyle)
    (small : old.dynsyms.val.length + order.val.length + 1 < 2^32) :
    Gives (dynsym.insert_participating (σ := σ) old globals order k style) fun now =>
      (order.val = [] → now = old) ∧ (order.val ≠ [] → ∃ texts offsets hashes,
        Joined (σ := σ) globals style old.hashes.isSome old.dynstr.val order.val texts now.dynstr.val offsets hashes ∧
        k.val ≤ old.dynsyms.val.length ∧ now.dynsyms.val = spliced old.dynsyms.val k.val order.val ∧
        now.name_offsets.val = spliced old.name_offsets.val k.val offsets ∧
        now.hashes.map (·.val) = old.hashes.map (fun h => spliced h.val k.val hashes) ∧
        (now.dynsyms.val.Nodup → ∀ (i : Nat) (g : GlobalId), now.dynsyms.val[i]? = some g → ∃ d, rowAt now.map g = some d ∧ symbol d = i+1)) := by
  unfold dynsym.insert_participating
  refine Gives.step fun b empty => ?_
  have empty : b = true ↔ order.val = [] := by
    have : b = decide (order.val.length = 0) := by simpa [core.slice.Slice.is_empty,Slice.length] using empty.symm
    rw [this]; simp
  by_cases none_ : b = true
  · simp only [none_,ite_true]
    exact Gives.ret ⟨fun _ => rfl,fun no => absurd (empty.mp none_) no⟩
  have some_ := mt empty.mpr none_
  simp only [none_,Bool.false_eq_true,ite_false]
  refine Gives.step fun i1 _ => Gives.step fun it start => ?_
  obtain rfl : (⟨order,0⟩ : core.slice.iter.Iter GlobalId) = it := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using start
  refine Gives.step fun r ran => ?_
  obtain ⟨texts,made⟩ := joined globals style old.hashes old.dynstr order _ _ ⟨by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity]⟩ r ran
  obtain ⟨table,offsets,hashes⟩ := r
  dsimp only at made ⊢
  refine Gives.step fun v1 a1 => ?_
  obtain ⟨le,v1_⟩ := put_in _ _ _ _ v1 a1
  refine Gives.step fun v2 a2 => ?_
  obtain ⟨-,v2_⟩ := put_in _ _ _ _ v2 a2
  refine Gives.step fun dm _ => Gives.step fun both cached => ?_
  obtain ⟨o,dm1⟩ := both
  have o_ : o.map (·.val) = old.hashes.map (fun h => spliced h.val k.val hashes.val) := by
    cases c : old.hashes with
    | none =>
      rw [c] at cached
      obtain ⟨_,_,cached⟩ := PartialLoop.bound cached
      simp only [ok.injEq,Prod.mk.injEq] at cached
      rw [← cached.1]; rfl
    | some c' =>
      rw [c] at cached
      obtain ⟨v,a3,cached⟩ := PartialLoop.bound cached
      obtain ⟨_,_,cached⟩ := PartialLoop.bound cached
      simp only [ok.injEq,Prod.mk.injEq] at cached
      rw [← cached.1]
      have := (put_in _ _ _ _ v a3).2
      simp only [Option.map_some]
      rw [this]; congr 2
      exact Slice.from_val _ _
  have rows : v1.deref.val = v1.val := Slice.from_val _ _
  refine Gives.step fun dm2 numbers => Gives.ret ⟨fun no => absurd no some_,fun _ => ?_⟩
  have numbers := numbered _ _ (by rw [rows,v1_]; simp [spliced]; omega) dm2 numbers
  rw [rows] at numbers
  refine ⟨texts,offsets.val,hashes.val,made,le,v1_,?_,o_,numbers⟩
  rw [v2_]; congr 1
  exact Slice.from_val _ _

#print axioms joined
#print axioms inserted_names
#print axioms numbered
#print axioms one_more
end LookupNames
