import LayoutDynInfo
import LoopRounds
import PartialLoop
import NameText

/-! The names of the dynamic symbols in `.dynstr`, for a link with few symbols (`name_symbols`). Each symbol gets the next row, and its name without
a version goes to the end of the table. The table only grows, so every name stays where its offset says.
The offsets have 32 bits, so the table has to stay below 4 GiB. `build_small` checks that first. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_layout_dyn_info
open bald_layout_types (DynsymMap DynStringOffset)
open bald_input_types (GlobalId DynamicSymbolId)
open PartialLoop (Gives)
namespace SymbolNames
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev at_ (o : DynStringOffset) : Nat := UScalar.val (ty := .U32) o

/-- The bytes that a name takes in the table. -/
def closed (text : List Std.U8) : List Std.U8 := text ++ [0#u8]

/-- A name goes to the end of the table. -/
theorem added (table : alloc.vec.Vec Std.U8) (text : Slice Std.U8) :
    Gives (dynsym.append_name table text) fun r => (table.val.length < 2^32 → at_ r.1 = table.val.length) ∧ r.2.val = table.val ++ closed text.val := by
  unfold dynsym.append_name
  refine Gives.step fun o placed => Gives.step fun t1 copied => Gives.step fun t2 pushed => Gives.ret ?_
  have o_ : table.val.length < 2^32 → at_ o = table.val.length := by
    intro small
    unfold DynStringOffset.from_usize_unchecked at placed
    have placed : UScalar.cast .U32 table.len = o := by
      first
      | simpa [lift] using placed
      | simp only [lift,bind_ok,bind_tc_ok] at placed
        obtain ⟨_,_,placed⟩ := PartialLoop.bound placed
        simpa using placed
    subst placed
    show (UScalar.cast .U32 table.len : Std.U32).val = _
    rw [UScalar.cast_val_eq]
    have len : table.len.val = table.val.length := by simp
    exact (Nat.mod_eq_of_lt (show table.len.val < 2^32 by omega)).trans len
  have one : t1.val = table.val ++ text.val := by
    have fits : table.val.length+text.val.length ≤ Std.Usize.max := by
      by_contra no
      simp [alloc.vec.Vec.extend_from_slice,show ¬ (table.val.length+text.val.length ≤ Std.Usize.max) from no] at copied
    obtain ⟨t,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 table text (fun _ _ => rfl) fits)
    rw [copied] at run
    obtain rfl : t1 = t := by simpa using run
    exact is
  have two : t2.val = t1.val ++ [0#u8] := PartialLoop.pushed _ pushed
  exact ⟨o_,by rw [two,one,closed,List.append_assoc]⟩

/-- What the search for the first `@` returns. -/
def First (text : List Std.U8) (o : Option Std.Usize) : Prop :=
  o = none ∧ text.length ≤ text.findIdx (fun x => decide (x = 64#u8)) ∨ ∃ k, o = some k ∧ k.val = text.findIdx (fun x => decide (x = 64#u8)) ∧ k.val < text.length

/-- The marker is the first `@`, whichever search finds it. -/
theorem marker (text : Slice Std.U8) : Gives (bald_layout_dyn_common.version_marker text) (First text.val) := by
  have run := core.slice.iter.IteratorSliceIter.position_eq bald_layout_dyn_common.version_marker.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ()
    (fun x => decide (x = 64#u8)) (fun x => rfl) text
  have walk : Gives (core.slice.iter.IteratorSliceIter.position bald_layout_dyn_common.version_marker.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ⟨text,0⟩ ())
      fun r => First text.val r.1 := by
    rw [show core.slice.iter.IteratorSliceIter.position _ _ _ = _ from run]
    split
    · rename_i h; exact Gives.ret (.inr ⟨_,rfl,rfl,h⟩)
    · rename_i h; exact Gives.ret (.inl ⟨rfl,Nat.le_of_not_lt h⟩)
  have search : Gives (bald_byte_search.find 64#u8 text) (First text.val) := by
    have same : (fun x : Std.U8 => x == 64#u8) = fun x => decide (x = 64#u8) := by
      funext x; rw [Bool.eq_iff_iff]; simp
    unfold bald_byte_search.find
    simp only [same]
    refine Gives.ret ?_
    split
    · rename_i h; exact .inr ⟨_,rfl,rfl,h⟩
    · rename_i h; exact .inl ⟨rfl,Nat.le_of_not_lt h⟩
  unfold bald_layout_dyn_common.version_marker
  simp only [core.slice.Slice.iter,bind_ok,bind_tc_ok]
  split
  · exact Gives.step fun r ran => Gives.ret (walk r ran)
  · refine Gives.step fun _ _ => Gives.step fun b _ => ?_
    split
    · exact Gives.step fun r ran => Gives.ret (walk r ran)
    · exact search

/-- The base of a name ends before its first `@`. -/
theorem split (text : Slice Std.U8) : Gives (bald_layout_dyn_common.split_symver text) fun r => r.1.val = text.val.takeWhile (· ≠ 64#u8) := by
  have front : text.val.takeWhile (· ≠ 64#u8) = text.val.take (text.val.findIdx fun x => decide (x = 64#u8)) := by
    rw [List.takeWhile_eq_take_findIdx_not]
    simp only [ne_eq,decide_not,Bool.not_not]
  unfold bald_layout_dyn_common.split_symver
  refine Gives.step fun o ran => ?_
  have is := marker text o ran
  rcases is with ⟨rfl,none_⟩ | ⟨k,rfl,k_,lt⟩
  · exact Gives.ret (by rw [front,List.take_of_length_le none_])
  · refine Gives.step fun base cut => ?_
    have base_ : base.val = text.val.takeWhile (· ≠ 64#u8) := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
      split at cut
      · simp only [Result.ok.injEq] at cut
        rw [← cut,front,← k_]; simp [List.slice]
      · simp at cut
    refine Gives.step fun i _ => Gives.step fun rest _ => Gives.step fun o1 _ => ?_
    cases o1 with
    | none => exact Gives.ret base_
    | some p =>
      obtain ⟨x,ver⟩ := p
      change Gives (match x with | 64#uscalar => ok (base,some (ver,true)) | _ => ok (base,some (rest,false))) _
      split <;> exact Gives.ret base_

/-- The row of a global. -/
def rowAt (m : DynsymMap) (g : GlobalId) : Option DynamicSymbolId := match m with
  | .Sparse m => (m.entries.find? (fun e => decide (e.1 = g))).map (·.2)
  | .Dense v => v.val[UScalar.val (ty := .U32) g]?

private theorem global_index (g : GlobalId) : ∃ i, GlobalId.index g = ok i ∧ i.val = UScalar.val (ty := .U32) g := by
  refine ⟨_,rfl,?_⟩
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (UScalar.hBounds (ty := .U32) g) (by scalar_tac))

theorem inserted (m : DynsymMap) (g : GlobalId) (d : DynamicSymbolId) :
    Gives (DynsymMap.insert m g d) fun m' => rowAt m' g = some d ∧ ∀ g', g' ≠ g → rowAt m' g' = rowAt m g' := by
  unfold DynsymMap.insert
  cases m with
  | Sparse m =>
    simp only [std.collections.hash.map.HashMap.insert]
    refine Gives.step fun ⟨old,m'⟩ ran => Gives.ret ?_
    obtain ⟨_,_,ran⟩ := PartialLoop.bound ran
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

abbrev symbol (d : DynamicSymbolId) : Nat := UScalar.val (ty := .U32) d

/-- The name of a global as resolution has it, without a version. -/
def Base (globals : Slice bald_resolve_types.Global) (g : GlobalId) (text : List Std.U8) : Prop :=
  ∃ global whole, globals.val[UScalar.val (ty := .U32) g]? = some global ∧ bald_resolve_types.Global.name (σ := σ) global = ok whole ∧
    text = whole.val.takeWhile (· ≠ 64#u8)

/-- The symbols that have their names after some turns. -/
structure Named_ (globals : Slice bald_resolve_types.Global) (old now : dynsym.BuiltSymbols) (order : List GlobalId) (texts : List (List Std.U8)) : Prop where
  count : texts.length = order.length
  names : ∀ (i : Nat) (g : GlobalId) text, order[i]? = some g → texts[i]? = some text → Base (σ := σ) globals g text
  table : now.dynstr.val = old.dynstr.val ++ texts.flatMap closed
  offsets : ∃ more : List DynStringOffset, now.name_offsets.val = old.name_offsets.val ++ more ∧ more.length = texts.length ∧
    ∀ (i : Nat) o, more[i]? = some o → (old.dynstr.val ++ (texts.take i).flatMap closed).length < 2^32 →
      at_ o = (old.dynstr.val ++ (texts.take i).flatMap closed).length
  rows : order.Nodup → ∀ (i : Nat) (g : GlobalId), order[i]? = some g → ∃ d, rowAt now.map g = some d ∧ symbol d = i+1
  others : ∀ g, g ∉ order → rowAt now.map g = rowAt old.map g
  same : now.dynsyms = old.dynsyms ∧ now.hashes = old.hashes

/-- One more symbol. -/
theorem one_more {globals : Slice bald_resolve_types.Global} {old now : dynsym.BuiltSymbols} {before : List GlobalId} {texts : List (List Std.U8)}
    (was : Named_ (σ := σ) globals old now before texts) {g : GlobalId} {text : List Std.U8} (base : Base (σ := σ) globals g text) {d : DynamicSymbolId} (d_ : symbol d = before.length+1)
    {map : DynsymMap} (put : rowAt map g = some d ∧ ∀ g', g' ≠ g → rowAt map g' = rowAt now.map g') {o : DynStringOffset} {table : alloc.vec.Vec Std.U8}
    (o_ : now.dynstr.val.length < 2^32 → at_ o = now.dynstr.val.length) (table_ : table.val = now.dynstr.val ++ closed text) {offsets : alloc.vec.Vec DynStringOffset}
    (offsets_ : offsets.val = now.name_offsets.val ++ [o]) :
    Named_ (σ := σ) globals old { now with map, dynstr := table, name_offsets := offsets } (before ++ [g]) (texts ++ [text]) := by
  obtain ⟨count,names,tab,⟨more,more_,long,places⟩,rows,others,same⟩ := was
  constructor
  · simp [count]
  · intro i g' text' a b
    by_cases lt : i < before.length
    · rw [List.getElem?_append_left lt] at a
      rw [List.getElem?_append_left (by omega)] at b
      exact names i g' text' a b
    · have le := (List.getElem?_eq_some_iff.mp a).1
      simp only [List.length_append,List.length_singleton] at le
      obtain rfl : i = before.length := by omega
      obtain rfl : g = g' := by simpa using a
      obtain rfl : text = text' := by rw [← count] at b; simpa using b
      exact base
  · dsimp only; rw [table_,tab]; simp
  · refine ⟨more ++ [o],by dsimp only; rw [offsets_,more_,List.append_assoc],by simp [long],fun i o' is => ?_⟩
    by_cases lt : i < more.length
    · rw [List.getElem?_append_left lt] at is
      rw [List.take_append_of_le_length (by omega)]
      exact places i o' is
    · have le := (List.getElem?_eq_some_iff.mp is).1
      simp only [List.length_append,List.length_singleton] at le
      obtain rfl : i = more.length := by omega
      obtain rfl : o = o' := by simpa using is
      rw [long,List.take_left' rfl,← tab]; exact o_
  · intro once i g' is
    obtain ⟨once,_,apart⟩ := List.nodup_append.mp once
    by_cases lt : i < before.length
    · rw [List.getElem?_append_left lt] at is
      have ne : g' ≠ g := apart g' (List.mem_of_getElem? is) g (by simp)
      dsimp only
      rw [put.2 g' ne]; exact rows once i g' is
    · have le := (List.getElem?_eq_some_iff.mp is).1
      simp only [List.length_append,List.length_singleton] at le
      obtain rfl : i = before.length := by omega
      obtain rfl : g = g' := by simpa using is
      exact ⟨d,put.1,d_⟩
  · intro g' out
    simp only [List.mem_append,List.mem_singleton,not_or] at out
    dsimp only
    rw [put.2 g' out.2]; exact others g' out.1
  · exact same

/-- `name_symbols` gives every symbol its row and its name. -/
theorem symbols_named (old : dynsym.BuiltSymbols) (globals : Slice bald_resolve_types.Global) (order : Slice GlobalId) (small : order.val.length + 1 < 2^32) :
    Gives (dynsym.name_symbols (σ := σ) old globals order) fun now => ∃ texts, Named_ (σ := σ) globals old now order.val texts := by
  unfold dynsym.name_symbols
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,bind_tc_ok]
  unfold dynsym.name_symbols_loop
  refine Gives.loops (fun q => ∃ (n : Nat) (m : Std.Usize) (texts : List (List Std.U8)), q.1 = ⟨⟨order,n⟩,m⟩ ∧ m.val = n ∧ n ≤ order.val.length ∧
      Named_ (σ := σ) globals old q.2 (order.val.take n) texts) ?_
    ⟨0,0#usize,[],rfl,rfl,Nat.zero_le _,by
      refine ⟨rfl,by simp,by simp,⟨[],by simp,rfl,by simp⟩,by simp,by simp,rfl,rfl⟩⟩
  rintro ⟨it,now⟩ ⟨n,m,texts,rfl,m_,le,was⟩
  dsimp only at was ⊢
  unfold dynsym.name_symbols_loop.body
  cases rest : order.val.drop n with
  | nil =>
    have := LoopRounds.noItem order n rest
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,this,bind_ok,uncurry]
    have all_ : n = order.val.length := Nat.le_antisymm le (List.drop_eq_nil_iff.mp rest)
    refine Gives.ret ⟨texts,?_⟩
    rw [all_,List.take_length] at was; exact was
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
    refine Gives.step fun map put => ?_
    have put := inserted _ _ _ map put
    obtain ⟨i,index,i_⟩ := global_index g
    simp only [index,bind_ok]
    refine Gives.step fun global got => Gives.step fun whole name_ => Gives.step fun parts cut => ?_
    have parts_ := split whole parts cut
    refine Gives.step fun placed ran => ?_
    have placed_ := added _ _ placed ran
    refine Gives.step fun offsets pushed => Gives.ret ?_
    have offsets_ := PartialLoop.pushed _ pushed
    have got_ : globals.val[UScalar.val (ty := .U32) g]? = some global := by
      rw [← i_]
      simp only [Slice.index_usize] at got
      split at got
      · simp at got
      · rename_i y eq
        obtain rfl : y = global := by simpa using got
        simpa using eq
    refine ⟨n+1,m',texts ++ [parts.1.val],rfl,by rw [v0,m_]; rfl,lt,?_⟩
    rw [List.take_add_one,here]
    refine one_more was ⟨global,whole,got_,name_,parts_⟩ ?_ put placed_.1 placed_.2 offsets_
    show row.val = _
    rw [v1,m32,List.length_take,Nat.min_eq_left le]; rfl

/-- Each offset leads to the symbol's name, unless the name has a zero byte. Later names do not change that. -/
theorem readable {globals : Slice bald_resolve_types.Global} {old now : dynsym.BuiltSymbols} {order : List GlobalId} {texts : List (List Std.U8)}
    (named : Named_ (σ := σ) globals old now order texts) (later : List Std.U8) {i : Nat} {text : List Std.U8} {o : DynStringOffset} (is : texts[i]? = some text)
    (at__ : now.name_offsets.val[old.name_offsets.val.length+i]? = some o) (clean : 0#u8 ∉ text)
    (small : now.dynstr.val.length < 2^32) : NameText.Named (now.dynstr.val ++ later) (at_ o) (text.map UScalar.val) := by
  obtain ⟨more,more_,long,places⟩ := named.offsets
  rw [more_,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at at__
  have lt := (List.getElem?_eq_some_iff.mp is).1
  have split_ : texts = texts.take i ++ text :: texts.drop (i+1) := by
    rw [← (List.getElem?_eq_some_iff.mp is).2,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have whole : now.dynstr.val ++ later = (old.dynstr.val ++ (texts.take i).flatMap closed) ++ (text ++ 0#u8 :: ((texts.drop (i+1)).flatMap closed ++ later)) := by
    rw [named.table]
    conv => lhs; rw [split_]
    simp [closed]
  refine ⟨((texts.drop (i+1)).flatMap closed ++ later).map UScalar.val,?_,fun mem => ?_⟩
  · have room : (old.dynstr.val ++ (texts.take i).flatMap closed).length < 2^32 := by
      have := congrArg List.length whole
      simp only [List.length_append] at this ⊢
      simp only [List.length_append,List.length_cons] at this
      omega
    rw [whole,places i o at__ room,List.drop_left']
    · simp
    · rfl
  · obtain ⟨x,m,zero⟩ := List.mem_map.mp mem
    obtain rfl : x = 0#u8 := UScalar.eq_of_val_eq zero
    exact clean m

#print axioms added
#print axioms split
#print axioms symbols_named
#print axioms readable
end SymbolNames
