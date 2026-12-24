import GotRows
import LoopRounds
/-! A stream of ordinary addresses gets the slots that `add` would give it one by one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_got_types FirstUses SlotPlaces
set_option linter.unusedSimpArgs false
namespace GotTables
open bald_got_key (GotEntry GotTarget)

/-- The table with the three parts that the loop changes. -/
def with_ (t : GotTable) (v : alloc.vec.Vec (GotEntry × Std.U64)) (n : Std.U64) (slots : alloc.vec.Vec AddressSlot) : GotTable :=
  {t with global_addr := some (.Global slots),entries := v,size := n}

/-- An address that the dense index has a word for. -/
def dense (n : Nat) (may : bald_input_types.GlobalId → Bool) : GotEntry → Bool
  | .Addr (.Global g) => decide (g.val < n) && may g
  | _ => false

private theorem round {t : GotTable} {v : alloc.vec.Vec (GotEntry × Std.U64)} {n : Std.U64} {slots : alloc.vec.Vec AddressSlot} {l : List GotEntry}
    {may : bald_input_types.GlobalId → Bool} (h : Holds (with_ t v n slots) l) (e : GotEntry) (is : dense slots.val.length may e = true)
    (room : Room t.word.val (l++[e])) {it after : core.slice.iter.Iter GotEntry} (next : core.slice.iter.IteratorSliceIter.next it = ok (some e,after)) :
    ∃ v' n' slots', GotTable.extend_global_addresses_loop.body t.word it v n slots = ok (.cont (after,v',n',slots')) ∧
      slots'.val.length = slots.val.length ∧ Holds (with_ t v' n' slots') (l++[e]) := by
  unfold dense at is
  split at is <;> try cases is
  rename_i g
  simp only [Bool.and_eq_true,decide_eq_true_eq] at is
  obtain ⟨lt,_⟩ := is
  have at_ : seat (.Global slots) (.Addr (.Global g)) = some g.val := by simp [seat,lt]
  have cell : slots.val[(UScalar.cast .Usize g : Std.Usize).val]? = some slots.val[g.val] := by rw [wide]; exact List.getElem?_eq_getElem lt
  have get : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice AddressSlot) slots (UScalar.cast .Usize g) =
      ok (slots.val[g.val],slots.set (UScalar.cast .Usize g)) := by
    obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec slots (UScalar.cast .Usize g) (by rw [wide]; exact lt))
    rw [alloc.vec.Vec.index_mut_slice_index,run]
    simp only [wide]
  have look : found (with_ t v n slots) (.Addr (.Global g)) = if slots.val[g.val] = vacant then none else some slots.val[g.val] := by
    unfold found with_
    simp [at_,words,lt]
  by_cases free : slots.val[g.val] = vacant
  · rw [ite_eq_left free] at look
    obtain ⟨room_,few,_,_⟩ := h.fits room look
    obtain ⟨m,sum,sum',vm⟩ := Straight.plus64 n t.word (by change n.val+t.word.val < _ at room_; scalar_tac)
    obtain ⟨w,push,vw⟩ := Straight.result (alloc.vec.Vec.push_spec v (.Addr (.Global g),n) few)
    refine ⟨w,m,slots.set (UScalar.cast .Usize g) n,?_,by simp,h.after room ⟨⟨rfl,rfl,rfl,rfl⟩,?_,?_,fun x => absurd look x,fun _ => ⟨vw,vm,?_⟩⟩⟩
    · unfold GotTable.extend_global_addresses_loop.body
      simp only [next,bind_ok,bald_input_types.GlobalId.index,lift,get,uncurry,AddressSlot.occupied,AddressSlot.EMPTY]
      have : slots.val[g.val] = core.num.U64.MAX := free
      simp [this,push,sum,sum']
    · simp [with_,vw]
    · simp [with_,vw,signs]
    · simp only [seated,with_,Option.bind_some,at_,Option.map_some,put]
      congr 4
      apply UScalar.eq_of_val_eq
      rw [wide]
      exact (Nat.min_eq_left (by have := slots.property; scalar_tac)).symm
  · rw [ite_eq_right free] at look
    refine ⟨v,n,slots,?_,rfl,h.after room ⟨⟨rfl,rfl,rfl,rfl⟩,Nat.le_refl _,Nat.le_refl _,fun _ => ⟨rfl,rfl,rfl,rfl⟩,fun x => ?_⟩⟩
    · unfold GotTable.extend_global_addresses_loop.body
      simp only [next,bind_ok,bald_input_types.GlobalId.index,lift,get,uncurry,AddressSlot.occupied,AddressSlot.EMPTY]
      have : ¬ slots.val[g.val] = core.num.U64.MAX := free
      have same : slots.set (UScalar.cast .Usize g) slots.val[g.val] = slots := by
        apply (alloc.vec.Vec.eq_iff _ _).2
        rw [alloc.vec.Vec.set_val_eq,wide]
        exact List.set_getElem_self lt
      simp [this,same]
    · rw [look] at x; cases x

private theorem rounds {t : GotTable} {may : bald_input_types.GlobalId → Bool} (s : Slice GotEntry) : ∀ (todo : List GotEntry) (i : Nat) (l : List GotEntry)
    (v : alloc.vec.Vec (GotEntry × Std.U64)) (n : Std.U64) (slots : alloc.vec.Vec AddressSlot), s.val.drop i = todo → Holds (with_ t v n slots) l →
    (∀ e ∈ todo, dense slots.val.length may e = true) → Room t.word.val (l++todo) →
    ∃ v' n' slots', GotTable.extend_global_addresses_loop ⟨s,i⟩ v n t.word slots = ok (v',n',slots') ∧ Holds (with_ t v' n' slots') (l++todo)
  | [], i, l, v, n, slots, rest, h, _, _ => by
    refine ⟨v,n,slots,?_,by simpa using h⟩
    unfold GotTable.extend_global_addresses_loop
    refine LoopRounds.last ?_
    simp [GotTable.extend_global_addresses_loop.body,LoopRounds.noItem s i rest]
  | e::todo, i, l, v, n, slots, rest, h, fine, room => by
    obtain ⟨next,rest',_⟩ := LoopRounds.item s i e todo rest
    have split_ : l++e::todo = l++[e]++todo := by simp
    rw [split_] at room ⊢
    obtain ⟨v',n',slots',run,len,h'⟩ := round h e (fine e List.mem_cons_self) room.before next
    obtain ⟨a,b,c,run',h''⟩ := rounds s todo (i+1) (l++[e]) v' n' slots' rest' h' (fun x m => by rw [len]; exact fine x (List.mem_cons_of_mem _ m)) room
    refine ⟨a,b,c,?_,h''⟩
    unfold GotTable.extend_global_addresses_loop at run' ⊢
    rw [LoopRounds.more (y := (⟨s,i+1⟩,v',n',slots')) (by exact run)]
    exact run'

/-- The stream is taken as a whole if the table has a dense index with a word for each of its entries. -/
def taken (t : GotTable) (may : bald_input_types.GlobalId → Bool) (entries : List GotEntry) : Bool := match t.global_addr with
  | some (.Global slots) => entries.all (dense slots.val.length may)
  | _ => false

theorem Holds.stream {F : Type} {inst : core.ops.function.Fn F bald_input_types.GlobalId Bool} {allowed : F} {may : bald_input_types.GlobalId → Bool}
    (call : ∀ g, inst.call allowed g = ok (may g)) {t : GotTable} {l : List GotEntry} (h : Holds t l) (s : Slice GotEntry) (room : Room t.word.val (l++s.val)) :
    ∃ u, GotTable.extend_global_addresses inst t s allowed = ok (taken t may s.val,u) ∧ Kept t u ∧
      Holds u (if taken t may s.val then l++s.val else l) := by
  unfold GotTable.extend_global_addresses taken
  rcases dense_ : t.global_addr with _|(slots|slots|slots)
  · refine ⟨t,?_,⟨rfl,rfl,rfl,rfl⟩,by simpa using h⟩
    cases t; cases dense_; simp [core.option.Option.as_deref_mut,core.ops.deref.DerefMutBoxInst,alloc.boxed.Box.deref_mut]
  · have test (e : GotEntry) : (GotTable.extend_global_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared2GotEntryBool inst).call_mut (slots,allowed) e =
        ok (dense slots.val.length may e,(slots,allowed)) := by
      rcases e with (g|_)|_|(_|_)|_|_|_|_|_|_|_|_|_ <;>
        simp only [GotTable.extend_global_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared2GotEntryBool.call_mut,dense] <;> try rfl
      simp only [bald_input_types.GlobalId.index,lift,bind_ok,call,UScalar.lt_equiv,wide,alloc.vec.Vec.len_val]
      by_cases a : g.val < slots.val.length <;> cases b : may g <;> simp [a,b,call] <;> rfl
    have all_ := core.slice.iter.IteratorSliceIter.all_eq _ (slots,allowed) _ test s 0
    simp only [List.drop_zero] at all_
    by_cases fine : s.val.all (dense slots.val.length may) = true
    · have h' : Holds (with_ t t.entries t.size slots) l := by unfold with_; rw [← dense_]; exact h
      obtain ⟨v,n,slots',run,h''⟩ := rounds (may := may) s s.val 0 l t.entries t.size slots (by simp) h' (List.all_eq_true.1 fine) room
      refine ⟨with_ t v n slots',?_,⟨rfl,rfl,rfl,rfl⟩,by simp only [fine,ite_true]; exact h''⟩
      simp [core.option.Option.as_deref_mut,core.ops.deref.DerefMutBoxInst,alloc.boxed.Box.deref_mut,core.slice.Slice.iter,all_,fine,alloc.vec.Vec.reserve,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run,with_]
      erw [all_]
      simp [fine]
    · refine ⟨t,?_,⟨rfl,rfl,rfl,rfl⟩,by simp only [fine]; exact h⟩
      cases t; cases dense_; simp [core.option.Option.as_deref_mut,core.ops.deref.DerefMutBoxInst,alloc.boxed.Box.deref_mut,core.slice.Slice.iter]
      erw [all_]
      simp [fine]
  · refine ⟨t,?_,⟨rfl,rfl,rfl,rfl⟩,by simpa using h⟩
    cases t; cases dense_; simp [core.option.Option.as_deref_mut,core.ops.deref.DerefMutBoxInst,alloc.boxed.Box.deref_mut]
  · refine ⟨t,?_,⟨rfl,rfl,rfl,rfl⟩,by simpa using h⟩
    cases t; cases dense_; simp [core.option.Option.as_deref_mut,core.ops.deref.DerefMutBoxInst,alloc.boxed.Box.deref_mut]

#print axioms Holds.stream
end GotTables
