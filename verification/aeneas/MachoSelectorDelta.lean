import MachoSelectorRuns
import MachoIncrNext

/-! What a patch adds to the uses of each selector stub. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator
open bald_macho_incr_next
open MachoSlotRuns MachoSelectorRuns
namespace MachoSelectorDelta
set_option linter.unusedSimpArgs false

abbrev Edit := Std.U64 × Std.I64
abbrev Sink (T : Type) := core.ops.function.FnMut T Edit Unit
abbrev State := bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.Values

/-- Call `sink` with each edit in turn. -/
def play {T : Type} (sink : Sink T) : T → List Edit → Result T
  | e, [] => ok e
  | e, x :: xs => do
    let (_,e) ← sink.call_mut e x
    play sink e xs

theorem play_append {T : Type} (sink : Sink T) (e : T) (xs ys : List Edit) :
    play sink e (xs ++ ys) = (play sink e xs >>= fun e => play sink e ys) := by
  induction xs generalizing e with
  | nil => simp [play]
  | cons a xs ih =>
    simp only [List.cons_append,play]
    refine Eq.trans ?_ (bind_assoc_eq _ _ _).symm
    congr 1
    funext ⟨_,e⟩
    exact ih e

/-- This crate's translation of the iterator over a table. -/
def here : Iterator State Std.U64 :=
  {next := bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.Values.Insts.CoreIterTraitsIteratorIteratorU64.next}

theorem same_next (rs : Slice (Std.Array Std.U8 16#usize)) (j : Std.Usize) (k : Std.U32) :
    here.next ⟨rs,j,k⟩ = (do let (o,v) ← MachoSelectorRuns.values.next ⟨rs,j,k⟩; ok (o,(⟨v.rows,v.row,v.index⟩ : State))) := by
  change (do let (o,i,i1) ← bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.Values.Insts.CoreIterTraitsIteratorIteratorU64.next_loop rs j k; ok (o,(⟨rs,i,i1⟩ : State))) =
    ((do let (o,i,i1) ← bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.Values.Insts.CoreIterTraitsIteratorIteratorU64.next_loop rs j k; ok (o,(⟨rs,i,i1⟩ : bald_macho_incr_slots_state.selector_refs.Values))) >>= _)
  refine Eq.trans ?_ (bind_assoc_eq _ _ _).symm
  congr 1
  funext ⟨o,i,i1⟩
  simp

theorem same_yields {v : bald_macho_incr_slots_state.selector_refs.Values} {xs : List Std.U64} (h : MachoSelectorRuns.values.Yields v xs) :
    here.Yields ⟨v.rows,v.row,v.index⟩ xs := by
  induction h with
  | @nil _ t step => exact .nil (t := ⟨t.rows,t.row,t.index⟩) (by rw [same_next,step]; simp only [bind_ok,uncurry])
  | cons step _ ih => exact .cons (by rw [same_next,step]; simp only [bind_ok,uncurry]) ih

/-- The addresses in the rows of a table. -/
def listed (rs : Slice (Std.Array Std.U8 16#usize)) : List Nat := (rs.val.map (·.val)).flatMap expand

/-- A loop over a table makes the same change for each address. -/
theorem each {T : Type} (sink : Sink T) (c : Std.I64) (loop_ : T → State → Result T)
    (unroll : ∀ e v, loop_ e v = (do
      let (o,v) ← here.next v
      match o with
      | none => ok e
      | some stub => do let (_,e) ← sink.call_mut e (stub,c); loop_ e v))
    {v : State} {xs : List Std.U64} (h : here.Yields v xs) (e : T) : loop_ e v = play sink e (xs.map fun x => (x,c)) := by
  induction h generalizing e with
  | nil step => rw [unroll,step]; simp [play]
  | cons step _ ih =>
    rw [unroll,step]
    simp only [bind_ok,uncurry,List.map_cons,play]
    congr 1
    funext ⟨_,e⟩
    exact ih e

/-- How often a list of edits adds `key`, minus how often it takes it away. -/
def net (key : Std.U64) (es : List Edit) : Int := (es.map fun e => if e.1 = key then e.2.val else 0).sum

theorem net_append (key : Std.U64) (a b : List Edit) : net key (a ++ b) = net key a + net key b := by simp [net]

theorem net_each (key : Std.U64) (c : Std.I64) (xs : List Std.U64) :
    net key (xs.map fun x => (x,c)) = ((xs.map (·.val)).count key.val : Int) * c.val := by
  induction xs with
  | nil => simp [net]
  | cons x xs ih =>
    have same : x.val = key.val ↔ x = key := (UScalar.eq_equiv ..).symm
    simp only [net,List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq,same] at ih ⊢
    rw [ih]
    split_ifs <;> push_cast <;> ring

/-- A table whose runs are complete. -/
def Good (rs : Slice (Std.Array Std.U8 16#usize)) : Prop := ∀ x ∈ rs.val, Complete x.val

/-- The loops over a table, for either change. -/
theorem table_played {T : Type} (sink : Sink T) (c : Std.I64) (loop_ : T → State → Result T)
    (unroll : ∀ e v, loop_ e v = (do
      let (o,v) ← here.next v
      match o with
      | none => ok e
      | some stub => do let (_,e) ← sink.call_mut e (stub,c); loop_ e v))
    (rs : Slice (Std.Array Std.U8 16#usize)) (good : Good rs) :
    ∃ es, (∀ e, loop_ e ⟨rs,0#usize,0#u32⟩ = play sink e es) ∧ ∀ key, net key es = ((listed rs).count key.val : Int) * c.val := by
  obtain ⟨xs,yields,is⟩ := values_exact rs good
  exact ⟨_,each sink c loop_ unroll (same_yields yields),fun key => by rw [net_each,is]; rfl⟩

theorem added {T : Type} (sink : Sink T) (rs : Slice (Std.Array Std.U8 16#usize)) (good : Good rs) :
    ∃ es, (∀ e, selector_edits_loop0_loop0 sink e ⟨rs,0#usize,0#u32⟩ = play sink e es) ∧ ∀ key, net key es = (listed rs).count key.val := by
  obtain ⟨es,run,is⟩ := table_played sink 1#i64 (selector_edits_loop0_loop0 sink) (fun e v => by
    unfold selector_edits_loop0_loop0
    conv_lhs => rw [loop.eq_def]
    refine (bind_assoc_eq _ _ _).trans ?_
    congr 1
    funext ⟨o,v⟩
    cases o with
    | none => simp
    | some x =>
      refine (bind_assoc_eq _ _ _).trans ?_
      congr 1
      funext ⟨_,e⟩
      simp) rs good
  exact ⟨es,run,fun key => by rw [is]; simp⟩

theorem replaced {T : Type} (sink : Sink T) (rs : Slice (Std.Array Std.U8 16#usize)) (good : Good rs) :
    ∃ es, (∀ e, selector_edits_loop0_loop2 sink e ⟨rs,0#usize,0#u32⟩ = play sink e es) ∧ ∀ key, net key es = (listed rs).count key.val := by
  obtain ⟨es,run,is⟩ := table_played sink 1#i64 (selector_edits_loop0_loop2 sink) (fun e v => by
    unfold selector_edits_loop0_loop2
    conv_lhs => rw [loop.eq_def]
    refine (bind_assoc_eq _ _ _).trans ?_
    congr 1
    funext ⟨o,v⟩
    cases o with
    | none => simp
    | some x =>
      refine (bind_assoc_eq _ _ _).trans ?_
      congr 1
      funext ⟨_,e⟩
      simp) rs good
  exact ⟨es,run,fun key => by rw [is]; simp⟩

theorem taken {T : Type} (sink : Sink T) (rs : Slice (Std.Array Std.U8 16#usize)) (good : Good rs) :
    ∃ es, (∀ e, selector_edits_loop0_loop1 sink e ⟨rs,0#usize,0#u32⟩ = play sink e es) ∧ ∀ key, net key es = -((listed rs).count key.val : Int) := by
  obtain ⟨es,run,is⟩ := table_played sink (-1)#i64 (selector_edits_loop0_loop1 sink) (fun e v => by
    unfold selector_edits_loop0_loop1
    conv_lhs => rw [loop.eq_def]
    refine (bind_assoc_eq _ _ _).trans ?_
    congr 1
    funext ⟨o,v⟩
    cases o with
    | none => simp
    | some x =>
      refine (bind_assoc_eq _ _ _).trans ?_
      congr 1
      funext ⟨_,e⟩
      simp) rs good
  exact ⟨es,run,fun key => by rw [is]; simp⟩

theorem removed {T : Type} (sink : Sink T) (rs : Slice (Std.Array Std.U8 16#usize)) (good : Good rs) :
    ∃ es, (∀ e, selector_edits_loop1_loop0 sink e ⟨rs,0#usize,0#u32⟩ = play sink e es) ∧ ∀ key, net key es = -((listed rs).count key.val : Int) := by
  obtain ⟨es,run,is⟩ := table_played sink (-1)#i64 (selector_edits_loop1_loop0 sink) (fun e v => by
    unfold selector_edits_loop1_loop0
    conv_lhs => rw [loop.eq_def]
    refine (bind_assoc_eq _ _ _).trans ?_
    congr 1
    funext ⟨o,v⟩
    cases o with
    | none => simp
    | some x =>
      refine (bind_assoc_eq _ _ _).trans ?_
      congr 1
      funext ⟨_,e⟩
      simp) rs good
  exact ⟨es,run,fun key => by rw [is]; simp⟩

/-- How often a key is used by the objects from number `n` on, one for each of `olds`. -/
def after (key : Std.U64) (new : Nat → bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.SelectorRefs) :
    Nat → List (Option Std.Usize) → Int
  | _, [] => 0
  | n, _ :: olds => (addresses (new n).val).count key.val + after key new (n+1) olds

/-- How often it was used by their old selves. -/
def before (key : Std.U64) (old : Std.Usize → Slice (Std.Array Std.U8 16#usize)) (olds : List Std.Usize) : Int :=
  (olds.map fun o => ((listed (old o)).count key.val : Int)).sum

theorem rows_flat : ∀ l : List (Std.Array Std.U8 16#usize), rows (l.flatMap (·.val)) = l.map (·.val)
  | [] => rows_short (by simp)
  | x :: l => by rw [List.flatMap_cons,rows_cons (by simp),rows_flat l]; rfl

section
variable {T : Type} (sink : Sink T)

/-- What one object contributes. -/
private theorem object_played (new : bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.SelectorRefs)
    (complete : ∀ x ∈ rows new.val, Complete x) :
    ∃ rs : Slice (Std.Array Std.U8 16#usize), Good rs ∧ listed rs = addresses new.val ∧
      bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.SelectorRefs.values new = ok ⟨rs,0#usize,0#u32⟩ := by
  obtain ⟨rs,t,cut,rv,-⟩ := chunked new.deref
  have rv : rs.val.map (·.val) = rows new.val := by rw [rv]; simp [alloc.vec.Vec.deref]
  refine ⟨rs,fun x m => complete _ (by rw [← rv]; exact List.mem_map_of_mem m),by rw [listed,rv]; rfl,?_⟩
  simp [bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.SelectorRefs.values,cut,
    bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.values]

private theorem outer {P R N : Type} (it : Iterator P (Option Std.Usize)) (recorded : core.ops.function.Fn R Std.Usize (Slice (Std.Array Std.U8 16#usize)))
    (selectors : core.ops.function.Fn N Std.Usize bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.SelectorRefs) (r : R) (s : N)
    (old : Std.Usize → Slice (Std.Array Std.U8 16#usize)) (new : Nat → bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.SelectorRefs)
    (reads : ∀ o, recorded.call r o = ok (old o)) (finds : ∀ i, selectors.call s i = ok (new i.val))
    (fits : ∀ o, 16 * (old o).val.length ≤ Std.Usize.max) (good : ∀ o, Good (old o))
    (complete : ∀ i, ∀ x ∈ rows (new i).val, Complete x) :
    ∀ (olds : List (Option Std.Usize)) (p : P) (n : Std.Usize), it.Yields p olds → n.val + olds.length ≤ Std.Usize.max →
      ∃ es, (∀ e, selector_edits_loop0 it recorded selectors sink ⟨p,n⟩ r s e = play sink e es) ∧
        ∀ key, net key es = after key new n.val olds - before key old (olds.filterMap id)
  | [], p, n, .nil ends, _ => by
    refine ⟨[],fun e => ?_,fun key => by simp [net,after,before]⟩
    unfold selector_edits_loop0
    rw [loop.eq_def]
    simp [selector_edits_loop0.body,core.iter.adapters.enumerate.IteratorEnumerate.next,ends,play]
  | o :: olds, p, n, .cons (t := q) step rest, room => by
    simp only [List.length_cons] at room
    obtain ⟨m,add,wadd,mv⟩ := Straight.plusSize n 1#usize (by change _ + 1 ≤ _; omega)
    have mv : m.val = n.val + 1 := mv
    obtain ⟨es,run,is⟩ := outer it recorded selectors r s old new reads finds fits good complete olds q m rest (by omega)
    have enumerated : core.iter.adapters.enumerate.IteratorEnumerate.next it ⟨p,n⟩ = ok (some (n,o),⟨q,m⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,add]
    obtain ⟨rs,good',same,read⟩ := object_played (new n.val) (complete _)
    -- One step makes the edits of this object, and the rest follow.
    have go (es1 : List Edit) (body : ∀ e, selector_edits_loop0.body it recorded selectors sink r s ⟨p,n⟩ e =
        (do let e ← play sink e es1; ok (cont (⟨q,m⟩,e)))) (e : T) :
        selector_edits_loop0 it recorded selectors sink ⟨p,n⟩ r s e = play sink e (es1 ++ es) := by
      rw [play_append]
      unfold selector_edits_loop0
      rw [loop.eq_def]
      refine (congrArg (· >>= _) (body e)).trans ((bind_assoc_eq _ _ _).trans ?_)
      congr 1
      funext e
      exact (Straight.pass rfl _).trans (run e)
    cases o with
    | none =>
      obtain ⟨es1,run1,is1⟩ := added sink rs good'
      refine ⟨es1 ++ es,go es1 (fun e => ?_),fun key => ?_⟩
      · simp only [selector_edits_loop0.body,enumerated,bind_ok,uncurry,finds,read,run1]
      · rw [net_append,is1,is,same,after,mv]; simp; ring
    | some b =>
      have flat : bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.Runs.encoded (old b) =
          ok (.from ((old b).val.flatMap (·.val)) (by rw [List.length_flatMap]; simp; have := fits b; omega)) := by
        have := fits b
        unfold bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.Runs.encoded bald_macho_incr_next.core.slice.SliceArray.as_flattened
        rw [dite_eq_left (by rw [List.length_flatMap]; simp; omega)]
      have compared : same_selectors (new n.val).deref (.from ((old b).val.flatMap (·.val)) (by rw [List.length_flatMap]; simp; have := fits b; omega)) =
          ok (decide ((new n.val).val = (old b).val.flatMap (·.val))) := by
        unfold same_selectors
        rw [core.slice.cmp.PartialEqSlice.eq_u8]
        congr 1
        have same := (List.map_injective_iff.mpr (fun (_ _ : Std.U8) h => UScalar.eq_of_val_eq h)).eq_iff (a := (new n.val).val) (b := (old b).val.flatMap (·.val))
        refine Bool.eq_iff_iff.mpr ?_
        simp only [beq_iff_eq,decide_eq_true_eq,alloc.vec.Vec.deref,Slice.from_val]
        exact same
      have encoded : bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.SelectorRefs.encoded (new n.val) = ok (new n.val).deref := rfl
      by_cases kept : (new n.val).val = (old b).val.flatMap (·.val)
      · refine ⟨es,fun e => ?_,fun key => ?_⟩
        · refine go [] (fun e => ?_) e
          simp [selector_edits_loop0.body,enumerated,finds,reads,encoded,flat,compared,kept,play]
        · have : addresses (new n.val).val = listed (old b) := by rw [addresses,kept,rows_flat]; rfl
          rw [is,after,mv,this,before,before]
          simp
      · obtain ⟨es1,run1,is1⟩ := taken sink (old b) (good b)
        obtain ⟨es2,run2,is2⟩ := replaced sink rs good'
        have table : bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.Runs.values (old b) = ok ⟨old b,0#usize,0#u32⟩ := rfl
        refine ⟨(es1 ++ es2) ++ es,go _ (fun e => ?_),fun key => ?_⟩
        · rw [play_append]
          simp only [selector_edits_loop0.body,enumerated,bind_ok,uncurry,finds,reads,encoded,flat,compared,kept,decide_false,Bool.false_eq_true,
            ite_false,table,run1,read,run2]
          exact (bind_assoc_eq _ _ _).symm
        · rw [net_append,net_append,is1,is2,is,same,after,mv,before,before]
          simp
          ring

private theorem last {R : Type} (recorded : core.ops.function.Fn R Std.Usize (Slice (Std.Array Std.U8 16#usize))) (r : R)
    (old : Std.Usize → Slice (Std.Array Std.U8 16#usize)) (reads : ∀ o, recorded.call r o = ok (old o)) (good : ∀ o, Good (old o)) :
    ∀ (gone : List Std.Usize) (i : core.slice.iter.Iter Std.Usize), (IteratorSliceIter Std.Usize).Yields i gone →
      ∃ es, (∀ e, selector_edits_loop1 recorded sink i r e = (do let _ ← play sink e es; ok ())) ∧ ∀ key, net key es = -before key old gone
  | [], i, .nil ends => by
    refine ⟨[],fun e => ?_,fun key => by simp [net,before]⟩
    unfold selector_edits_loop1
    rw [loop.eq_def]
    simp [selector_edits_loop1.body,show core.slice.iter.IteratorSliceIter.next i = _ from ends,play]
  | b :: gone, i, .cons (t := j) step rest => by
    obtain ⟨es,run,is⟩ := last recorded r old reads good gone j rest
    obtain ⟨es1,run1,is1⟩ := removed sink (old b) (good b)
    refine ⟨es1 ++ es,fun e => ?_,fun key => ?_⟩
    · have table : bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.Runs.values (old b) = ok ⟨old b,0#usize,0#u32⟩ := rfl
      have body : selector_edits_loop1.body recorded sink r i e = (do let e ← play sink e es1; ok (cont (j,e))) := by
        simp only [selector_edits_loop1.body,show core.slice.iter.IteratorSliceIter.next i = _ from step,bind_ok,uncurry,reads,table,run1]
      rw [play_append]
      unfold selector_edits_loop1
      rw [loop.eq_def]
      refine (congrArg (· >>= _) body).trans ((bind_assoc_eq _ _ _).trans (Eq.trans ?_ (bind_assoc_eq _ _ _).symm))
      congr 1
      funext e
      exact (Straight.pass rfl _).trans (run e)
    · rw [net_append,is1,is,before,before]
      simp
      ring

/-- For any number of changed, new and removed objects, the edits change each stub's count by its uses in the new objects
less its uses in the old and removed ones. -/
theorem edits_exact {P R N : Type} (it : Iterator P (Option Std.Usize)) (recorded : core.ops.function.Fn R Std.Usize (Slice (Std.Array Std.U8 16#usize)))
    (selectors : core.ops.function.Fn N Std.Usize bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.SelectorRefs) (p : P) (r : R) (s : N)
    (counted : it.enumerate p = core.iter.traits.iterator.Iterator.enumerate.default p) (removed : Slice Std.Usize)
    (olds : List (Option Std.Usize)) (yields : it.Yields p olds) (room : olds.length ≤ Std.Usize.max)
    (old : Std.Usize → Slice (Std.Array Std.U8 16#usize)) (new : Nat → bald_macho_incr_next.bald_macho_incr_slots_state.selector_refs.SelectorRefs)
    (reads : ∀ o, recorded.call r o = ok (old o)) (finds : ∀ i, selectors.call s i = ok (new i.val))
    (fits : ∀ o, 16 * (old o).val.length ≤ Std.Usize.max) (good : ∀ o, Good (old o)) (complete : ∀ i, ∀ x ∈ rows (new i).val, Complete x) (e : T) :
    ∃ es, selector_edits it recorded selectors sink p removed r s e = (do let _ ← play sink e es; ok ()) ∧
      ∀ key, net key es = after key new 0 olds - before key old (olds.filterMap id ++ removed.val) := by
  obtain ⟨es1,run1,is1⟩ := outer sink it recorded selectors r s old new reads finds fits good complete olds p 0#usize yields (by simpa using room)
  obtain ⟨es2,run2,is2⟩ := last sink recorded r old reads good removed.val ⟨removed,0⟩ (by simpa using Iterator.Yields.ofSlice removed 0)
  refine ⟨es1 ++ es2,?_,fun key => ?_⟩
  · unfold selector_edits
    rw [counted,play_append]
    simp only [core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,run1]
    refine Eq.trans ?_ (bind_assoc_eq _ _ _).symm
    congr 1
    funext e
    exact (Straight.pass rfl _).trans (run2 e)
  · rw [net_append,is1,is2,before,before,before,List.map_append,List.sum_append]
    simp
    ring

end

#print axioms edits_exact
end MachoSelectorDelta
