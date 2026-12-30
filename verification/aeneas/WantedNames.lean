import LayoutDynSelect
import FindMap
import MapLooks
import Straight

/-! What one event of the link does to the demand for a name, when Bald chooses the shared libraries of an ELF link: a file asks for a name, or
defines it. The event changes what Bald knows of its own name only. -/
open Aeneas Aeneas.Std Result MapLooks
namespace bald_layout_dyn_select
open bald_layout_dyn_demand (Demand DemandState RegularEvent)
variable {σ : Type} [Foreign σ]

/-- No demand at all. -/
def Demand.nothing : Demand := ⟨false,false,false,false,false⟩

/-- What a state says of one name. -/
structure Known where
  /-- A file defines it. -/
  defined : Bool
  /-- A file has a strong definition of it, if Bald keeps count of that. -/
  strong : Option Bool
  /-- A kept library's data has replaced its common storage. -/
  replaced : Bool
  /-- What still asks for it. -/
  asks : Option Demand

/-- A name for a default version, as `name@@V`. -/
def Versioned (n : Slice Std.U8) : Prop := [64#u8,64#u8] <:+: n.val

open Classical in
noncomputable def known (s : DemandState (σ := σ)) (n : Slice Std.U8) : Known :=
  ⟨decide (n ∈ s.available_regular_defs.keys),s.strong_regular_defs.map fun t => decide (n ∈ t.keys),decide (n ∈ s.replaced_commons.keys),look s.unresolved n⟩

/-- Bald lists each demand for a default version, once it needs that list. -/
def Listed (s : DemandState (σ := σ)) : Prop := by
  classical exact ∀ l, s.default_versions = some l → ∀ n, Versioned n → (look s.unresolved n).isSome = true → n ∈ l.val

/-- The name that an event is about. -/
def about : RegularEvent → Slice Std.U8
  | .Demand n _ => n
  | .Definition n => n
  | .ScriptDefinition n => n
  | .WeakDefinition n => n
  | .CommonDefinition n => n

/-- What Bald knows of the event's name afterwards. A demand counts only if no file defines the name yet, and no kept library does (`provided`).
A definition ends the demand. A common one becomes a demand of its own kind. But if no file defined the name before and the library
that supplies it has data for it (`data`), this stays in force. -/
def Known.after (k : Known) (provided data : Bool) : RegularEvent → Known
  | .Demand _ diagnostic => if k.defined || provided then k else
    { k with asks := some { k.asks.getD Demand.nothing with regular := true, regular_diagnostic := (k.asks.getD Demand.nothing).regular_diagnostic || diagnostic } }
  | .Definition _ | .ScriptDefinition _ => ⟨true,k.strong.map fun _ => true,false,none⟩
  | .WeakDefinition _ => ⟨true,k.strong,false,none⟩
  | .CommonDefinition _ => if k.strong = some true ∨ k.replaced = true then k else if !k.defined && data then ⟨true,k.strong,true,none⟩ else
    ⟨true,k.strong,false,some { k.asks.getD Demand.nothing with regular := false, regular_diagnostic := false, dso := false, common := true }⟩

open Classical in
theorem same_text (q x : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 q x = ok (decide (q = x)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  have : (q.val.map UScalar.val = x.val.map UScalar.val) ↔ q = x :=
    ⟨fun h => Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h),fun h => by rw [h]⟩
  by_cases h : q = x <;> simp [h,this]

open Classical in
theorem has (s : std.collections.hash.set.HashSet (Slice Std.U8)) (n : Slice Std.U8) :
    std.collections.hash.set.HashSet.contains (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) s n = ok (decide (n ∈ s.keys)) := by
  have := std.collections.hash.set.HashSet.contains.spec (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) s n id
    (fun _ _ => rfl) fun x => same_text x n
  simpa using this

open Classical in
theorem put_ok (s : std.collections.hash.set.HashSet (Slice Std.U8)) (n : Slice Std.U8) :
    ∃ b t, std.collections.hash.set.HashSet.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) s n = ok (b,t) ∧ b = !decide (n ∈ s.keys) ∧
      ∀ j, j ∈ t.keys ↔ j = n ∨ j ∈ s.keys := by
  refine ⟨_,_,std.collections.hash.set.HashSet.insert.spec _ s n fun y => same_text y n,by simp,fun j => ?_⟩
  split
  · rename_i there
    exact ⟨.inr,fun h => h.elim (fun h => h ▸ there) id⟩
  · simp

open Classical in
theorem out {V S H : Type} (h2 h3 h4) (m : std.collections.hash.map.HashMap (Slice Std.U8) V) (n : Slice Std.U8) :
    ∃ o r, std.collections.hash.map.HashMap.remove (V := V) (S := S) (Clause2_Hasher := H) (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) h2 h3
      (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) h4 (Slice.Insts.CoreCmpEq core.cmp.EqU8) m n = ok (o,r) ∧
      ∀ j, look r j = if j = n then none else look m j := by
  refine ⟨look m n,⟨m.entries.filter fun e => decide (n ≠ e.1)⟩,?_,look_without m n⟩
  unfold std.collections.hash.map.HashMap.remove
  have found : std.collections.hash.map.search (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) n m.entries = ok (look m n) :=
    std.collections.hash.map.HashMap.get.spec _ _ m n id (fun _ _ => rfl) (same_text n)
  refine (Straight.pass found _).trans ?_
  have step : (fun (e : Slice Std.U8 × V) (es : List (Slice Std.U8 × V)) => do
      let k ← (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)).borrow e.1
      let b ← (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq n k
      ok (if b then es else e :: es)) =
      (fun e es => do let b ← (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq n e.1; ok (if b then es else e :: es)) := by
    funext e es; exact Straight.pass (r := (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)).borrow e.1) rfl _
  exact Straight.pass ((congrArg (fun f => List.foldrM f [] m.entries) step).trans
    (filtered (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq n (same_text n) m.entries)) _

open Classical in
theorem dropped {S H : Type} (h2 h3 h4) (s : std.collections.hash.set.HashSet (Slice Std.U8)) (n : Slice Std.U8) :
    ∃ b t, std.collections.hash.set.HashSet.remove (S := S) (Clause2_Hasher := H) (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) h2 h3
      (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) h4 (Slice.Insts.CoreCmpEq core.cmp.EqU8) s n = ok (b,t) ∧ ∀ j, j ∈ t.keys ↔ j ≠ n ∧ j ∈ s.keys := by
  have each : ∀ l : List (Slice Std.U8), l.foldrM (fun (x : Slice Std.U8) (ks : List (Slice Std.U8)) => do
      let k ← (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)).borrow x
      let b ← (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq k n
      ok (if b then ks else x :: ks)) [] = ok (l.filter fun x => decide (x ≠ n)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.foldrM_cons,ih]
      refine (Straight.pass rfl _).trans ((Straight.pass (r := (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)).borrow x) rfl _).trans
        ((Straight.pass (same_text x n) _).trans ?_))
      by_cases h : x = n <;> simp [h]
  have found := has s n
  refine ⟨_,⟨s.keys.filter fun x => decide (x ≠ n)⟩,(Straight.pass found _).trans (Straight.pass (each s.keys) _),fun j => ?_⟩
  simp [and_comm]

/-! # A demand -/

private theorem pairs (l : List Std.U8) : ∀ s : Slice Std.U8, s.val = l → ∀ h, ∃ xs : List (Slice Std.U8),
    IteratorStream.Reads (core.iter.traits.iterator.IteratorWindows Std.U8).next ⟨s,2#usize,h⟩ xs ∧
      ((∃ x ∈ xs, x.val = [64#u8,64#u8]) ↔ [64#u8,64#u8] <:+: l) := by
  induction l with
  | nil =>
    intro s is h
    exact ⟨[],.nil (j := ⟨s,2#usize,h⟩) (by simp [core.slice.iter.IteratorWindows.next,is]),by simp⟩
  | cons a l ih =>
    intro s is h
    cases l with
    | nil =>
      refine ⟨[],.nil (j := ⟨s,2#usize,h⟩) (by simp [core.slice.iter.IteratorWindows.next,is]),⟨by simp,fun h => ?_⟩⟩
      have := h.length_le
      simp at this
    | cons b l =>
      have small := s.property
      rw [is] at small
      obtain ⟨xs,reads,same⟩ := ih (.from (b :: l) (by simp only [List.length_cons] at small ⊢; omega)) (by simp) h
      refine ⟨.from [a,b] (by simp; scalar_tac) :: xs,.cons (j := ⟨.from (b :: l) (by simp only [List.length_cons] at small ⊢; omega),2#usize,h⟩) ?_ reads,?_⟩
      · simp [core.slice.iter.IteratorWindows.next,is]
      · rw [List.infix_cons_iff,← same]
        simp [List.cons_prefix_cons,eq_comm (a := a),eq_comm (a := b)]

private theorem all_same : ∀ {x y : List Std.U8}, x.length = y.length → List.allM (fun (p : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq p.1 p.2) (x.zip y) = ok (decide (x = y))
  | [], [], _ => by simp; rfl
  | a :: x, b :: y, h => by
    have rest := all_same (x := x) (y := y) (by simpa using h)
    have one : core.cmp.PartialEqU8.eq a b = ok (decide (a = b)) := rfl
    simp only [List.zip_cons_cons,List.allM,bind_tc_ok]
    by_cases e : a = b
    · simp [e,rest]
    · simp [e]; rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem array_same (s : Slice Std.U8) {N : Std.Usize} (a : Array Std.U8 N) : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · next h => exact all_same h
  · next h => rw [decide_eq_false]; exact fun k => h (by rw [k])

open Classical in
theorem versioned_ok (n : Slice Std.U8) : bald_layout_dyn_demand.provided.default_version n = ok (decide (Versioned n)) := by
  obtain ⟨xs,reads,same⟩ := pairs n.val n rfl (by decide)
  unfold bald_layout_dyn_demand.provided.default_version
  have cut : core.slice.Slice.windows n 2#usize = ok ⟨n,2#usize,by decide⟩ := by simp [core.slice.Slice.windows]
  refine (Straight.pass cut _).trans ?_
  obtain ⟨j,run⟩ := IteratorStream.any (core.iter.traits.iterator.IteratorWindows Std.U8)
    bald_layout_dyn_demand.provided.default_version.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool () (fun s => decide (s.val = [64#u8,64#u8]))
    (fun s => Straight.pass (array_same s _) _) reads
  refine (Straight.pass run _).trans ?_
  have : xs.any (fun s => decide (s.val = [64#u8,64#u8])) = decide (Versioned n) := by
    rw [Bool.eq_iff_iff,List.any_eq_true]
    refine Iff.trans ?_ (same.trans (@decide_eq_true_iff (Versioned n) (propDecidable _)).symm)
    simp only [decide_eq_true_eq]
  exact congrArg ok this

open Classical in
/-- Asking for a name: its demand, or an empty one, which goes back into the table. -/
theorem demand_ok (s : DemandState (σ := σ)) (n : Slice Std.U8) (room : ∀ l, s.default_versions = some l → l.val.length < Std.Usize.max) :
    ∃ back, s.demand n = ok ((look s.unresolved n).getD Demand.nothing,back) ∧ ∀ d, ∃ m v, back d = { s with unresolved := m, default_versions := v } ∧
      (∀ j, look m j = if j = n then some d else look s.unresolved j) ∧ (Listed s → Listed (back d)) := by
  have grown {m : std.collections.hash.map.HashMap (Slice Std.U8) Demand} {v} {d : Demand}
      (at_ : ∀ j, look m j = if j = n then some d else look s.unresolved j)
      (more : ∀ l, v = some l → ∃ k, s.default_versions = some k ∧ (∀ x ∈ k.val, x ∈ l.val) ∧ (Versioned n → look s.unresolved n = none → n ∈ l.val)) :
      Listed s → Listed { s with unresolved := m, default_versions := v } := by
    intro listed l is j versioned asked
    obtain ⟨k,was,keeps,new⟩ := more l is
    have asked : (look m j).isSome = true := asked
    rw [at_] at asked
    by_cases h : j = n
    · subst h
      cases old : look s.unresolved j with
      | none => exact new versioned old
      | some e => exact keeps _ (listed k was j versioned (by rw [old]; rfl))
    · rw [ite_eq_right h] at asked
      exact keeps _ (listed k was j versioned asked)
  obtain ⟨e,set_,run,fill,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) s.unresolved n
    Demand.nothing (same_text n)
  unfold bald_layout_dyn_demand.DemandState.demand
  rw [run]
  rcases entered (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) s.unresolved n (same_text n) with ⟨i,j,d,there,at_,run'⟩ | ⟨absent,run'⟩
  · have := run.symm.trans run'
    simp only [ok.injEq,Prod.mk.injEq,and_true] at this
    subst this
    simp only [std.collections.hash.map.Entry.or_insert,at_,ok.injEq,Prod.mk.injEq] at fill
    obtain ⟨_,rfl⟩ := fill
    have into : std.collections.hash.map.OccupiedEntry.into_mut ⟨s.unresolved.entries,i⟩ = ok (d,fun v => ⟨s.unresolved.entries.set i (j,v),i⟩) := by
      simp [std.collections.hash.map.OccupiedEntry.into_mut,at_]
    rw [there]
    refine ⟨fun w => { s with unresolved := ⟨s.unresolved.entries.set i (j,w)⟩ },(Straight.pass rfl _).trans (Straight.pass into _),fun w => ⟨_,s.default_versions,rfl,after w,?_⟩⟩
    exact grown (after w) fun l is => ⟨l,is,fun _ => id,fun _ no => by rw [there] at no; cases no⟩
  · have := run.symm.trans run'
    simp only [ok.injEq,Prod.mk.injEq,and_true] at this
    subst this
    have pushed (w : Demand) (j) : look ⟨(n,w) :: s.unresolved.entries⟩ j = if j = n then some w else look s.unresolved j := look_push _ _ _ _
    rw [absent]
    have rest_ {F : Demand × (Demand → std.collections.hash.map.VacantEntry (Slice Std.U8) Demand) → Result (Demand × (Demand → DemandState (σ := σ)))} :
        (do let d ← bald_layout_dyn_demand.Demand.Insts.CoreDefaultDefault.default
            let r ← std.collections.hash.map.VacantEntry.insert (⟨s.unresolved.entries,n⟩ : std.collections.hash.map.VacantEntry (Slice Std.U8) Demand) d
            F r) = F (Demand.nothing,fun d => ⟨(n,d) :: s.unresolved.entries,n⟩) :=
      (Straight.pass (x := Demand.nothing) (Straight.pass (x := false) rfl _) _).trans (Straight.pass rfl _)
    cases was : s.default_versions with
    | none =>
      exact ⟨fun w => { s with unresolved := ⟨(n,w) :: s.unresolved.entries⟩, default_versions := none },(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rest_),
        fun w => ⟨_,none,rfl,pushed w,grown (pushed w) (by simp)⟩⟩
    | some l =>
      by_cases h : Versioned n
      · obtain ⟨l',grew,is⟩ : ∃ l', alloc.vec.Vec.push l n = ok l' ∧ l'.val = l.val ++ [n] := Straight.result (alloc.vec.Vec.push_spec l n (room l was))
        refine ⟨fun w => { s with unresolved := ⟨(n,w) :: s.unresolved.entries⟩, default_versions := some l' },(Straight.pass rfl _).trans ?_,
          fun w => ⟨_,some l',rfl,pushed w,grown (pushed w) ?_⟩⟩
        · refine (Straight.pass (x := some l') ?_ _).trans rest_
          refine (Straight.pass (versioned_ok n) _).trans ?_
          simp [h,grew]
        · rintro _ ⟨⟩
          exact ⟨l,was,by simp +contextual [is],by simp [is]⟩
      · refine ⟨fun w => { s with unresolved := ⟨(n,w) :: s.unresolved.entries⟩, default_versions := some l },(Straight.pass rfl _).trans ?_,
          fun w => ⟨_,some l,rfl,pushed w,grown (pushed w) ?_⟩⟩
        · refine (Straight.pass (x := some l) ?_ _).trans rest_
          refine (Straight.pass (versioned_ok n) _).trans ?_
          simp [h]
        · rintro _ ⟨⟩
          exact ⟨l,was,fun _ => id,fun h' => absurd h' h⟩

variable [ForeignCalls σ]

/-- Whether library `id` has data for the common name `n`, or nothing if it doesn't have the name. -/
def Supplies (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (n : Slice Std.U8) (id : bald_input_types.DsoId) (r : Option Bool) : Prop :=
  ∃ l o, dsos.val[id.val]? = some l ∧ l.definition n = ok o ∧ match o with | none => r = none | some d => ∃ b, l.displaces_common d = ok b ∧ r = some b

omit [ForeignCalls σ] in
/-- The libraries that the identities name, one after another. -/
private theorem objects {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {i} {ids : List bald_input_types.DsoId}
    (read : IteratorStream.Reads (core.iter.traits.iterator.IteratorSliceIter bald_input_types.DsoId).next i ids) (there : ∀ id ∈ ids, ∃ l, dsos.val[id.val]? = some l) :
    ∃ ls, List.Forall₂ (fun id l => dsos.val[id.val]? = some l) ids ls ∧ IteratorStream.Reads
      (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter bald_input_types.DsoId)
        selection.apply_regular_event.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3DsoIdShared4SharedObject).next ⟨i,dsos⟩ ls := by
  induction read with
  | @nil i j stop => exact ⟨[],.nil,.nil (j := ⟨j,dsos⟩) (Straight.pass stop _)⟩
  | @cons i j id ids step _ ih =>
    obtain ⟨l,at_⟩ := there id (by simp)
    obtain ⟨ls,same,rest⟩ := ih fun x mem => there x (List.mem_cons_of_mem _ mem)
    have index : Slice.index_usize dsos (UScalar.cast .Usize id) = ok l := by
      simp [Slice.index_usize,at_]
    refine ⟨l :: ls,.cons at_ same,.cons (j := ⟨j,dsos⟩) ?_ rest⟩
    refine (Straight.pass step _).trans (Straight.pass (x := (l,dsos)) ?_ _)
    exact (Straight.pass rfl _).trans (Straight.pass index _)

open Classical in
/-- What a library has for a common name. -/
private noncomputable def verdict (n : Slice Std.U8) (l : bald_dynamic.SharedObject (σ := σ)) : Option Bool :=
  if h : ∃ b, selection.apply_regular_event.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3SharedObjectOptionBool.call_mut n l = ok (b,n) then choose h else none

private theorem verdict_is {n : Slice Std.U8} {l : bald_dynamic.SharedObject (σ := σ)} {b}
    (run : selection.apply_regular_event.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3SharedObjectOptionBool.call_mut n l = ok (b,n)) : verdict n l = b := by
  unfold verdict
  have h : ∃ b, selection.apply_regular_event.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3SharedObjectOptionBool.call_mut n l = ok (b,n) := ⟨b,run⟩
  rw [dite_eq_left h]
  have := (Classical.choose_spec h).symm.trans run
  simpa using this

/-- The first kept library that has the name decides. -/
theorem first_ok {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {n} (kept : alloc.vec.Vec bald_input_types.DsoId) (r : bald_input_types.DsoId → Option Bool)
    (each : ∀ id ∈ kept.val, Supplies dsos n id (r id)) :
    ∃ rest, core.iter.traits.iterator.Iterator.find_map.default
      (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter bald_input_types.DsoId)
        selection.apply_regular_event.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3DsoIdShared4SharedObject)
      selection.apply_regular_event.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3SharedObjectOptionBool ⟨⟨alloc.vec.Vec.deref kept,0⟩,dsos⟩ n =
      ok (kept.val.findSome? r,rest) := by
  have val : (alloc.vec.Vec.deref kept).val = kept.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨ls,same,reads⟩ := objects (dsos := dsos) (IteratorStream.slice (alloc.vec.Vec.deref kept)) fun id mem => by
    obtain ⟨l,_,at_,_⟩ := each id (val ▸ mem); exact ⟨l,at_⟩
  have both : (∀ l ∈ ls, selection.apply_regular_event.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3SharedObjectOptionBool.call_mut n l = ok (verdict n l,n)) ∧
      ls.findSome? (verdict n) = kept.val.findSome? r := by
    rw [val] at same
    generalize kept.val = ids at same each
    clear reads
    induction same with
    | nil => simp
    | @cons id l ids ls at_ _ ih =>
      obtain ⟨here,rest⟩ := ih fun x mem => each x (List.mem_cons_of_mem _ mem)
      obtain ⟨l',o,at',def_,is⟩ := each id (by simp)
      cases at_.symm.trans at'
      have one : selection.apply_regular_event.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3SharedObjectOptionBool.call_mut n l = ok (r id,n) := by
        cases o with
        | none => rw [is]; exact (Straight.pass def_ _).trans (Straight.pass rfl _)
        | some d =>
          obtain ⟨b,run,is⟩ := is
          rw [is]; exact (Straight.pass def_ _).trans (Straight.pass (x := some b) (Straight.pass run _) _)
      refine ⟨fun x mem => ?_,?_⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · rw [verdict_is one]; exact one
        · exact here x mem
      · rw [List.findSome?_cons,List.findSome?_cons,verdict_is one,rest]
  obtain ⟨j,run⟩ := FindMap.on _ selection.apply_regular_event.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3SharedObjectOptionBool n (verdict n) reads both.1
  exact ⟨j,by rw [run,both.2]⟩

/-- What Bald must know before an event: whether a kept library provides the name, unless a file defines it, and what each of them has for a common one. -/
def Answered (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (s : DemandState (σ := σ)) (defined : Option Bool) (provided : Bool) (r : bald_input_types.DsoId → Option Bool) :
    RegularEvent → Prop
  | .Demand n _ => n ∉ s.available_regular_defs.keys → match defined with | some b => b = provided | none => bald_layout_dyn_demand.provided.DemandState.is_provided s dsos n = ok provided
  | .CommonDefinition n => (∀ t, s.strong_regular_defs = some t → n ∉ t.keys) → ∀ id ∈ s.kept.val, Supplies dsos n id (r id)
  | _ => True

omit [ForeignCalls σ] in
open Classical in
/-- What the state says after a change of the sets and of the table. -/
theorem known_of {s : DemandState (σ := σ)} {m t a c v} {n : Slice Std.U8} {k : Known}
    (table : ∀ j, look m j = if j = n then k.asks else look s.unresolved j) (names : ∀ j, decide (j ∈ a.keys) = if j = n then k.defined else decide (j ∈ s.available_regular_defs.keys))
    (strong : ∀ j, t.map (fun t => decide (j ∈ t.keys)) = if j = n then k.strong else s.strong_regular_defs.map fun t => decide (j ∈ t.keys))
    (replaced : ∀ j, decide (j ∈ c.keys) = if j = n then k.replaced else decide (j ∈ s.replaced_commons.keys)) (j : Slice Std.U8) :
    known { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, replaced_commons := c, default_versions := v } j = if j = n then k else known s j := by
  unfold known
  simp only [table,names,strong,replaced]
  split <;> rfl

omit [ForeignCalls σ] in
open Classical in
theorem names_gone {a a' : std.collections.hash.set.HashSet (Slice Std.U8)} {n} (at_ : ∀ j, j ∈ a'.keys ↔ j ≠ n ∧ j ∈ a.keys) (j : Slice Std.U8) :
    decide (j ∈ a'.keys) = if j = n then false else decide (j ∈ a.keys) := by
  by_cases h : j = n <;> simp [at_,h]

omit [ForeignCalls σ] in
open Classical in
theorem names_put {a a' : std.collections.hash.set.HashSet (Slice Std.U8)} {n} (at_ : ∀ j, j ∈ a'.keys ↔ j = n ∨ j ∈ a.keys) (j : Slice Std.U8) :
    decide (j ∈ a'.keys) = if j = n then true else decide (j ∈ a.keys) := by
  by_cases h : j = n <;> simp [at_,h]

omit [ForeignCalls σ] in
open Classical in
/-- Fewer demands need no new entry in the list. -/
theorem Listed.fewer {s : DemandState (σ := σ)} {m t a c} {n : Slice Std.U8} (at_ : ∀ j, look m j = if j = n then none else look s.unresolved j) (h : Listed s) :
    Listed { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, replaced_commons := c } := by
  intro l is j versioned asked
  have asked : (look m j).isSome = true := asked
  rw [at_] at asked
  by_cases e : j = n
  · rw [ite_eq_left e] at asked; cases asked
  · rw [ite_eq_right e] at asked; exact h l is j versioned asked

omit [ForeignCalls σ] in
open Classical in
theorem define_ok (s : DemandState (σ := σ)) (n : Slice Std.U8) (strong : Bool) :
    ∃ m t a c, s.define_regular n strong = ok { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, replaced_commons := c } ∧
      (∀ j, look m j = if j = n then none else look s.unresolved j) ∧ (∀ j, decide (j ∈ a.keys) = if j = n then true else decide (j ∈ s.available_regular_defs.keys)) ∧
      (∀ j, t.map (fun t => decide (j ∈ t.keys)) = if j = n then (if strong then (known s n).strong.map fun _ => true else (known s n).strong)
        else s.strong_regular_defs.map fun t => decide (j ∈ t.keys)) ∧
      ∀ j, decide (j ∈ c.keys) = if j = n then false else decide (j ∈ s.replaced_commons.keys) := by
  obtain ⟨_,a,ran,_,names⟩ := put_ok s.available_regular_defs n
  unfold bald_layout_dyn_demand.DemandState.define_regular
  rw [ran]
  obtain ⟨_,m,gone,table⟩ := out (S := core.hash.BuildHasherDefault bald_name_table.KeyedHasher) (H := bald_name_table.KeyedHasher)
    (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
    (core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher bald_name_table.KeyedHasher.Insts.CoreDefaultDefault bald_name_table.KeyedHasher.Insts.CoreHashHasher)
    (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash) s.unresolved n
  obtain ⟨_,c,less,fewer⟩ := dropped (S := core.hash.BuildHasherDefault bald_name_table.KeyedHasher) (H := bald_name_table.KeyedHasher)
    (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
    (core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher bald_name_table.KeyedHasher.Insts.CoreDefaultDefault bald_name_table.KeyedHasher.Insts.CoreHashHasher)
    (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash) s.replaced_commons n
  cases strong with
  | false =>
    refine ⟨m,s.strong_regular_defs,a,c,by simp [less,gone],table,names_put names,fun j => ?_,names_gone fewer⟩
    by_cases h : j = n <;> simp [h,known]
  | true =>
    cases was : s.strong_regular_defs with
    | none =>
      refine ⟨m,none,a,c,by simp [less,gone],table,names_put names,fun j => ?_,names_gone fewer⟩
      simp [known,was]
    | some t =>
      obtain ⟨_,t',more,_,names'⟩ := put_ok t n
      refine ⟨m,some t',a,c,by simp [more,less,gone],table,names_put names,fun j => ?_,names_gone fewer⟩
      by_cases h : j = n <;> simp [h,known,was,names']

open Classical in
/-- An event succeeds, and changes what Bald knows of its own name as `Known.after` says, and nothing about another name or about the libraries. -/
theorem applied (event : RegularEvent) (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (s : DemandState (σ := σ)) (defined : Option Bool) (provided : Bool)
    (r : bald_input_types.DsoId → Option Bool) (answered : Answered dsos s defined provided r event) (room : ∀ l, s.default_versions = some l → l.val.length < Std.Usize.max) :
    ∃ m t a c v, selection.apply_regular_event event dsos s defined =
        ok { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, replaced_commons := c, default_versions := v } ∧
      (∀ n, known { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, replaced_commons := c, default_versions := v } n =
        if n = about event then (known s (about event)).after provided ((s.kept.val.findSome? r).getD false) event else known s n) ∧
      (Listed s → Listed { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, replaced_commons := c, default_versions := v }) := by
  have own {n : Slice Std.U8} {k : Known} (h : k = known s n) (j) : known s j = if j = n then k else known s j := by
    split
    · next e => rw [e,h]
    · rfl
  have own_ {α : Type} (f : Slice Std.U8 → α) {n} (j) : f j = if j = n then f n else f j := by
    split
    · next e => rw [e]
    · rfl
  have def_ (n : Slice Std.U8) (strong : Bool) (k : Known) (is : k = ⟨true,if strong then (known s n).strong.map fun _ => true else (known s n).strong,false,none⟩) :
      ∃ m t a c v, s.define_regular n strong = ok { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, replaced_commons := c, default_versions := v } ∧
        (∀ j, known { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, replaced_commons := c, default_versions := v } j = if j = n then k else known s j) ∧
        (Listed s → Listed { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, replaced_commons := c, default_versions := v }) := by
    subst is
    obtain ⟨m,t,a,c,ran,table,names,strong_,replaced⟩ := define_ok s n strong
    exact ⟨m,t,a,c,s.default_versions,ran,known_of table names strong_ replaced,Listed.fewer table⟩
  unfold selection.apply_regular_event
  cases event with
  | Demand n diagnostic =>
    simp only [has]
    by_cases there : n ∈ s.available_regular_defs.keys
    · refine ⟨s.unresolved,s.strong_regular_defs,s.available_regular_defs,s.replaced_commons,s.default_versions,by simp [there],own ?_,id⟩
      simp [Known.after,known,there,about]
    · have b1 : core.option.Option.unwrap_or_else selection.apply_regular_event.closure.Insts.CoreOpsFunctionFnOnceTupleBool defined (s,dsos,n) = ok provided := by
        have := answered there
        cases defined with
        | none => exact this
        | some b => exact congrArg ok this
      cases provided with
      | true =>
        refine ⟨s.unresolved,s.strong_regular_defs,s.available_regular_defs,s.replaced_commons,s.default_versions,by simp [there,b1],own ?_,id⟩
        simp [Known.after,about]
      | false =>
        obtain ⟨back,ran,gives⟩ := demand_ok s n room
        obtain ⟨m,v,is,table,listed⟩ := gives { (look s.unresolved n).getD Demand.nothing with
          regular := true, regular_diagnostic := ((look s.unresolved n).getD Demand.nothing).regular_diagnostic || diagnostic }
        rw [is] at listed
        have k : (known s (about (.Demand n diagnostic))).after false ((s.kept.val.findSome? r).getD false) (.Demand n diagnostic) =
            ⟨(known s n).defined,(known s n).strong,(known s n).replaced,some { (look s.unresolved n).getD Demand.nothing with
              regular := true, regular_diagnostic := ((look s.unresolved n).getD Demand.nothing).regular_diagnostic || diagnostic }⟩ := by
          have : (known s n).defined = false := by simp [known,there]
          simp only [about,Known.after,this,Bool.or_self,Bool.false_eq_true,ite_false]; rfl
        rw [k]
        exact ⟨m,s.strong_regular_defs,s.available_regular_defs,s.replaced_commons,v,by simp [there,b1,ran,is],
          known_of table (own_ fun j => decide (j ∈ s.available_regular_defs.keys)) (own_ fun j => s.strong_regular_defs.map fun t => decide (j ∈ t.keys))
            (own_ fun j => decide (j ∈ s.replaced_commons.keys)),listed⟩
  | Definition n => exact def_ n true _ rfl
  | ScriptDefinition n => exact def_ n true _ rfl
  | WeakDefinition n => exact def_ n false _ rfl
  | CommonDefinition n =>
    have asks : core.option.Option.is_some_and
          selection.apply_regular_event.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3HashSetShared4SliceU8BuildHasherDefaultKeyedHasherGlobalBool
          s.strong_regular_defs n = ok (decide ((known s n).strong = some true)) := by
      cases was : s.strong_regular_defs with
      | none => simp [known,was]
      | some t => refine (has t n).trans ?_; simp [known,was]
    by_cases there : (known s n).strong = some true ∨ (known s n).replaced = true
    · refine ⟨s.unresolved,s.strong_regular_defs,s.available_regular_defs,s.replaced_commons,s.default_versions,?_,own ?_,id⟩
      · refine (Straight.pass rfl _).trans ((Straight.pass asks _).trans ?_)
        by_cases strong_ : (known s n).strong = some true
        · simp [strong_]
        · have : n ∈ s.replaced_commons.keys := by simpa [known] using there.resolve_left strong_
          simp [strong_,has,this]
      · simp only [about,Known.after,there,ite_true]
    · obtain ⟨no,no'⟩ := not_or.mp there
      have free : n ∉ s.replaced_commons.keys := by simpa [known] using no'
      have k (data : Bool) : (known s (about (.CommonDefinition n))).after provided data (.CommonDefinition n) =
          if !(known s n).defined && data then ⟨true,(known s n).strong,true,none⟩ else
            ⟨true,(known s n).strong,false,some { (look s.unresolved n).getD Demand.nothing with
              regular := false, regular_diagnostic := false, dso := false, common := true }⟩ := by
        simp only [about,Known.after,there,ite_false]; rfl
      rw [k]
      have hold (j) : decide (j ∈ s.replaced_commons.keys) = if j = n then false else decide (j ∈ s.replaced_commons.keys) := by
        by_cases h : j = n
        · simp [h,free]
        · simp [h]
      -- The common storage is in force.
      have open_ (a : std.collections.hash.set.HashSet (Slice Std.U8)) (names : ∀ j, j ∈ a.keys ↔ j = n ∨ j ∈ s.available_regular_defs.keys) :
          ∃ m v, (do
              let (d,back) ← bald_layout_dyn_demand.DemandState.demand { s with available_regular_defs := a } n
              ok (back { d with regular := false, regular_diagnostic := false, dso := false, common := true })) =
            ok { s with unresolved := m, available_regular_defs := a, default_versions := v } ∧
          (∀ j, known { s with unresolved := m, available_regular_defs := a, default_versions := v } j =
            if j = n then ⟨true,(known s n).strong,false,some { (look s.unresolved n).getD Demand.nothing with
              regular := false, regular_diagnostic := false, dso := false, common := true }⟩ else known s j) ∧
          (Listed s → Listed { s with unresolved := m, available_regular_defs := a, default_versions := v }) := by
        obtain ⟨back,ran,gives⟩ := demand_ok { s with available_regular_defs := a } n room
        obtain ⟨m,v,is,table,listed⟩ := gives { (look s.unresolved n).getD Demand.nothing with
          regular := false, regular_diagnostic := false, dso := false, common := true }
        rw [is] at listed
        exact ⟨m,v,(Straight.pass ran _).trans (congrArg ok is),
          known_of table (names_put names) (own_ fun j => s.strong_regular_defs.map fun t => decide (j ∈ t.keys)) hold,listed⟩
      obtain ⟨b,a,ran,new,names⟩ := put_ok s.available_regular_defs n
      by_cases defined_ : n ∈ s.available_regular_defs.keys
      · obtain ⟨m,v,is,says_,listed⟩ := open_ a names
        refine ⟨m,s.strong_regular_defs,a,s.replaced_commons,v,?_,?_,listed⟩
        · refine (Straight.pass rfl _).trans ((Straight.pass asks _).trans ?_)
          simp only [no,decide_false,Bool.false_eq_true,ite_false]
          refine (Straight.pass (has _ _) _).trans ?_
          simp only [free,decide_false,Bool.false_eq_true,ite_false]
          refine (Straight.pass ran _).trans ?_
          have b_ : b = false := by simp [new,defined_]
          subst b_
          exact (Straight.pass rfl _).trans is
        · have : (!(known s n).defined && ((s.kept.val.findSome? r).getD false)) = false := by simp [known,defined_]
          rw [this]; exact says_
      · obtain ⟨rest,find⟩ := first_ok s.kept r (answered fun t is h => no (by simp [known,is,h]))
        have b_ : b = true := by simp [new,defined_]
        subst b_
        have start : (do
            let i ← core.slice.Slice.iter (alloc.vec.Vec.deref s.kept)
            let m ← core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorSliceIter bald_input_types.DsoId)
              selection.apply_regular_event.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3DsoIdShared4SharedObject i dsos
            let (o,_) ← core.iter.traits.iterator.Iterator.find_map.default
              (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter bald_input_types.DsoId)
                selection.apply_regular_event.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3DsoIdShared4SharedObject)
              selection.apply_regular_event.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3SharedObjectOptionBool m n
            ok (core.option.Option.unwrap_or o false)) = ok ((s.kept.val.findSome? r).getD false) := by
          refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass find _).trans ?_))
          cases s.kept.val.findSome? r <;> rfl
        have up {f : Bool → Result (DemandState (σ := σ))} {x} (h : f ((s.kept.val.findSome? r).getD false) = x) : (do
            let supplied ← if true = true then (do
              let i ← core.slice.Slice.iter (alloc.vec.Vec.deref s.kept)
              let m ← core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorSliceIter bald_input_types.DsoId)
                selection.apply_regular_event.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3DsoIdShared4SharedObject i dsos
              let (o,_) ← core.iter.traits.iterator.Iterator.find_map.default
                (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter bald_input_types.DsoId)
                  selection.apply_regular_event.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3DsoIdShared4SharedObject)
                selection.apply_regular_event.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3SharedObjectOptionBool m n
              ok (core.option.Option.unwrap_or o false)) else ok false
            f supplied) = x := by
          rw [ite_eq_left rfl]; exact (Straight.pass start _).trans h
        have fresh : (known s n).defined = false := by simp [known,defined_]
        rw [fresh]
        cases data : (s.kept.val.findSome? r).getD false with
        | false =>
          obtain ⟨m,v,is,says_,listed⟩ := open_ a names
          refine ⟨m,s.strong_regular_defs,a,s.replaced_commons,v,?_,says_,listed⟩
          refine (Straight.pass rfl _).trans ((Straight.pass asks _).trans ?_)
          simp only [no,decide_false,Bool.false_eq_true,ite_false]
          refine (Straight.pass (has _ _) _).trans ?_
          simp only [free,decide_false,Bool.false_eq_true,ite_false]
          refine (Straight.pass ran _).trans (up ?_)
          rw [data]
          exact is
        | true =>
          obtain ⟨_,c,more,_,replaced⟩ := put_ok s.replaced_commons n
          obtain ⟨_,m,gone,table⟩ := out (S := core.hash.BuildHasherDefault bald_name_table.KeyedHasher) (H := bald_name_table.KeyedHasher)
            (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
            (core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher bald_name_table.KeyedHasher.Insts.CoreDefaultDefault bald_name_table.KeyedHasher.Insts.CoreHashHasher)
            (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash) s.unresolved n
          refine ⟨m,s.strong_regular_defs,a,c,s.default_versions,?_,
            known_of table (names_put names) (own_ fun j => s.strong_regular_defs.map fun t => decide (j ∈ t.keys)) (names_put replaced),Listed.fewer table⟩
          refine (Straight.pass rfl _).trans ((Straight.pass asks _).trans ?_)
          simp only [no,decide_false,Bool.false_eq_true,ite_false]
          refine (Straight.pass (has _ _) _).trans ?_
          simp only [free,decide_false,Bool.false_eq_true,ite_false]
          refine (Straight.pass ran _).trans (up ?_)
          rw [data]
          exact (Straight.pass more _).trans (Straight.pass gone _)

#print axioms applied

end bald_layout_dyn_select
