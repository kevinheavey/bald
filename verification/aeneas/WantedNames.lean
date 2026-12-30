import LayoutDynSelect
import IteratorStream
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
  /-- What still asks for it. -/
  asks : Option Demand

/-- A name for a default version, as `name@@V`. -/
def Versioned (n : Slice Std.U8) : Prop := [64#u8,64#u8] <:+: n.val

open Classical in
noncomputable def known (s : DemandState (σ := σ)) (n : Slice Std.U8) : Known :=
  ⟨decide (n ∈ s.available_regular_defs.keys),s.strong_regular_defs.map fun t => decide (n ∈ t.keys),look s.unresolved n⟩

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
A definition ends the demand. A common one becomes a demand of its own kind, unless a kept library has data for it (`replaced`). -/
def Known.after (k : Known) (provided replaced : Bool) : RegularEvent → Known
  | .Demand _ diagnostic => if k.defined || provided then k else
    { k with asks := some { k.asks.getD Demand.nothing with regular := true, regular_diagnostic := (k.asks.getD Demand.nothing).regular_diagnostic || diagnostic } }
  | .Definition _ | .ScriptDefinition _ => ⟨true,k.strong.map fun _ => true,none⟩
  | .WeakDefinition _ => ⟨true,k.strong,none⟩
  | .CommonDefinition _ => if k.strong = some true then k else
    { k with defined := true, asks := if replaced then none else some { k.asks.getD Demand.nothing with regular := false, regular_diagnostic := false, dso := false, common := true } }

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
theorem put (s : std.collections.hash.set.HashSet (Slice Std.U8)) (n : Slice Std.U8) :
    ∃ b t, std.collections.hash.set.HashSet.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) s n = ok (b,t) ∧
      ∀ j, j ∈ t.keys ↔ j = n ∨ j ∈ s.keys := by
  refine ⟨_,_,std.collections.hash.set.HashSet.insert.spec _ s n fun y => same_text y n,fun j => ?_⟩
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

/-- Whether library `id` has data for the common name `n`. -/
def Replaces (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (n : Slice Std.U8) (id : bald_input_types.DsoId) (r : Bool) : Prop :=
  ∃ l o, dsos.val[id.val]? = some l ∧ l.definition n = ok o ∧ match o with | none => r = false | some d => l.displaces_common d = ok r

theorem read_all : ∀ l : List bald_input_types.DsoId, IteratorStream.Reads
    (std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK bald_input_types.DsoId).next l l
  | [] => .nil (j := []) rfl
  | _ :: l => .cons rfl (read_all l)

theorem replaced {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {n} {used : List bald_input_types.DsoId} (r : bald_input_types.DsoId → Bool)
    (each : ∀ id ∈ used, Replaces dsos n id (r id)) :
    ∃ rest, core.iter.traits.iterator.Iterator.any.default (std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK bald_input_types.DsoId)
      selection.apply_regular_event.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3DsoIdBool used (dsos,n) = ok (used.any r,rest) := by
  obtain ⟨j,h⟩ := IteratorStream.findOn (std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK bald_input_types.DsoId)
    selection.apply_regular_event.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3DsoIdBool (dsos,n) r (read_all used) fun id there => by
      obtain ⟨l,o,at_,def_,says_⟩ := each id there
      simp only [selection.apply_regular_event.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3DsoIdBool.call_mut]
      have index : Slice.index_usize dsos (UScalar.cast .Usize id) = ok l := by
        simp [Slice.index_usize,at_]
      refine (Straight.pass rfl _).trans ((Straight.pass index _).trans ((Straight.pass def_ _).trans ?_))
      cases o with
      | none => rw [says_]; exact Straight.pass rfl _
      | some d => exact Straight.pass says_ _
  refine ⟨j,?_⟩
  simp [core.iter.traits.iterator.Iterator.any.default,h,List.isSome_find?]

/-- What Bald must know before an event: whether a kept library provides the name, unless a file defines it, and which of them have data for a common one. -/
def Answered (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (s : DemandState (σ := σ)) (defined : Option Bool) (provided : Bool) (r : bald_input_types.DsoId → Bool) :
    RegularEvent → Prop
  | .Demand n _ => n ∉ s.available_regular_defs.keys → match defined with | some b => b = provided | none => bald_layout_dyn_demand.provided.DemandState.is_provided s dsos n = ok provided
  | .CommonDefinition n => (∀ t, s.strong_regular_defs = some t → n ∉ t.keys) → ∀ id ∈ s.used_dsos.keys, Replaces dsos n id (r id)
  | _ => True

omit [ForeignCalls σ] in
open Classical in
/-- What the state says after a change of the sets and of the table. -/
theorem known_of {s : DemandState (σ := σ)} {m t a v} {n : Slice Std.U8} {k : Known}
    (table : ∀ j, look m j = if j = n then k.asks else look s.unresolved j) (names : ∀ j, decide (j ∈ a.keys) = if j = n then k.defined else decide (j ∈ s.available_regular_defs.keys))
    (strong : ∀ j, t.map (fun t => decide (j ∈ t.keys)) = if j = n then k.strong else s.strong_regular_defs.map fun t => decide (j ∈ t.keys)) (j : Slice Std.U8) :
    known { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, default_versions := v } j = if j = n then k else known s j := by
  unfold known
  simp only [table,names,strong]
  split <;> rfl

omit [ForeignCalls σ] in
open Classical in
theorem names_put {a a' : std.collections.hash.set.HashSet (Slice Std.U8)} {n} (at_ : ∀ j, j ∈ a'.keys ↔ j = n ∨ j ∈ a.keys) (j : Slice Std.U8) :
    decide (j ∈ a'.keys) = if j = n then true else decide (j ∈ a.keys) := by
  by_cases h : j = n <;> simp [at_,h]

omit [ForeignCalls σ] in
open Classical in
/-- Fewer demands need no new entry in the list. -/
theorem Listed.fewer {s : DemandState (σ := σ)} {m t a} {n : Slice Std.U8} (at_ : ∀ j, look m j = if j = n then none else look s.unresolved j) (h : Listed s) :
    Listed { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a } := by
  intro l is j versioned asked
  have asked : (look m j).isSome = true := asked
  rw [at_] at asked
  by_cases e : j = n
  · rw [ite_eq_left e] at asked; cases asked
  · rw [ite_eq_right e] at asked; exact h l is j versioned asked

omit [ForeignCalls σ] in
open Classical in
theorem define_ok (s : DemandState (σ := σ)) (n : Slice Std.U8) (strong : Bool) :
    ∃ m t a, s.define_regular n strong = ok { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a } ∧
      (∀ j, look m j = if j = n then none else look s.unresolved j) ∧ (∀ j, decide (j ∈ a.keys) = if j = n then true else decide (j ∈ s.available_regular_defs.keys)) ∧
      ∀ j, t.map (fun t => decide (j ∈ t.keys)) = if j = n then (if strong then (known s n).strong.map fun _ => true else (known s n).strong)
        else s.strong_regular_defs.map fun t => decide (j ∈ t.keys) := by
  obtain ⟨_,a,ran,names⟩ := put s.available_regular_defs n
  unfold bald_layout_dyn_demand.DemandState.define_regular
  rw [ran]
  obtain ⟨_,m,gone,table⟩ := out (S := core.hash.BuildHasherDefault bald_name_table.KeyedHasher) (H := bald_name_table.KeyedHasher)
    (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
    (core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher bald_name_table.KeyedHasher.Insts.CoreDefaultDefault bald_name_table.KeyedHasher.Insts.CoreHashHasher)
    (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash) s.unresolved n
  cases strong with
  | false =>
    refine ⟨m,s.strong_regular_defs,a,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass gone _)),table,names_put names,fun j => ?_⟩
    by_cases h : j = n <;> simp [h,known]
  | true =>
    cases was : s.strong_regular_defs with
    | none =>
      refine ⟨m,none,a,by simp [gone],table,names_put names,fun j => ?_⟩
      simp [known,was]
    | some t =>
      obtain ⟨_,t',more,names'⟩ := put t n
      refine ⟨m,some t',a,by simp [more,gone],
        table,names_put names,fun j => ?_⟩
      by_cases h : j = n <;> simp [h,known,was,names']

open Classical in
/-- An event succeeds, and changes what Bald knows of its own name as `Known.after` says, and nothing about another name or about the libraries. -/
theorem applied (event : RegularEvent) (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (s : DemandState (σ := σ)) (defined : Option Bool) (provided : Bool)
    (r : bald_input_types.DsoId → Bool) (answered : Answered dsos s defined provided r event) (room : ∀ l, s.default_versions = some l → l.val.length < Std.Usize.max) :
    ∃ m t a v, selection.apply_regular_event event dsos s defined =
        ok { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, default_versions := v } ∧
      (∀ n, known { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, default_versions := v } n =
        if n = about event then (known s (about event)).after provided (s.used_dsos.keys.any r) event else known s n) ∧
      (Listed s → Listed { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, default_versions := v }) := by
  have own {n : Slice Std.U8} {k : Known} (h : k = known s n) (j) : known s j = if j = n then k else known s j := by
    split
    · next e => rw [e,h]
    · rfl
  have own_ {α : Type} (f : Slice Std.U8 → α) {n} (j) : f j = if j = n then f n else f j := by
    split
    · next e => rw [e]
    · rfl
  have def_ (n : Slice Std.U8) (strong : Bool) (k : Known) (is : k = ⟨true,if strong then (known s n).strong.map fun _ => true else (known s n).strong,none⟩) :
      ∃ m t a v, s.define_regular n strong = ok { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, default_versions := v } ∧
        (∀ j, known { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, default_versions := v } j = if j = n then k else known s j) ∧
        (Listed s → Listed { s with unresolved := m, strong_regular_defs := t, available_regular_defs := a, default_versions := v }) := by
    subst is
    obtain ⟨m,t,a,ran,table,names,strong_⟩ := define_ok s n strong
    exact ⟨m,t,a,s.default_versions,ran,known_of table names strong_,Listed.fewer table⟩
  unfold selection.apply_regular_event
  cases event with
  | Demand n diagnostic =>
    simp only [has]
    by_cases there : n ∈ s.available_regular_defs.keys
    · refine ⟨s.unresolved,s.strong_regular_defs,s.available_regular_defs,s.default_versions,by simp [there],own ?_,id⟩
      simp [Known.after,known,there,about]
    · have b1 : core.option.Option.unwrap_or_else selection.apply_regular_event.closure.Insts.CoreOpsFunctionFnOnceTupleBool defined (s,dsos,n) = ok provided := by
        have := answered there
        cases defined with
        | none => exact this
        | some b => exact congrArg ok this
      cases provided with
      | true =>
        refine ⟨s.unresolved,s.strong_regular_defs,s.available_regular_defs,s.default_versions,by simp [there,b1],own ?_,id⟩
        simp [Known.after,about]
      | false =>
        obtain ⟨back,ran,gives⟩ := demand_ok s n room
        obtain ⟨m,v,is,table,listed⟩ := gives { (look s.unresolved n).getD Demand.nothing with
          regular := true, regular_diagnostic := ((look s.unresolved n).getD Demand.nothing).regular_diagnostic || diagnostic }
        rw [is] at listed
        have k : (known s (about (.Demand n diagnostic))).after false (s.used_dsos.keys.any r) (.Demand n diagnostic) =
            ⟨(known s n).defined,(known s n).strong,some { (look s.unresolved n).getD Demand.nothing with
              regular := true, regular_diagnostic := ((look s.unresolved n).getD Demand.nothing).regular_diagnostic || diagnostic }⟩ := by
          have : (known s n).defined = false := by simp [known,there]
          simp only [about,Known.after,this,Bool.or_self,Bool.false_eq_true,ite_false]; rfl
        rw [k]
        exact ⟨m,s.strong_regular_defs,s.available_regular_defs,v,by simp [there,b1,ran,is],
          known_of table (own_ fun j => decide (j ∈ s.available_regular_defs.keys)) (own_ fun j => s.strong_regular_defs.map fun t => decide (j ∈ t.keys)),listed⟩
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
    by_cases there : (known s n).strong = some true
    · refine ⟨s.unresolved,s.strong_regular_defs,s.available_regular_defs,s.default_versions,?_,own ?_,id⟩
      · refine (Straight.pass rfl _).trans ((Straight.pass asks _).trans ?_); simp [there]
      · simp [Known.after,about,there]
    · obtain ⟨rest,any⟩ := replaced r (answered fun t is h => there (by simp [known,is,h]))
      obtain ⟨_,a,grew,names⟩ := put s.available_regular_defs n
      obtain ⟨back,ran,gives⟩ := demand_ok { s with available_regular_defs := a } n room
      obtain ⟨m,v,is,table,listed⟩ := gives { (look s.unresolved n).getD Demand.nothing with
        regular := false, regular_diagnostic := false, dso := false, common := !s.used_dsos.keys.any r }
      rw [is] at listed
      have k : (known s (about (.CommonDefinition n))).after provided (s.used_dsos.keys.any r) (.CommonDefinition n) =
          ⟨true,(known s n).strong,if s.used_dsos.keys.any r then none else some { (look s.unresolved n).getD Demand.nothing with
            regular := false, regular_diagnostic := false, dso := false, common := true }⟩ := by
        simp only [about,Known.after,there,ite_false]; rfl
      rw [k]
      cases data : s.used_dsos.keys.any r with
      | false =>
        rw [data] at is table any
        refine ⟨m,s.strong_regular_defs,a,v,?_,known_of table (names_put names) (own_ fun j => s.strong_regular_defs.map fun t => decide (j ∈ t.keys)),listed⟩
        refine (Straight.pass rfl _).trans ((Straight.pass asks _).trans ?_)
        simp only [there,decide_false,Bool.false_eq_true,ite_false]
        refine (Straight.pass grew _).trans ((Straight.pass rfl _).trans ((Straight.pass any _).trans ((Straight.pass ran _).trans ?_)))
        exact congrArg ok is
      | true =>
        rw [data] at is table any
        obtain ⟨_,m',gone,table'⟩ := out (S := core.hash.BuildHasherDefault bald_name_table.KeyedHasher) (H := bald_name_table.KeyedHasher)
          (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
          (core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher bald_name_table.KeyedHasher.Insts.CoreDefaultDefault bald_name_table.KeyedHasher.Insts.CoreHashHasher)
          (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash) m n
        have table'' (j) : look m' j = if j = n then none else look s.unresolved j := by
          rw [table',table]; split <;> rfl
        refine ⟨m',s.strong_regular_defs,a,v,?_,known_of table'' (names_put names) (own_ fun j => s.strong_regular_defs.map fun t => decide (j ∈ t.keys)),
          fun h => Listed.fewer (s := { s with unresolved := m, available_regular_defs := a, default_versions := v }) table' (listed h)⟩
        refine (Straight.pass rfl _).trans ((Straight.pass asks _).trans ?_)
        simp only [there,decide_false,Bool.false_eq_true,ite_false]
        refine (Straight.pass grew _).trans ((Straight.pass rfl _).trans ((Straight.pass any _).trans ((Straight.pass ran _).trans ?_)))
        change (do
          let state1 := back { (look s.unresolved n).getD Demand.nothing with regular := false, regular_diagnostic := false, dso := false, common := !true }
          let (_,hm) ← std.collections.hash.map.HashMap.remove (S := core.hash.BuildHasherDefault bald_name_table.KeyedHasher) (Clause2_Hasher := bald_name_table.KeyedHasher)
            (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) _ _ (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) _ (Slice.Insts.CoreCmpEq core.cmp.EqU8)
            state1.unresolved n
          ok { state1 with unresolved := hm }) = _
        rw [is]
        exact Straight.pass gone _

#print axioms applied

end bald_layout_dyn_select
