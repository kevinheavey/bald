import ResolveDsoCommons
import PartialLoop
import ForLoops

/-! The map from names to their events: which name has some, and how a list for a name changes. -/
open Aeneas Aeneas.Std Result PartialLoop
open std.collections.hash.map (HashMap)
namespace GrownEvents
open bald_resolve_dso_commons
open bald_input_types (GlobalId)

abbrev Ev := Std.Usize × Std.Usize × lld.Event
abbrev Events := HashMap GlobalId (alloc.vec.Vec Ev)

/-- The events of a name, if the map has it. -/
def heard (m : Events) (k : Std.U32) : Option (List Ev) := (m.entries.find? fun e => decide (k = e.1)).map (·.2.val)

/-- Each name is there once. -/
def Once (m : Events) : Prop := (m.entries.map (·.1)).Nodup

theorem same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem equal (q x : Std.U32) : GlobalId.Insts.CoreCmpEq.partialEqInst.eq q x = ok (decide (q = x)) := rfl

theorem heard_some {m : Events} (once : Once m) {k : Std.U32} {l : List Ev} : heard m k = some l ↔ ∃ v, (k,v) ∈ m.entries ∧ v.val = l := by
  obtain ⟨es⟩ := m
  simp only [heard,Once] at *
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨j,v⟩ := e
    simp only [List.map_cons,List.nodup_cons] at once
    by_cases is : k = j
    · subst is
      have no : ∀ w, (k,w) ∉ es := fun w mem => once.1 (List.mem_map_of_mem (f := (·.1)) mem)
      simp [no,eq_comm]
    · simp only [List.find?_cons,is,decide_false,List.mem_cons,Prod.mk.injEq,false_and,false_or]
      exact ih once.2

theorem heard_none {m : Events} {k : Std.U32} : heard m k = none ↔ k ∉ m.entries.map (·.1) := by
  simp only [heard,Option.map_eq_none_iff,List.find?_eq_none,decide_eq_true_eq,List.mem_map,not_exists,not_and]
  exact ⟨fun h e mem is => h e mem is.symm,fun h e mem is => h e mem is.symm⟩

/-- A name gets an empty list, unless it has one. -/
theorem opened {m : Events} {g : GlobalId} {e : std.collections.hash.map.Entry GlobalId (alloc.vec.Vec Ev)} {back v back'}
    (entry : m.entry GlobalId.Insts.CoreCmpEq g = ok (e,back))
    (value : std.collections.hash.map.EntryAKVGlobal.or_default (alloc.vec.Vec.Insts.CoreDefaultDefault Ev) e = ok (v,back')) (once : Once m) :
    Once (back (back' v)) ∧ ∀ k, heard (back (back' v)) k = if k = g then some ((heard m g).getD []) else heard m k := by
  obtain ⟨es⟩ := m
  unfold HashMap.entry at entry
  rw [std.collections.hash.map.place.spec _ g es (equal g),bind_tc_ok] at entry
  cases same entry
  obtain ⟨fresh,made,value⟩ := bound value
  cases same made
  cases found : es.findIdx? (fun e => decide (g = e.1)) with
  | none =>
    simp only [found] at value
    cases same value
    have no : ∀ e ∈ es, ¬g = e.1 := by simpa using found
    have none_ : es.find? (fun e => decide (g = e.1)) = none := by simpa using no
    refine ⟨?_,fun k => ?_⟩
    · simp only [Once,std.collections.hash.map.Entry.entries,List.map_cons,List.nodup_cons]
      refine ⟨fun mem => ?_,once⟩
      obtain ⟨e,mem,is⟩ := List.mem_map.mp mem
      exact no e mem is.symm
    · by_cases is : k = g
      · subst is; simp [heard,std.collections.hash.map.Entry.entries,none_]
      · simp [heard,std.collections.hash.map.Entry.entries,is]
  | some n =>
    obtain ⟨lt,here,_⟩ := List.findIdx?_eq_some_iff_getElem.1 found
    have key : g = es[n].1 := by simpa using here
    simp only [found,std.collections.hash.map.Entry.or_insert,List.getElem?_eq_getElem lt] at value
    cases same value
    have still : es.set n (es[n].1,es[n].2) = es := by simp
    simp only [std.collections.hash.map.Entry.entries]
    refine ⟨by rw [still]; exact once,fun k => ?_⟩
    rw [still]
    split
    · rename_i is
      subst is
      have : (es.find? fun e => decide (k = e.1)) ≠ none := by
        simp only [ne_eq,List.find?_eq_none,not_forall]
        exact ⟨es[n],List.getElem_mem lt,by rw [← key]; simp⟩
      obtain ⟨x,is⟩ := Option.ne_none_iff_exists'.mp this
      simp [heard,is]
    · rfl

private theorem walked (g : Std.U32) : ∀ (es : List (GlobalId × alloc.vec.Vec Ev)) {o back},
    bald_resolve_dso_commons.std.collections.hash.map.HashMap.get_mut.go (core.borrow.Borrow.Blanket GlobalId) GlobalId.Insts.CoreCmpEq g es = ok (o,back) →
    o.map (·.val) = heard ⟨es⟩ g ∧ (∀ x, (back x).map (·.1) = es.map (·.1)) ∧ back o = es ∧ (o = none → back none = es) ∧
      ∀ w, o ≠ none → ∀ k, heard ⟨back (some w)⟩ k = if k = g then some w.val else heard ⟨es⟩ k := by
  intro es
  induction es with
  | nil => intro o back run; cases same run; simp [heard]
  | cons e es ih =>
    obtain ⟨j,v⟩ := e
    intro o back run
    unfold bald_resolve_dso_commons.std.collections.hash.map.HashMap.get_mut.go at run
    obtain ⟨j',is,run⟩ := bound run
    cases same is
    obtain ⟨b,is,run⟩ := bound run
    rw [equal] at is
    cases same is
    by_cases eq : g = j
    · subst eq
      simp only [decide_true,ite_true] at run
      cases same run
      refine ⟨by simp [heard],fun x => by simp,by simp,fun (no : some v = none) => absurd no (by simp),fun w _ k => ?_⟩
      by_cases is : k = g
      · subst is; simp [heard]
      · simp [heard,is]
    · simp only [eq,decide_false,Bool.false_eq_true,ite_false] at run
      obtain ⟨⟨o',back'⟩,rest,run⟩ := bound run
      cases same run
      obtain ⟨one,two,three,four,five⟩ := ih rest
      refine ⟨by rw [one]; simp [heard,eq],fun x => by simp [two],by simp [three],fun no => by simp [four no],fun w some_ k => ?_⟩
      have := five w some_ k
      by_cases is : k = j
      · subst is
        have : ¬k = g := fun h => eq h.symm
        simp [heard,this]
      · simpa [heard,is] using this

/-- Looking up the list of a name, to change it. -/
theorem found {m : Events} {g : GlobalId} {o back}
    (run : bald_resolve_dso_commons.std.collections.hash.map.HashMap.get_mut GlobalId.Insts.CoreCmpEq GlobalId.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket GlobalId) GlobalId.Insts.CoreHashHash GlobalId.Insts.CoreCmpEq m g = ok (o,back)) (once : Once m) :
    o.map (·.val) = heard m g ∧ (∀ x, Once (back x)) ∧ back o = m ∧ (o = none → back none = m) ∧
      ∀ w, o ≠ none → ∀ k, heard (back (some w)) k = if k = g then some w.val else heard m k := by
  unfold bald_resolve_dso_commons.std.collections.hash.map.HashMap.get_mut at run
  obtain ⟨⟨o',back'⟩,walk,run⟩ := bound run
  cases same run
  obtain ⟨one,two,three,four,five⟩ := walked g _ walk
  exact ⟨one,fun x => by unfold Once; rw [two]; exact once,by simp only [three],fun no => by simp only [four no],five⟩

#print axioms opened
#print axioms found
end GrownEvents
