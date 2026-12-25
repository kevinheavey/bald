import DsoSelectionPolicy
import IteratorStream
import Straight

/-! The library of an import after `--as-needed` left some libraries out, for GNU ld's rules. An import stays with its library if that one is
still there, and otherwise goes to the first that is and has the name. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator
namespace bald_dso_selection_policy
open bald_resolve_types (Global)
open bald_input_types (DsoId)
open bald_dynamic (SharedObject)
open bald_dso_definitions (DsoSym)
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
universe v w
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem passed {α : Type v} {β : Type w} {m : Result α} {f : α → Result β} {out : β} (h : Std.bind m f = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem equal {α : Type v} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- `map` with a closure that keeps its state. -/
private theorem mapped {I P T U : Type} (it : Iterator I T) (fn : core.ops.function.FnMut P T U) (p : P) {i : I} {xs : List T}
    (reads : IteratorStream.Reads it.next i xs) : ∀ {ys : List U}, List.Forall₂ (fun x y => fn.call_mut p x = ok (y,p)) xs ys →
      IteratorStream.Reads (IteratorMap it fn).next ⟨i,p⟩ ys := by
  induction reads with
  | @nil i j stop =>
    intro ys each
    cases each
    exact .nil (j := ⟨j,p⟩) (by simp [core.iter.adapters.map.Map.next,stop])
  | @cons i j x xs step _ ih =>
    intro ys each
    cases each with
    | cons one rest => exact .cons (j := ⟨j,p⟩) (by simp [core.iter.adapters.map.Map.next,step,one]) (ih rest)

/-- What `first_definition` does with a list of these libraries. `first_exact` in [DsoFirst](DsoFirst.lean) proves it. -/
def Searches (dsos : List (SharedObject (σ := σ))) (text : Slice Std.U8) (has : SharedObject (σ := σ) → Option DsoSym) : Prop :=
  ∀ (I : Type) (inst : Iterator I (DsoId × SharedObject (σ := σ))) (it : I) xs, IteratorStream.Reads inst.next it xs → (∀ x ∈ xs, x.2 ∈ dsos) →
    bald_dynamic.first_definition (core.iter.traits.collect.IntoIterator.Blanket inst) it text = ok (xs.findSome? fun x => (has x.2).map (x.1,·))

/-- The place of a library in the list. -/
def place (id : DsoId) : Nat := (show Std.U32 from id).val

/-- The library at this place does not have the name. -/
def Lacks (dsos : List (SharedObject (σ := σ))) (has : SharedObject (σ := σ) → Option DsoSym) (id : DsoId) : Prop :=
  ∀ u, dsos[place id]? = some u → has u = none

/-- The type of an import. -/
def importType (d : DsoSym) : Std.U8 := if d.sym_type = bald_elf_types.STT_GNU_IFUNC then bald_elf_types.STT_FUNC else d.sym_type

/-- The import comes from the first of the libraries `ids` that has the name, or from none if none has it. -/
def Takes (dsos : List (SharedObject (σ := σ))) (has : SharedObject (σ := σ) → Option DsoSym) (ids : List DsoId)
    (out : bald_resolve_types.DynamicSource × Std.U8 × Std.U64) : Prop :=
  ((show Std.U32 from out.1).val = 0 ∧ out.2.2 = 0#u64 ∧ ∀ id ∈ ids, Lacks dsos has id) ∨
  ∃ (k : Nat) (id : DsoId) (u : SharedObject (σ := σ)) (d : DsoSym), ids[k]? = some id ∧ dsos[place id]? = some u ∧ has u = some d ∧
    (show Std.U32 from out.1).val = place id + 1 ∧ out.2 = (importType d,d.size) ∧ ∀ j < k, ∀ x, ids[j]? = some x → Lacks dsos has x

private theorem listed (dsos : Slice (SharedObject (σ := σ))) : ∀ ids : List DsoId, (∀ id ∈ ids, place id < dsos.val.length) →
    ∃ ys : List (DsoId × SharedObject (σ := σ)), List.Forall₂ (fun x y =>
      selected_metadata.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdPairDsoIdShared6SharedObject.call_mut dsos x = ok (y,dsos)) ids ys ∧
      ys.length = ids.length ∧ ∀ (i : Nat) y, ys[i]? = some y → ids[i]? = some y.1 ∧ dsos.val[place y.1]? = some y.2 := by
  intro ids
  induction ids with
  | nil => exact fun _ => ⟨[],.nil,rfl,by simp⟩
  | cons id ids ih =>
    intro inside
    obtain ⟨ys,each,size,are⟩ := ih fun x mem => inside x (List.mem_cons_of_mem _ mem)
    have here_ := inside id (by simp)
    refine ⟨(id,dsos.val[place id]) :: ys,.cons ?_ each,by simp [size],?_⟩
    · obtain ⟨n,cast_,is⟩ : ∃ n : Std.Usize, bald_input_types.DsoId.index id = ok n ∧ n.val = place id := by
        refine ⟨UScalar.cast .Usize (show Std.U32 from id),rfl,?_⟩
        have := (show Std.U32 from id).hBounds
        simp [place]
      have read : Slice.index_usize dsos n = ok dsos.val[place id] := by
        simp [Slice.index_usize,is,here_]
      exact (Straight.pass cast_ _).trans ((Straight.pass read _).trans rfl)
    · rintro (_ | i) y at_
      · simp only [List.getElem?_cons_zero,Option.some.injEq] at at_
        subst at_
        simp [here_]
      · simpa using are i y (by simpa using at_)

/-- An import that has to look again takes the first library that is still there and has the name. -/
private theorem searched {dsos : Slice (SharedObject (σ := σ))} {retained : Slice DsoId} {text}
    {has : SharedObject (σ := σ) → Option DsoSym} (inside : ∀ id ∈ retained.val, place id < dsos.val.length) (search : Searches dsos.val text has) :
    ∃ it o, Iterator.map.default (IteratorSliceIter DsoId)
        selected_metadata.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdPairDsoIdShared6SharedObject ⟨retained,0⟩ dsos = ok it ∧
      bald_dynamic.first_definition (core.iter.traits.collect.IntoIterator.Blanket (IteratorMap (IteratorSliceIter DsoId)
        selected_metadata.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5DsoIdPairDsoIdShared6SharedObject)) it text = ok o ∧
      ((o = none ∧ ∀ id ∈ retained.val, Lacks dsos.val has id) ∨
        ∃ (k : Nat) (id : DsoId) (u : SharedObject (σ := σ)) (d : DsoSym), o = some (id,d) ∧ retained.val[k]? = some id ∧
          dsos.val[place id]? = some u ∧ has u = some d ∧ ∀ j < k, ∀ x, retained.val[j]? = some x → Lacks dsos.val has x) := by
  obtain ⟨ys,each,size,are⟩ := listed dsos retained.val inside
  have there (j : Nat) (x) (at_ : retained.val[j]? = some x) : ∃ y, ys[j]? = some y ∧ y.1 = x := by
    obtain ⟨low,_⟩ := List.getElem?_eq_some_iff.mp at_
    have low : j < ys.length := by omega
    have := (are j ys[j] (by simp [low])).1
    exact ⟨ys[j],by simp [low],Option.some.inj (this.symm.trans at_)⟩
  have lacks {y : DsoId × SharedObject (σ := σ)} {j : Nat} (at_ : ys[j]? = some y) (no : has y.2 = none) : Lacks dsos.val has y.1 := by
    intro u here_
    rw [(are j y at_).2] at here_
    cases here_
    exact no
  refine ⟨_,_,rfl,search _ _ _ ys (mapped _ _ _ (IteratorStream.slice retained) each) ?_,?_⟩
  · intro x mem
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    exact List.mem_of_getElem? (are i x at_).2
  · cases found : ys.findSome? fun x => (has x.2).map (x.1,·) with
    | none =>
      refine .inl ⟨rfl,fun id mem => ?_⟩
      obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨y,here_,rfl⟩ := there j id at_
      exact lacks here_ (by simpa using List.findSome?_eq_none_iff.mp found y (List.mem_of_getElem? here_))
    | some r =>
      obtain ⟨before,x,after,split_,is,early⟩ := List.findSome?_eq_some_iff.mp found
      obtain ⟨d,answers,rfl⟩ := Option.map_eq_some_iff.mp is
      have at_ : ys[before.length]? = some x := by simp [split_]
      refine .inr ⟨before.length,x.1,x.2,d,rfl,(are _ _ at_).1,(are _ _ at_).2,answers,fun j less z is_ => ?_⟩
      obtain ⟨y,here_,rfl⟩ := there j z is_
      refine lacks here_ ?_
      rw [split_,List.getElem?_append_left less] at here_
      simpa using early y (List.mem_of_getElem? here_)

private theorem source_exact {id : DsoId} {s} (ran : bald_resolve_types.DynamicSource.provider id = ok s) (small : place id + 1 < 2^32) :
    (show Std.U32 from s).val = place id + 1 := by
  obtain ⟨z,run,is⟩ := Straight.result (Std.U32.add_spec (x := (show Std.U32 from id)) (y := 1#u32) (by
    simp only [place] at small
    rw [show (1#u32 : Std.U32).val = 1 from rfl]
    scalar_tac))
  have more : (show Std.U32 from id) + 1#u32 = ok z := run
  unfold bald_resolve_types.DynamicSource.provider at ran
  obtain ⟨j,same,ran⟩ := passed ran
  cases equal (show ok id = ok j from same)
  first
    | (obtain ⟨n,add_,ran⟩ := passed ran
       have at_ : n = s := equal ran
       have sum : Std.U32.wrapping_add (show Std.U32 from id) 1#u32 = n := equal (show ok _ = ok n from add_)
       rw [← at_,← sum]
       have : (show Std.U32 from id).val + 1 < 4294967296 := small
       simp [U32.wrapping_add_val_eq,U32.size,U32.numBits,place]
       exact this)
    | (obtain ⟨_,_,ran⟩ := passed ran
       obtain ⟨n,add_,ran⟩ := passed ran
       have at_ : n = s := equal ran
       rw [← at_,← equal (more.symm.trans add_)]
       exact is)

private theorem type_exact {d : DsoSym} {t} (ran : bald_dso_definitions.DsoSym.import_type d = ok t) : t = importType d := by
  unfold bald_dso_definitions.DsoSym.import_type at ran
  unfold importType
  split at ran <;> (cases equal ran; simp [*])

/-- The library that the import has now, by its place. -/
def Bound (source : bald_resolve_types.DynamicSource) (id : DsoId) : Prop := (show Std.U32 from source).val = place id + 1

private theorem contains_ok (s : Slice DsoId) (x : DsoId) :
    core.slice.Slice.contains bald_input_types.DsoId.Insts.CoreCmpPartialEqDsoId s x = ok (decide (x ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons y ys ih =>
    have one : bald_input_types.DsoId.Insts.CoreCmpPartialEqDsoId.eq x y = ok (decide (x = y)) := rfl
    rw [List.anyM]
    refine (Straight.pass one _).trans ?_
    by_cases same : x = y
    · simp [same]
      rfl
    · simp [same]
      exact ih.trans (by simp)

private theorem down (x : Std.U32) (positive : 0 < x.val) : (Std.U32.wrapping_sub x 1#u32).val + 1 = x.val := by
  rw [U32.wrapping_sub_val_eq,show (1#u32 : Std.U32).val = 1 from rfl,show UScalar.size .U32 = 4294967296 by simp [U32.size,U32.numBits]]
  have low : x.val < 4294967296 := x.hBounds
  omega

private theorem retained_exact {source : bald_resolve_types.DynamicSource} {retained : Slice DsoId} {o b}
    (own : bald_resolve_types.DynamicSource.dso source = ok o)
    (there : core.option.Option.is_some_and selected_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleDsoIdBool o retained = ok b) :
    b = true ↔ ∃ id ∈ retained.val, Bound source id := by
  unfold bald_resolve_types.DynamicSource.dso at own
  by_cases zero : (show Std.U32 from source) = 0#u32
  · rw [ite_eq_left zero] at own
    cases equal own
    cases equal (show ok false = ok b from there)
    simp only [Bool.false_eq_true,false_iff,not_exists,not_and]
    intro id _ yes
    unfold Bound at yes
    rw [zero] at yes
    simp at yes
  · rw [ite_eq_right zero] at own
    obtain ⟨i,less,own⟩ := passed own
    obtain ⟨id,cast_,own⟩ := passed own
    cases equal (show ok i = ok id from cast_)
    cases equal own
    have b_ := equal ((contains_ok retained i).symm.trans there)
    have positive : 0 < (show Std.U32 from source).val := by
      by_contra no
      exact zero (UScalar.eq_of_val_eq (by simpa using no))
    have at_ : place i + 1 = (show Std.U32 from source).val := by
      obtain ⟨z,run,is,_⟩ := Straight.result (Std.U32.sub_spec (x := (show Std.U32 from source)) (y := 1#u32) (by
        rw [show (1#u32 : Std.U32).val = 1 from rfl]; omega))
      have back : z.val + 1 = (show Std.U32 from source).val := by
        rw [show (1#u32 : Std.U32).val = 1 from rfl] at is; omega
      first
        | (have same : z = i := equal (run.symm.trans less)
           rw [← same]
           exact back)
        | (have same : Std.U32.wrapping_sub (show Std.U32 from source) 1#u32 = i := equal (show ok _ = ok i from less)
           rw [← same]
           exact down _ positive)
    rw [← b_]
    simp only [decide_eq_true_eq,Bound]
    constructor
    · exact fun mem => ⟨i,mem,at_.symm⟩
    · rintro ⟨id,mem,yes⟩
      have : id = i := UScalar.eq_of_val_eq (show place id = place i by rw [yes] at at_; omega)
      rwa [← this]

/-- **An import keeps its library if that one is still there. Otherwise it goes to the first one that is and has the name.** -/
theorem reselected {dsos : Slice (SharedObject (σ := σ))} {g : Global (σ := σ)} {retained : Slice DsoId} {text source kind size weak out}
    {has : SharedObject (σ := σ) → Option DsoSym} (inside : ∀ id ∈ retained.val, place id < dsos.val.length) (few : dsos.val.length < 2^32)
    (is : g.def = .Dynamic source kind size weak) (named : bald_resolve_types.Global.impl.name g = ok text) (search : Searches dsos.val text has)
    (ran : selected_metadata dsos g retained false = ok out) :
    (∀ id ∈ retained.val, Bound source id → out = (source,kind,size)) ∧
      ((∀ id ∈ retained.val, ¬ Bound source id) → Takes dsos.val has retained.val out) := by
  unfold selected_metadata at ran
  simp only [is,Bool.false_eq_true,ite_false] at ran
  obtain ⟨o,own,ran⟩ := passed ran
  obtain ⟨b,there,ran⟩ := passed ran
  have kept : b = true ↔ ∃ id ∈ retained.val, Bound source id := retained_exact own there
  cases b with
  | true =>
    simp only [ite_true] at ran
    refine ⟨fun _ _ _ => (equal ran).symm,fun no => ?_⟩
    obtain ⟨id,mem,yes⟩ := kept.mp rfl
    exact absurd yes (no id mem)
  | false =>
    refine ⟨fun id mem yes => absurd (kept.mpr ⟨id,mem,yes⟩) (by simp),fun _ => ?_⟩
    simp only [Bool.false_eq_true,ite_false] at ran
    obtain ⟨it,o,mapped_,first_,what⟩ := searched inside search
    obtain ⟨i,start,ran⟩ := passed ran
    cases equal (show ok _ = ok i from start)
    obtain ⟨i,again,ran⟩ := passed ran
    cases equal (mapped_.symm.trans again)
    obtain ⟨n,again,ran⟩ := passed ran
    cases equal (named.symm.trans again)
    obtain ⟨r,again,ran⟩ := passed ran
    cases equal (first_.symm.trans again)
    rcases what with ⟨rfl,none_⟩ | ⟨k,id,u,d,rfl,at_,lib,yes,early⟩
    · simp only at ran
      obtain ⟨_,_,ran⟩ := passed ran
      obtain ⟨_,_,ran⟩ := passed ran
      obtain ⟨_,_,ran⟩ := passed ran
      cases equal ran
      exact .inl ⟨by simp [bald_resolve_types.DynamicSource.UNRESOLVED],rfl,none_⟩
    · simp only at ran
      obtain ⟨s,one,ran⟩ := passed ran
      obtain ⟨t,two,ran⟩ := passed ran
      cases equal ran
      have low := inside id (List.mem_of_getElem? at_)
      exact .inr ⟨k,id,u,d,at_,lib,yes,source_exact one (by omega),by rw [type_exact two],early⟩

/-- If names were bound to the first library of the list, and the libraries that are still there are in that order, then the import goes to the
first of them that has the name, whether or not its first library is one of them. -/
theorem settled {dsos : Slice (SharedObject (σ := σ))} {g : Global (σ := σ)} {retained : Slice DsoId} {text source kind size weak out}
    {has : SharedObject (σ := σ) → Option DsoSym} (inside : ∀ id ∈ retained.val, place id < dsos.val.length) (few : dsos.val.length < 2^32)
    (is : g.def = .Dynamic source kind size weak) (named : bald_resolve_types.Global.impl.name g = ok text) (search : Searches dsos.val text has)
    (order : retained.val.Pairwise fun a b => place a < place b)
    (bound : ∃ id u d, Bound source id ∧ dsos.val[place id]? = some u ∧ has u = some d ∧ (kind,size) = (importType d,d.size) ∧
      ∀ x : DsoId, place x < place id → Lacks dsos.val has x)
    (ran : selected_metadata dsos g retained false = ok out) : Takes dsos.val has retained.val out := by
  obtain ⟨keeps,looks⟩ := reselected inside few is named search ran
  obtain ⟨id,u,d,own,lib,yes,record,early⟩ := bound
  by_cases mem : id ∈ retained.val
  · rw [keeps id mem own]
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
    refine .inr ⟨k,id,u,d,at_,lib,yes,own,record,fun j less x here_ => early x ?_⟩
    obtain ⟨a,is_⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨b,was⟩ := List.getElem?_eq_some_iff.mp here_
    have := List.pairwise_iff_getElem.mp order j k b a less
    rwa [is_,was] at this
  · refine looks fun x there same => mem ?_
    have : id = x := UScalar.eq_of_val_eq (show place id = place x by unfold Bound at own same; omega)
    rwa [this]

#print axioms reselected
#print axioms settled
end bald_dso_selection_policy
