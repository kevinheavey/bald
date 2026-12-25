import DsoFirstDefinition
import DsoFirst

/-! The library that Bald takes for a name: the first one in its list that has it. This is the search without the index, which Bald builds
only for very large links. The translation leaves the types and functions of `bald-dynamic` open. `Real` puts in the ones that the entry
`dynamic` translates. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator
namespace bald_dso_first_definition
set_option maxHeartbeats 1000000

/-- `copied` changes no element. -/
theorem copied_reads {I T : Type} (it : Iterator I T) (copy : core.marker.Copy T) {i : I} {xs : List T}
    (reads : IteratorStream.Reads it.next i xs) : IteratorStream.Reads (IteratorCopied it copy).next ⟨i⟩ xs := by
  induction reads with
  | @nil i j stop => exact .nil (j := ⟨j⟩) (by simp [core.iter.adapters.copied.IteratorCopied.next,stop])
  | @cons i j x xs step _ ih => exact .cons (by simp [core.iter.adapters.copied.IteratorCopied.next,step]) ih

/-- `ys` has the elements of `xs` in order, each with its number, and the first number is `n`. -/
def Numbered {T : Type} (n : Nat) (xs : List T) (ys : List (Std.Usize × T)) : Prop :=
  ys.length = xs.length ∧ ∀ (i : Nat) y, ys[i]? = some y → y.1.val = n + i ∧ xs[i]? = some y.2

/-- `enumerate` numbers the elements, as long as the numbers fit. -/
theorem enumerate_reads {I T : Type} (it : Iterator I T) {i : I} {xs : List T} (reads : IteratorStream.Reads it.next i xs) :
    ∀ n : Std.Usize, n.val + xs.length ≤ Std.Usize.max →
      ∃ ys, Numbered n.val xs ys ∧ IteratorStream.Reads (IteratorEnumerate it).next ⟨i,n⟩ ys := by
  induction reads with
  | @nil i j stop =>
    intro n _
    exact ⟨[],⟨rfl,by simp⟩,.nil (j := ⟨j,n⟩) (by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,stop])⟩
  | @cons i j x xs step _ ih =>
    intro n fits
    simp only [List.length_cons] at fits
    obtain ⟨m,sum,is⟩ := Straight.result (Std.Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
    have is : m.val = n.val + 1 := by simpa using is
    obtain ⟨ys,numbered,rest⟩ := ih m (by omega)
    refine ⟨(n,x)::ys,⟨by simp [numbered.1],?_⟩,.cons (j := ⟨j,m⟩) (by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,sum]) rest⟩
    rintro (_ | k) y at_
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at at_
      subst at_
      simp
    · have := numbered.2 k y (by simpa using at_)
      exact ⟨by omega,by simpa using this.2⟩

section
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Without an index, Bald asks `first_definition` about all libraries in their order, each with its place. -/
theorem asks (f : FirstDefinitions (σ := σ)) (text : Slice Std.U8) (plain : f.index = none) :
    ∃ (I : Type) (inst : Iterator I (Std.Usize × bald_dynamic.SharedObject (σ := σ))) (it : I) (ys : List _),
      FirstDefinitions.get f text = bald_dynamic.first_definition (core.iter.traits.collect.IntoIterator.Blanket inst) it text ∧
      Numbered 0 f.dsos.val ys ∧ IteratorStream.Reads inst.next it ys := by
  have whole : IteratorStream.Reads (IteratorSliceIter _).next ⟨alloc.vec.Vec.deref f.dsos,0⟩ f.dsos.val := by
    have := IteratorStream.slice (alloc.vec.Vec.deref f.dsos)
    rwa [show (alloc.vec.Vec.deref f.dsos).val = f.dsos.val by simp [alloc.vec.Vec.deref]] at this
  obtain ⟨ys,numbered,reads⟩ := enumerate_reads _
    (copied_reads _ (Shared0T.Insts.CoreMarkerCopy _) whole) 0#usize (by simp)
  refine ⟨_,_,_,ys,?_,numbered,reads⟩
  unfold FirstDefinitions.get
  rw [plain]
  simp [core.iter.traits.iterator.Iterator.copied.default,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,core.slice.Slice.iter]
end

/-! ### With the functions of `bald-dynamic` -/

/-- The model that has the types and functions that the entry `dynamic` translates. -/
inductive Real (σ : Type) : Type

variable {σ : Type} [_root_.bald_dynamic.Foreign σ] [_root_.bald_dynamic.Calls σ]

/-- The number of threads: some value, about which nothing can be proved. -/
noncomputable def threads : Result Std.Usize := Classical.choice ⟨ok 1#usize⟩

instance : Foreign (Real σ) := ⟨_root_.bald_dynamic.bald_dso_definitions.DsoSym,_root_.bald_dynamic.bald_dso_definitions.Iter (σ := σ),_root_.bald_dynamic.DsoRef,_root_.bald_dynamic.SharedObject (σ := σ)⟩
open _root_.bald_dynamic.bald_dso_definitions _root_.bald_dynamic.SharedObject in
noncomputable instance : Calls (Real σ) where
  function0 _ _ _ _ := ok ⟨[]⟩
  function1 := Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedASharedLinkSliceU8SharedASharedLinkDsoSym.next
  function2 := Definitions.keys.closure_2.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8.call_once
  function3 := Definitions.keys.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairShared13Shared14SliceU8Shared15Shared16DsoSymShared18Shared19SliceU8.call_mut
  function4 into dsos text := _root_.bald_dynamic.first_definition into dsos text
  function5 u := _root_.bald_dynamic.SharedObject.keys u
  function6 u := _root_.bald_dynamic.SharedObject.key_count u
  function7 u := typed_names u
  function8 := typed_names.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared2DsoRefBool.call_once
  function9 := typed_names.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2DsoRefBool.call_mut
  function10 := typed_names.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1DsoRefShared3SliceU8.call_once
  function11 := typed_names.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1DsoRefShared3SliceU8.call_mut
  function12 u := reference_count u
  function13 u text := definition u text
  function14 := threads

/-- What the search finds: no library if none answers to the name, and otherwise the first that does, with its place and with what Bald
makes of the symbol. -/
def Finds (dsos : List (_root_.bald_dynamic.SharedObject (σ := σ))) (has : _root_.bald_dynamic.SharedObject (σ := σ) → Option Nat)
    (record : _root_.bald_dynamic.SharedObject (σ := σ) → Nat → _root_.bald_dynamic.bald_dso_definitions.DsoSym) :
    Option (Std.Usize × _root_.bald_dynamic.bald_dso_definitions.DsoSym) → Prop
  | none => ∀ u ∈ dsos, has u = none
  | some (at_,d) => ∃ u i, dsos[at_.val]? = some u ∧ has u = some i ∧ d = record u i ∧ ∀ j < at_.val, ∀ v, dsos[j]? = some v → has v = none

omit [_root_.bald_dynamic.Calls σ] in
private theorem finds {dsos : List (_root_.bald_dynamic.SharedObject (σ := σ))} {has} {record} {ys} (numbered : Numbered 0 dsos ys) :
    Finds dsos has record (ys.findSome? fun x => (has x.2).map fun i => (x.1,record x.2 i)) := by
  have there (j : Nat) (v) (at_ : dsos[j]? = some v) : ∃ y, ys[j]? = some y ∧ y.2 = v := by
    obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp at_
    have in_ : j < ys.length := by rw [numbered.1]; exact inside
    have := (numbered.2 j ys[j] (by simp [in_])).2
    exact ⟨ys[j],by simp [in_],Option.some.inj (this.symm.trans at_)⟩
  cases found : ys.findSome? fun x => (has x.2).map fun i => (x.1,record x.2 i) with
  | none =>
    intro u mem
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨y,here,rfl⟩ := there j u at_
    simpa using List.findSome?_eq_none_iff.mp found y (List.mem_of_getElem? here)
  | some r =>
    obtain ⟨before,x,after,split_,is,early⟩ := List.findSome?_eq_some_iff.mp found
    obtain ⟨i,answers,rfl⟩ := Option.map_eq_some_iff.mp is
    have place := numbered.2 before.length x (by simp [split_])
    have number : x.1.val = before.length := by omega
    refine ⟨x.2,i,number ▸ place.2,answers,rfl,fun j less v at_ => ?_⟩
    obtain ⟨y,here,rfl⟩ := there j v at_
    rw [split_,List.getElem?_append_left (by omega)] at here
    simpa using early y (List.mem_of_getElem? here)

/-- **The library that Bald takes for a name.** -/
theorem first_library {content} (cells : _root_.bald_dynamic.bald_dso_definitions.Cells σ content) (f : FirstDefinitions (σ := Real σ)) (plain : f.index = none)
    (text : Slice Std.U8) (clean : 0#u8 ∉ text.val) {hash : Std.U32} (hashes : _root_.bald_dynamic.bald_elf_hash.gnu_hash (σ := σ) text = ok hash)
    (source : _root_.bald_dynamic.SharedObject (σ := σ) → _root_.bald_dynamic.bald_dso_definitions.Source (σ := σ))
    (parsed : ∀ u ∈ f.dsos.val, _root_.bald_dynamic.bald_dso_definitions.Parsed content u.defs (source u)) :
    ∃ record out, (∀ u ∈ f.dsos.val, ∀ i, ∀ h : i < (source u).lookup.syms.val.length, _root_.bald_dynamic.bald_dso_definitions.Tells (source u) i (source u).lookup.syms.val[i] (record u i)) ∧
      FirstDefinitions.get f text = ok out ∧ Finds f.dsos.val (fun u => _root_.bald_dynamic.answer (source u).lookup text.val) record out := by
  obtain ⟨I,inst,it,ys,ask,numbered,reads⟩ := asks f text plain
  have mem : ∀ x ∈ ys, x.2 ∈ f.dsos.val := by
    intro x at_
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp at_
    exact List.mem_of_getElem? (numbered.2 i x at_).2
  obtain ⟨record,tells,found⟩ := _root_.bald_dynamic.first_answer cells (core.iter.traits.collect.IntoIterator.Blanket inst) it text clean
    (xs := ys) rfl reads hashes source fun x at_ => parsed _ (mem x at_)
  refine ⟨record,_,fun u at_ => ?_,ask.trans found,finds numbered⟩
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp at_
  have in_ : i < ys.length := by rw [numbered.1]; exact (List.getElem?_eq_some_iff.mp at_).1
  have same := Option.some.inj ((numbered.2 i ys[i] (by simp [in_])).2.symm.trans at_)
  rw [← same]
  exact tells ys[i] (List.getElem_mem in_)

#print axioms asks
#print axioms first_library
end bald_dso_first_definition
