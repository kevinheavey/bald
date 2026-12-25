import DsoLookup

/-! The first of several shared libraries that defines a name. Bald computes the hash of the name once, and looks for a default
version only if the name has an `@`. The answer is the one that `SharedObject::definition` gives, library by library. -/
open Aeneas Aeneas.Std Result
namespace bald_dynamic
open bald_dso_definitions
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem halved {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) : ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

/-- What a search with `find_map` returns, if its closure keeps its state. -/
private theorem find_map_on {I T B P : Type} (it : core.iter.traits.iterator.Iterator I T) (ask : core.ops.function.FnMut P T (Option B)) (p : P)
    (answer : T → Option B) {i : I} {xs : List T} (read : IteratorStream.Reads it.next i xs) (valid : ∀ x ∈ xs, ask.call_mut p x = ok (answer x,p)) :
    ∃ j, core.iter.traits.iterator.Iterator.find_map.default it ask i p = ok (xs.findSome? answer,j) := by
  induction read with
  | @nil i j stop =>
    refine ⟨j,?_⟩
    unfold core.iter.traits.iterator.Iterator.find_map.default
    rw [loop.eq_def]
    simp [stop]
  | @cons i j x xs step _ ih =>
    have first := valid x (by simp)
    cases got : answer x with
    | some b =>
      refine ⟨j,?_⟩
      unfold core.iter.traits.iterator.Iterator.find_map.default
      rw [loop.eq_def]
      simp [step,first,got]
    | none =>
      obtain ⟨k,ran⟩ := ih fun y mem => valid y (List.mem_cons_of_mem _ mem)
      refine ⟨k,?_⟩
      unfold core.iter.traits.iterator.Iterator.find_map.default
      rw [loop.eq_def]
      simp [step,first,got]
      exact ran

/-- A lookup does not depend on where the hash comes from. -/
private theorem get_same {T U : Type} (one : core.ops.function.FnOnce T Unit Std.U32) (two : core.ops.function.FnOnce U Unit Std.U32)
    (d : Definitions (σ := σ)) (text : Slice Std.U8) (a : T) (b : U) (same : one.call_once a () = two.call_once b ()) :
    d.get_with one text a = d.get_with two text b := by
  unfold Definitions.get_with
  rw [same]
  rfl

/-- A name without an `@` has no other spelling. -/
private theorem default_none (u : SharedObject (σ := σ)) (text : Slice Std.U8) (plain : 64#u8 ∉ text.val) :
    u.default_version text = ok none := by
  obtain ⟨it,at_,rest,start,found,is⟩ := doubled_ok text
  have none_ : at_ = none := by
    have : doubled text.val = none := by
      unfold doubled
      rw [List.find?_eq_none]
      intro i _
      simp only [decide_eq_true_eq,not_and]
      intro here
      exact absurd (List.mem_of_getElem? here) plain
    rw [this] at is
    cases at_ with
    | none => rfl
    | some _ => cases is
  subst none_
  unfold SharedObject.default_version
  refine (Straight.pass start _).trans ((Straight.pass found _).trans ?_)
  refine (Straight.pass (show core.option.Try.branch (none : Option Std.Usize) = ok (.Break none) from rfl) _).trans ?_
  rfl

/-- **The first library that defines the name**, with the key that it came with. -/
theorem first_exact {K T I : Type} (into : core.iter.traits.collect.IntoIterator T (K × SharedObject (σ := σ)) I) (dsos : T) (text : Slice Std.U8)
    {it : I} (start : into.into_iter dsos = ok it) {xs : List (K × SharedObject (σ := σ))} (reads : IteratorStream.Reads into.iteratorInst.next it xs)
    {hash : Std.U32} (hashes : bald_elf_hash.gnu_hash (σ := σ) text = ok hash) {found : SharedObject (σ := σ) → Option DsoSym}
    (defines : ∀ x ∈ xs, x.2.definition text = ok (found x.2)) :
    first_definition into dsos text = ok (xs.findSome? fun x => (found x.2).map (x.1,·)) := by
  obtain ⟨versioned,search,plain⟩ : ∃ o, memchr_1.memchr.memchr 64#u8 text = ok o ∧ (o.isSome = false → 64#u8 ∉ text.val) := by
    refine ⟨_,rfl,fun no mem => ?_⟩
    have : text.val.findIdx (· == 64#u8) < text.val.length := List.findIdx_lt_length_of_exists ⟨_,mem,by simp⟩
    simp [this] at no
  have ask : ∀ x ∈ xs, (first_definition.closure.Insts.CoreOpsFunctionFnMutTuplePairKShared1SharedObjectOptionPairKShared3DsoSym into).call_mut
      (text,hash,versioned.isSome) x = ok ((found x.2).map (x.1,·),(text,hash,versioned.isSome)) := by
    rintro ⟨k,u⟩ mem
    have whole := defines _ mem
    simp only at whole ⊢
    unfold SharedObject.definition Definitions.get at whole
    show first_definition.closure.Insts.CoreOpsFunctionFnMutTuplePairKShared1SharedObjectOptionPairKShared3DsoSym.call_mut into _ _ = _
    unfold first_definition.closure.Insts.CoreOpsFunctionFnMutTuplePairKShared1SharedObjectOptionPairKShared3DsoSym.call_mut
    obtain ⟨o,got,whole⟩ := halved whole
    have same : core.option.Option.or_else (first_definition.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared8Shared9DsoSym into)
        o (versioned.isSome,u,text) = ok (found u) := by
      cases o with
      | some d => exact whole
      | none =>
        have whole : u.default_version text = ok (found u) := whole
        show first_definition.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared8Shared9DsoSym.call_once into (versioned.isSome,u,text) () = _
        unfold first_definition.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared8Shared9DsoSym.call_once
        cases v : versioned.isSome with
        | true =>
          refine (Straight.pass (x := some (found u)) ?_ _).trans rfl
          show (do let value ← u.default_version text; ok (some value)) = _
          rw [whole]; simp
        | false =>
          have := default_none u text (plain v)
          rw [this] at whole
          rw [← ParseRun.same whole]
          exact (Straight.pass (x := none) rfl _).trans rfl
    refine (Straight.pass (x := o) ((get_same _ _ u.defs text _ _ hashes.symm).trans got) _).trans ((Straight.pass same _).trans ?_)
    cases found u with
    | none => exact (Straight.pass (show core.option.Try.branch (none : Option DsoSym) = ok (.Break none) from rfl) _).trans ((Straight.pass (x := none) rfl _).trans rfl)
    | some d => exact (Straight.pass (show core.option.Try.branch (some d) = ok (.Continue d) from rfl) _).trans rfl
  unfold first_definition
  refine (Straight.pass hashes _).trans ((Straight.pass search _).trans ((Straight.pass start _).trans ?_))
  obtain ⟨j,ran⟩ := find_map_on into.iteratorInst _ _ _ reads ask
  exact (Straight.pass ran _).trans rfl

/-- The same for libraries that the parser has read: the first one whose symbols answer to the name, as `definition_ok` says. -/
theorem first_answer {K T I : Type} {content} (cells : Cells σ content) (into : core.iter.traits.collect.IntoIterator T (K × SharedObject (σ := σ)) I) (dsos : T)
    (text : Slice Std.U8) (clean : 0#u8 ∉ text.val) {it : I} (start : into.into_iter dsos = ok it) {xs : List (K × SharedObject (σ := σ))}
    (reads : IteratorStream.Reads into.iteratorInst.next it xs) {hash : Std.U32} (hashes : bald_elf_hash.gnu_hash (σ := σ) text = ok hash)
    (source : SharedObject (σ := σ) → Source (σ := σ)) (parsed : ∀ x ∈ xs, Parsed content x.2.defs (source x.2)) :
    ∃ record : SharedObject (σ := σ) → Nat → DsoSym,
      (∀ x ∈ xs, ∀ i, ∀ h : i < (source x.2).lookup.syms.val.length, Tells (source x.2) i (source x.2).lookup.syms.val[i] (record x.2 i)) ∧
      first_definition into dsos text =
        ok (xs.findSome? fun x => (answer (source x.2).lookup text.val).map fun i => (x.1,record x.2 i)) := by
  classical
  have each (u : SharedObject (σ := σ)) : ∃ record : Nat → DsoSym, ∀ x ∈ xs, x.2 = u →
      (∀ i, ∀ h : i < (source u).lookup.syms.val.length, Tells (source u) i (source u).lookup.syms.val[i] (record i)) ∧
        u.definition text = ok ((answer (source u).lookup text.val).map record) := by
    by_cases some_ : ∃ x ∈ xs, x.2 = u
    · obtain ⟨x,mem,rfl⟩ := some_
      obtain ⟨record,tells,gives⟩ := definition_ok cells x.2 (source x.2) (parsed x mem)
      exact ⟨record,fun _ _ _ => ⟨tells,gives text clean⟩⟩
    · exact ⟨fun _ => ⟨0#u8,false,false,false,0#u8,false,0#u16,0#u64,0#u64,none⟩,fun x mem is => absurd ⟨x,mem,is⟩ some_⟩
  choose record are using each
  refine ⟨record,fun x mem => (are x.2 x mem rfl).1,?_⟩
  rw [first_exact into dsos text start reads hashes (found := fun u => (answer (source u).lookup text.val).map (record u))
    (fun x mem => (are x.2 x mem rfl).2)]
  simp only [Option.map_map]
  rfl

#print axioms first_exact
#print axioms first_answer
end bald_dynamic
