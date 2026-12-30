import InputMaterialize

/-! Materialization of already parsed inputs. The file is the shared ObjectFile
projection of BaldStage.Parsed. No property of the two LTO calls is required. -/
open Aeneas Aeneas.Std Result ControlFlow bald_input_materialize
open bald_input_materialize.bald_input_types
namespace MaterializeExtract

variable {σ : Type} [Foreign σ] [Calls σ]
  (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ)) (lld : Bool)

theorem direct_object (obj : ObjectFile (σ := σ)) :
    materialize_one par storage (.Object obj) lld = ok (.Ok (.Eager obj)) := by
  rfl

#print axioms direct_object

theorem direct_origin (obj : ObjectFile (σ := σ)) :
    (do
      let result ← materialize_one par storage (.Object obj) lld
      match result with
      | .Ok (.Eager file) => ok file.origin
      | _ => fail .undef) = ok obj.origin := by
  simp [direct_object]

#print axioms direct_origin

/-- The three constructors admitted by the sequential path, indexed by
the loaded file each contributes. Repetition and order are significant. -/
def raw : LoadedFile (σ := σ) → RawInput (σ := σ)
  | .Eager obj => .Object obj
  | .Lazy member => .Member member
  | .Dso dso => .Dso dso

private theorem one (x : LoadedFile (σ := σ)) :
    materialize_one par storage (raw x) lld = ok (.Ok x) := by
  cases x <;> rfl

private abbrev test := materialize_partial.closure.Insts.CoreOpsFunctionFnMutTupleShared1RawInputBool (σ := σ)

omit [Calls σ] in
private theorem scan (s : Slice (RawInput (σ := σ))) (i : Nat)
    (xs : List (LoadedFile (σ := σ))) (eq : s.val.drop i = xs.map raw) :
    core.slice.iter.IteratorSliceIter.find test ⟨s, i⟩ () = ok (none, ⟨s, i + xs.length⟩) := by
  unfold core.slice.iter.IteratorSliceIter.find core.iter.traits.iterator.Iterator.find.default
  induction xs generalizing i with
  | nil =>
    have stop : s.val.length ≤ i := by simpa using eq
    rw [loop.eq_1]
    simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr stop]
  | cons x xs ih =>
    have lt : i < s.val.length := by
      have := congrArg List.length eq
      simp at this
      omega
    have get : s.val[i]? = some (raw x) := by rw [← List.head?_drop, eq]; rfl
    have step : core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ =
        ok (some (raw x), ⟨s, i + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, lt]
      have hx : s.val[i] = raw x := by simpa [lt] using get
      exact hx
    have miss : materialize_partial.closure.Insts.CoreOpsFunctionFnMutTupleShared1RawInputBool.call_mut () (raw x) = ok (false, ()) := by cases x <;> rfl
    have tail : s.val.drop (i + 1) = xs.map raw := by rw [← List.drop_drop, eq]; rfl
    rw [loop.eq_1]
    simpa [step, miss, Nat.add_assoc, Nat.add_comm 1] using ih (i + 1) tail

private theorem collect (v : alloc.vec.Vec (RawInput (σ := σ)))
    (out : alloc.vec.Vec (LoadedFile (σ := σ))) (xs : List (LoadedFile (σ := σ)))
    (eq : v.val = xs.map raw) (room : out.val.length + xs.length ≤ Usize.max) :
    materialize_partial_loop v par storage lld out =
      ok (.Ok (.from (out.val ++ xs) (by simpa using room), none)) := by
  unfold materialize_partial_loop
  induction xs generalizing v out with
  | nil =>
    have stop : alloc.vec.into_iter.IteratorIntoIter.next v = ok (none, v) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> rename_i he <;> simp_all [alloc.vec.into_iter.IntoIter]
    rw [loop.eq_1]
    simp [materialize_partial_loop.body, stop, alloc.vec.into_iter.IntoIter]
  | cons x xs ih =>
    simp only [List.length_cons] at room
    let tail := alloc.vec.Vec.from (xs.map raw) (by simp; omega)
    let next := alloc.vec.Vec.from (out.val ++ [x]) (by simp; omega)
    have step : alloc.vec.into_iter.IteratorIntoIter.next v = ok (some (raw x), tail) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> rename_i he <;> simp_all [alloc.vec.into_iter.IntoIter, tail]
    have push : alloc.vec.Vec.push out x = ok next := by
      unfold alloc.vec.Vec.push
      simp [show out.val.length + 1 ≤ Usize.max by omega, next]
    have rest := ih tail next (by simp [tail]) (by simp [next]; omega)
    rw [loop.eq_1]
    simpa [materialize_partial_loop.body, step, alloc.vec.into_iter.IntoIter, one,
      core.result.Result.Insts.CoreOpsTry.branch, push, next] using rest

theorem no_lto (capture : Bool) (v : alloc.vec.Vec (RawInput (σ := σ)))
    (xs : List (LoadedFile (σ := σ))) (eq : v.val = xs.map raw) :
    materialize_partial par storage v lld capture =
      ok (.Ok (.from xs (by simpa [eq] using v.property), none)) := by
  let s := alloc.vec.Vec.deref v
  have found := scan s 0 xs (by simpa [s, alloc.vec.Vec.deref] using eq)
  unfold core.slice.iter.IteratorSliceIter.find at found
  have any : core.slice.iter.IteratorSliceIter.any test ⟨s, 0⟩ () =
      ok (false, ⟨s, 0 + xs.length⟩) := by
    simp [core.slice.iter.IteratorSliceIter.any, core.iter.traits.iterator.Iterator.any.default, found]
  unfold test s at any
  have rest := collect par storage lld v (alloc.vec.Vec.new _) xs eq (by simpa [eq] using v.property)
  simpa [materialize_partial, core.slice.Slice.iter, any, alloc.vec.IntoIteratorVec.into_iter,
    alloc.vec.Vec.with_capacity, alloc.vec.into_iter.IntoIter] using rest

#print axioms no_lto

theorem direct_objects (capture : Bool) (v : alloc.vec.Vec (RawInput (σ := σ)))
    (files : List (ObjectFile (σ := σ))) (eq : v.val = files.map RawInput.Object) :
    materialize_partial par storage v lld capture =
      ok (.Ok (.from (files.map LoadedFile.Eager) (by simpa [eq] using v.property), none)) := by
  apply no_lto
  simpa [List.map_map, Function.comp_def, raw] using eq

/-- Two parsed objects stay as they are, in their order. -/
theorem two_objects (capture : Bool) (a b : ObjectFile (σ := σ)) :
    ∃ out, materialize_partial par storage (.from [.Object a,.Object b] (by simp; scalar_tac)) lld capture = ok (.Ok (out,none)) ∧ out.val = [.Eager a,.Eager b] :=
  ⟨_,direct_objects par storage lld capture _ [a,b] (by simp),by simp⟩

#print axioms direct_objects

end MaterializeExtract
