import DriverIndexedBodiesRust
import DriverProductionMaterializeZip

/-! Follow the enumerated zip in the production loop. A skipped item advances
the iterator just as a kept item does. Only the eager arm can add to the work
list here, so the subsequent search for lazy members reaches the end. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator core.iter.adapters alloc.vec
open indexed_rust indexed_rust.bald_input_types
open DriverProductionMaterialize
namespace DriverIndexedBodies

variable {σ : Type} [Foreign σ]

def eagerWork (out : Vec (Std.Usize × ObjectFile (σ := σ))) :
    Vec (Std.Usize × materialize_pre_indexed.Work (σ := σ)) :=
  .from (out.val.map fun p => (p.1, materialize_pre_indexed.Work.Eager p.2))
    (by simp)

private def loadRow (r : (ObjectFile (σ := σ) × Bool) × Nat) :=
  ((LoadedFile.Eager r.1.1,r.1.2),r.2)

private theorem loadedRows (files : List (ObjectFile (σ := σ))) (live : List Bool) (n : Nat) :
    ((files.map LoadedFile.Eager).zip live).zipIdx n = ((files.zip live).zipIdx n).map loadRow := by
  induction files generalizing live n with
  | nil => rfl
  | cons f fs ih =>
    cases live with
    | nil => rfl
    | cons b bs => simp [List.zipIdx_cons, loadRow, ih bs (n+1)]

private theorem collectRows {iter rows}
    (read : IteratorStream.Reads (IteratorEnumerate (pairs (LoadedFile (σ := σ)))).next iter rows)
    (xs : List ((ObjectFile (σ := σ) × Bool) × Nat))
    (order : rows.map observe = xs.map loadRow)
    (acc : Vec (Std.Usize × ObjectFile (σ := σ)))
    (room : acc.val.length + rows.length ≤ Std.Usize.max) :
    ∃ out, materialize_pre_indexed_loop iter (.new _) (.new _) (eagerWork acc) =
        ok (.new _,.new _,eagerWork out) ∧
      out.val.map number = acc.val.map number ++ selected xs := by
  induction read generalizing xs acc with
  | @nil i j stop =>
    have empty : xs = [] := by simpa using order.symm
    subst xs
    refine ⟨acc,?_,by simp [selected]⟩
    unfold materialize_pre_indexed_loop
    rw [loop.eq_1]
    have stop' : enumerate.IteratorEnumerate.next
        (indexed_rust.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
          (IteratorVecIntoIter LoadedFile) (IteratorSliceIter Bool)) i = ok (none,j) := by
      simpa [enumerate.IteratorEnumerate.next,pairs] using stop
    simp [materialize_pre_indexed_loop.body, stop']
  | @cons i j row rows step _ ih =>
    obtain ⟨idx,f,keep⟩ := row
    cases xs with
    | nil => simp at order
    | cons p xs =>
      obtain ⟨⟨obj,b⟩,n⟩ := p
      simp only [List.map_cons, List.cons.injEq] at order
      obtain ⟨head,tail⟩ := order
      simp only [observe, loadRow, Prod.mk.injEq] at head
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := head
      rw [List.length_cons] at room
      have step' : enumerate.IteratorEnumerate.next
          (indexed_rust.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
            (IteratorVecIntoIter LoadedFile) (IteratorSliceIter Bool)) i =
          ok (some (idx,LoadedFile.Eager obj,keep),j) := by
        simpa [enumerate.IteratorEnumerate.next,pairs] using step
      unfold materialize_pre_indexed_loop at ih ⊢
      rw [loop.eq_1]
      cases keep with
      | false =>
        obtain ⟨out,run,val⟩ := ih xs tail acc (by omega)
        exact ⟨out, by simpa [materialize_pre_indexed_loop.body,step'] using run,
          by simpa [selected] using val⟩
      | true =>
        obtain ⟨w,push,hw⟩ := Straight.result
          (Vec.push_spec (eagerWork acc) (idx,.Eager obj) (by simp [eagerWork]; omega))
        let acc' := Vec.from (acc.val ++ [(idx,obj)]) (by simp; omega)
        have same : w = eagerWork acc' := by
          apply Vec.ext
          simp [hw,eagerWork,acc']
        subst w
        obtain ⟨out,run,val⟩ := ih xs tail acc' (by simp [acc']; omega)
        refine ⟨out,?_,?_⟩
        · simpa [materialize_pre_indexed_loop.body,step',push] using run
        · simpa [acc',selected,number] using val

theorem eager_loop (v : Vec (LoadedFile (σ := σ))) (live : Slice Bool)
    (files : List (ObjectFile (σ := σ))) (shape : v.val = files.map LoadedFile.Eager) :
    ∃ out, materialize_pre_indexed_loop ⟨⟨v,⟨live,0⟩⟩,0#usize⟩ (.new _) (.new _)
        (.with_capacity _ (Vec.len v)) = ok (.new _,.new _,eagerWork out) ∧
      out.val.map number = kept files live.val := by
  obtain ⟨rows,read,order⟩ := traversal v live
  have len := congrArg List.length order
  simp only [List.length_map,List.length_zipIdx,List.length_zip] at len
  rw [shape,loadedRows] at order
  obtain ⟨out,run,val⟩ := collectRows read _ order (Vec.new _) (by
    change 0 + _ ≤ _
    rw [Nat.zero_add,len]
    exact (Nat.min_le_left _ _).trans v.property)
  exact ⟨out,by simpa [eagerWork,Vec.with_capacity] using run,by simpa [kept] using val⟩

#print axioms eager_loop

open indexed_rust.materialize_pre_indexed.closure_1.Insts in
theorem no_lazy (out : Vec (Std.Usize × ObjectFile (σ := σ))) :
    ∃ rest, core.slice.iter.IteratorSliceIter.any CoreOpsFunctionFnMutTupleShared3PairUsizeWorkBool
      ⟨Vec.deref (eagerWork out),0⟩ () = ok (false,rest) := by
  obtain ⟨j,found⟩ := IteratorStream.findOn _ CoreOpsFunctionFnMutTupleShared3PairUsizeWorkBool
    () (fun _ => false) (IteratorStream.slice (Vec.deref (eagerWork out))) (by
      intro x mem
      simp only [Vec.deref,eagerWork,Vec.from_val,Slice.from_val,List.mem_map] at mem
      obtain ⟨_,_,rfl⟩ := mem
      rfl)
  exact ⟨j, by simp [core.slice.iter.IteratorSliceIter.any,Iterator.any.default,found]⟩

#print axioms no_lazy

end DriverIndexedBodies
