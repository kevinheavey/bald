import DriverProductionMaterializeRoutes
import IteratorStream
import Straight

/-! The iterator in both materialize_selected_raw and materialize_pre_indexed.
The pinned catalog has the Aeneas models of the adapters but no translation
of the enclosing loops. We observe each enumerated row before testing keep. -/
open Aeneas Aeneas.Std Result IteratorStream
open core.iter.traits.iterator core.iter.adapters
namespace DriverProductionMaterialize

variable {α : Type}

private theorem vector (v : alloc.vec.Vec α) :
    Reads (IteratorVecIntoIter α).next v v.val := by
  generalize eq : v.val = xs
  induction xs generalizing v with
  | nil =>
    refine .nil (j := v) ?_
    change alloc.vec.into_iter.IteratorIntoIter.next v = _
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split <;> simp_all [alloc.vec.into_iter.IntoIter]
  | cons x xs ih =>
    have small := v.property
    rw [eq, List.length_cons] at small
    let tail := alloc.vec.Vec.from xs (by omega)
    refine .cons ?_ (ih tail (alloc.vec.Vec.from_val _ _))
    change alloc.vec.into_iter.IteratorIntoIter.next v = _
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split <;> simp_all [alloc.vec.into_iter.IntoIter, tail]

/-- Only next is called by the enumeration. -/
def pairs (α : Type) :
    Iterator (zip.Zip (alloc.vec.into_iter.IntoIter α) (core.slice.iter.Iter Bool)) (α × Bool) where
  next := zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    (IteratorVecIntoIter α) (IteratorSliceIter Bool)

private theorem zipped {v s xs bs}
    (a : Reads (IteratorVecIntoIter α).next v xs)
    (b : Reads (IteratorSliceIter Bool).next s bs) :
    Reads (pairs α).next ⟨v,s⟩ (xs.zip bs) := by
  induction a generalizing s bs with
  | @nil i j stop =>
    rw [List.zip_nil_left]
    refine .nil (j := ⟨j,s⟩) ?_
    change alloc.vec.into_iter.IteratorIntoIter.next i = _ at stop
    simp [pairs, zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, stop]
  | @cons i j x xs step _ ih =>
    change alloc.vec.into_iter.IteratorIntoIter.next i = _ at step
    cases b with
    | @nil k l stop =>
      rw [List.zip_nil_right]
      refine .nil (j := ⟨j,l⟩) ?_
      change core.slice.iter.IteratorSliceIter.next s = _ at stop
      simp [pairs, zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, step, stop]
    | cons bit rest =>
      rw [List.zip_cons_cons]
      refine .cons ?_ (ih rest)
      change core.slice.iter.IteratorSliceIter.next s = _ at bit
      simp [pairs, zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, step, bit]

abbrev Row (α : Type) := Std.Usize × α × Bool

def observe (r : Row α) := (r.2,r.1.val)

private theorem numbered {i xs} (read : Reads (pairs α).next i xs)
    (n : Std.Usize) (fits : n.val + xs.length ≤ Std.Usize.max) :
    ∃ rows, Reads (IteratorEnumerate (pairs α)).next ⟨i,n⟩ rows ∧
      rows.map observe = xs.zipIdx n.val := by
  induction read generalizing n with
  | @nil i j stop =>
    exact ⟨[],.nil (j := ⟨j,n⟩) (by simp [enumerate.IteratorEnumerate.next, stop]), by simp⟩
  | @cons i j x xs step _ ih =>
    rw [List.length_cons] at fits
    obtain ⟨m,add,_,hm⟩ := Straight.plusSize n 1#usize (by change n.val + 1 ≤ _; omega)
    change m.val = n.val + 1 at hm
    obtain ⟨rows,rest,order⟩ := ih m (by omega)
    refine ⟨(n,x)::rows,.cons ?_ rest,?_⟩
    · simp [enumerate.IteratorEnumerate.next, step, add]
    · rw [List.map_cons, order, hm, List.zipIdx_cons]
      rfl

/-- Without a length invariant the implementation stops at the shorter input. -/
theorem traversal (v : alloc.vec.Vec α) (live : Slice Bool) :
    ∃ rows, Reads (IteratorEnumerate (pairs α)).next ⟨⟨v,⟨live,0⟩⟩,0#usize⟩ rows ∧
      rows.map observe = (v.val.zip live.val).zipIdx := by
  apply numbered (zipped (vector v) (IteratorStream.slice live))
  change 0 + _ ≤ _
  rw [Nat.zero_add, List.length_zip]
  exact (Nat.min_le_left v.val.length live.val.length).trans v.property

/-- The keep/continue and eager push steps, with the original usize index. -/
def pushLive (v : alloc.vec.Vec (Std.Usize × α)) (row : Row α) :=
  if row.2.2 then alloc.vec.Vec.push v (row.1,row.2.1) else ok v

def number (p : Std.Usize × α) := (p.1.val,p.2)

private theorem push_rows (rows : List (Row α)) (v : alloc.vec.Vec (Std.Usize × α))
    (room : v.val.length + rows.length ≤ Std.Usize.max) :
    ∃ out, rows.foldlM pushLive v = ok out ∧
      out.val.map number = v.val.map number ++ selected (rows.map observe) := by
  induction rows generalizing v with
  | nil => exact ⟨v,rfl,by simp [selected]⟩
  | cons row rows ih =>
    rcases row with ⟨i,x,b⟩
    rw [List.length_cons] at room
    rw [List.foldlM_cons]
    cases b with
    | false =>
      obtain ⟨out,run,val⟩ := ih v (by omega)
      refine ⟨out,?_,?_⟩
      · simpa [pushLive] using run
      · simpa [selected,observe] using val
    | true =>
      obtain ⟨w,step,hw⟩ := Straight.result (alloc.vec.Vec.push_spec v (i,x) (by omega))
      obtain ⟨out,run,val⟩ := ih w (by rw [hw,List.length_append]; simp; omega)
      refine ⟨out,?_,?_⟩
      · simp [pushLive,step,run]
      · rw [val,hw]
        simp [selected,observe,number]

/-- Both reservations (all inputs or only the live count) start empty.
Aeneas Vec models the elements and ignores the capacity hint. -/
theorem pushes (rows : List (Row α)) (cap : Std.Usize) (fits : rows.length ≤ Std.Usize.max) :
    ∃ out, rows.foldlM pushLive (alloc.vec.Vec.with_capacity _ cap) = ok out ∧
      out.val.map number = selected (rows.map observe) := by
  obtain ⟨out,run,val⟩ := push_rows rows (alloc.vec.Vec.with_capacity _ cap)
    (by change 0 + _ ≤ _; rwa [Nat.zero_add])
  exact ⟨out,run,val⟩

/-- The objects projected by the driver are precisely the second component
of the unzipped eager work. Its first component counts original positions. -/
theorem materialize {T : LinkRoutes.Types} (c : LinkRoutes.Calls T)
    (object : T.Raw → T.Object) (v : alloc.vec.Vec T.Raw) (live : Slice Bool)
    (same : v.val.length = live.val.length) :
    ∃ rows, Reads (IteratorEnumerate (pairs T.Raw)).next ⟨⟨v,⟨live,0⟩⟩,0#usize⟩ rows ∧
      rows.length = v.val.length ∧ rows.length = live.val.length ∧
      ∀ cap, ∃ out, rows.foldlM pushLive (alloc.vec.Vec.with_capacity _ cap) = ok out ∧
      let work := out.val.map number
      let indexed := kept (v.val.map object) live.val
      work = kept v.val live.val ∧
      indexed.unzip.1 = ((live.val.zipIdx 0).filter Prod.fst).map Prod.snd ∧
      indexed.unzip.2.length = live.val.count true ∧
      work.unzip.2.mapM (projecting c object).parse = some indexed.unzip.2 ∧
      ∀ i x, (i,x) ∈ work ↔ v.val[i]? = some x ∧ live.val[i]? = some true := by
  obtain ⟨rows,run,order⟩ := traversal v live
  have len := congrArg List.length order
  rw [List.length_map, List.length_zipIdx] at len
  obtain ⟨left,right⟩ := (exact_lengths _ _).mpr same
  refine ⟨rows,run,len.trans left,len.trans right,?_⟩
  intro cap
  obtain ⟨out,push,val⟩ := pushes rows cap ((len.trans left).le.trans v.property)
  refine ⟨out,push,?_⟩
  rw [val,order]
  have eq : (v.val.map object).length = live.val.length := (List.length_map ..).trans same
  simp only [List.unzip_eq_map, List.length_map]
  exact ⟨rfl, indices eq 0, kept_length eq 0, projected c object v.val live.val,
    fun _ _ => kept_iff⟩

/-- Feed the vector returned by MaterializeExtract.direct_objects to the
live traversal. Instantiate file with BaldStage.Parsed.file and load with
LoadedFile.Eager. The original raw list still carries each object's rows. -/
theorem loaded {T : LinkRoutes.Types} {β : Type} (c : LinkRoutes.Calls T)
    (object : T.Raw → T.Object) (file : T.Object → α) (load : α → β)
    (raw : List T.Raw) (live : Slice Bool) (same : raw.length = live.val.length)
    (fits : (((raw.map object).map file).map load).length ≤ Std.Usize.max) :
    let v := alloc.vec.Vec.from (((raw.map object).map file).map load) fits
    let work := kept raw live.val
    let us := (kept (raw.map object) live.val).unzip.2
    ∃ rows, Reads (IteratorEnumerate (pairs β)).next ⟨⟨v,⟨live,0⟩⟩,0#usize⟩ rows ∧
      rows.length = raw.length ∧
      ∀ cap, ∃ out, rows.foldlM pushLive (alloc.vec.Vec.with_capacity _ cap) = ok out ∧
        (out.val.map number).unzip.1 = work.unzip.1 ∧
        (out.val.map number).unzip.2 = (us.map file).map load ∧
        work.unzip.2.mapM (projecting c object).parse = some us := by
  intro v work us
  obtain ⟨rows,steps,order⟩ := traversal v live
  have len := congrArg List.length order
  simp only [v, alloc.vec.Vec.from_val, List.length_map, List.length_zipIdx,
    List.length_zip, same, Nat.min_self] at len
  refine ⟨rows,steps,len.trans same.symm,?_⟩
  intro cap
  obtain ⟨out,push,val⟩ := pushes rows cap (by simpa only [List.length_map, same, len] using fits)
  have exactWork : out.val.map number = kept (((raw.map object).map file).map load) live.val := by
    simp only [val,order,v,alloc.vec.Vec.from_val,kept]
  refine ⟨out,push,?_,?_,?_⟩
  · simp only [exactWork, kept_map, List.unzip_eq_map, List.map_map, work]
    rfl
  · simp only [exactWork, kept_map, List.unzip_eq_map, List.map_map, us]
    rfl
  · simpa only [List.unzip_eq_map, work, us] using projected c object raw live.val

#print axioms loaded
#print axioms traversal
#print axioms pushes
#print axioms materialize

end DriverProductionMaterialize
