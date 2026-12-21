import FieldProbe

/-! The bounded lookup sequence and the linear scan have the same
witnesses for nonempty intersections. No order is imposed on rows. -/
open Aeneas Aeneas.Std Result overlap
open core.iter.traits.iterator
namespace Wasm.Overlap

theorem equivalent (rs : List Row) (start stop : Std.Usize) (lookup : Width)
    (okRows : valid rs) (db : indexes rs lookup)
    (xs : List Std.Usize)
    (values : xs.map UScalar.val = List.range' (lo start).val (stop.val - (lo start).val)) :
    xs.any (touches start lookup) = rs.any (hits start stop) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨i,listed,on⟩
    have lt := ((entries xs start stop values i).mp listed).2
    unfold touches at on
    cases h : lookup i with
    | none => simp [h] at on
    | some n =>
      refine ⟨(i,n),(db _ _).mp h,?_⟩
      simp [hits,lt]
      simpa [h] using on
  · rintro ⟨⟨i,n⟩,row,on⟩
    refine ⟨i,(entries xs start stop values i).mpr (covered rs start stop okRows _ row on),?_⟩
    have h := (db i n).mpr row
    simp [touches,h]
    exact (of_decide_eq_true on).2

theorem indexed (rs : List Row) (start stop : Std.Usize) (lookup : Width)
    (okRows : valid rs) (db : indexes rs lookup)
    {F : Type} (fn : core.ops.function.Fn F Std.Usize (Option Std.Usize)) (f : F)
    (call : ∀ i : Std.Usize, start.val ≤ i.val + 9 → i.val < stop.val → fn.call f i = ok (lookup i)) :
    indexed_overlap fn start stop f = ok (rs.any (hits start stop)) := by
  obtain ⟨xs,trace,values⟩ := Iterator.Yields.range (lo start) stop
  obtain ⟨_,run,_⟩ := trace.any (probe fn) (f,start) (touches start lookup)
    (by
      intro i h
      obtain ⟨low,high⟩ := (entries xs start stop values i).mp h
      rw [origin] at low
      exact test fn f rs start lookup okRows db i (call i (by omega) high))
  rw [equivalent rs start stop lookup okRows db xs values] at run
  unfold lo at run
  simp only [indexed_overlap,lift,bind_ok,run,uncurry]

#print axioms equivalent
#print axioms indexed
end Wasm.Overlap
