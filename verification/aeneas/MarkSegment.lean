import MarkAddress

/-! The base and length selected for the actual slice agree with the
row geometry, including rows ending at the vector boundary. -/
open Aeneas Aeneas.Std Result alloc.vec
namespace Wasm.Marks

theorem segment (ws : Words) (d : Cell) (fits : stop d ≤ ws.val.length) :
    ∃ m z s, core.num.Usize.div_ceil d.2 64#usize = ok m ∧ d.1 + m = ok z ∧
      Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) ws
        ⟨d.1,z⟩ = ok s ∧ s.val = block d ws.val := by
  obtain ⟨m,ceil,mv⟩ := round d.2
  unfold stop start width at fits
  have bound := ws.property
  obtain ⟨z,add,zv⟩ := returned (Std.Usize.add_spec (x := d.1) (y := m) (by omega))
  have a : d.1 ≤ z := by change d.1.val ≤ z.val; omega
  have b : z.val ≤ ws.val.length := by omega
  obtain ⟨s,get,vals,_⟩ := returned (Vec.index_Range_spec ws ⟨d.1,z⟩ a b)
  refine ⟨m,z,s,ceil,add,get,?_⟩
  simp [vals,List.slice,block,start,width,zv,mv]

theorem bounds (len k : Std.Usize) (fits : k.val < span len.val) :
    ∃ a b u t : Std.Usize, k * 64#usize = ok a ∧ len - a = ok b ∧
      core.cmp.impls.OrdUsize.min b 64#usize = u ∧ 64#usize - u = ok t ∧
      a.val = k.val*64 ∧ u.val = min (len.val-a.val) 64 ∧
      64 - t.val = u.val ∧ t.val < 64 ∧ a.val + u.val ≤ len.val := by
  unfold span at fits
  have pos : k.val * 64 < len.val := by omega
  have limit : len.val ≤ Usize.max := by scalar_tac
  obtain ⟨a,mul,av⟩ := returned (Std.Usize.mul_spec (x := k) (y := 64#usize) (by simp; omega))
  simp at av
  obtain ⟨b,sub,bv,_⟩ := returned (Std.Usize.sub_spec (x := len) (y := a) (by omega))
  let u := core.cmp.impls.OrdUsize.min b 64#usize
  have uv : u.val = min b.val 64 := smaller b
  obtain ⟨t,back,tv,_⟩ := returned (Std.Usize.sub_spec (x := 64#usize) (y := u) (by simp; omega))
  simp at tv
  exact ⟨a,b,u,t,mul,sub,rfl,back,av,by omega,by omega,by omega,by omega⟩

#print axioms segment
#print axioms bounds
end Wasm.Marks
