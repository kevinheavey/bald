import IpltSlots
open Aeneas Aeneas.Std Result bald_iplt_table
/-! Two IFUNCs get the first two slots, and the first keeps its own when it comes again. -/
namespace IpltSlotsExample
open bald_got_key (GotTarget)

def f : GotTarget := .Local 0#u32 5#u32
def g : GotTarget := .Global 3#u32

theorem slots_kept : ∃ t u v, IpltTable.try_add ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩ f = ok (true,t) ∧ IpltTable.try_add t g = ok (true,u) ∧ IpltTable.try_add u f = ok (true,v) ∧
    v.keys.val = [f,g] ∧ IpltSlots.slot v f = some 0 ∧ IpltSlots.slot v g = some 1 := by
  have apart : g ∉ [f] := by simp [f,g]
  obtain ⟨t,r1,n1,k1,_⟩ := IpltSlots.try_add_exact IpltSlots.numbered_default f (by simp)
  have k1 : t.keys.val = [f] := k1.trans (ite_eq_right (List.not_mem_nil (a := f)))
  obtain ⟨u,r2,n2,k2,_⟩ := IpltSlots.try_add_exact n1 g (by rw [k1]; simp)
  rw [k1,ite_eq_right apart] at k2
  obtain ⟨v,r3,n3,k3,_⟩ := IpltSlots.try_add_exact n2 f (by rw [k2]; simp)
  rw [k2,ite_eq_left (by simp)] at k3
  exact ⟨t,u,v,r1,r2,r3,k3,(n3.place _ _).mpr (by rw [k3]; rfl),(n3.place _ _).mpr (by rw [k3]; rfl)⟩

#print axioms slots_kept
end IpltSlotsExample
