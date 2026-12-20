import VariantRows

/-! Commit the production update, following Vec.push and the backward
function returned by mutable indexing into that possibly larger vector. -/
open Aeneas Aeneas.Std Result alloc.vec variants
namespace Wasm.Signature

abbrev Store := Vec Entry
abbrev rows (v : Variants) := v.variants.val
abbrev main (v : Variants) := head (rows v) v.primary

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by cases m <;> simp_all

def publish (v : Store) (e : Entry) (u : Update) : Result Variants := do
  let out ← if u.append then v.push e else ok v
  match u.rewrite with
  | none => ok ⟨out,u.primary⟩
  | some (i,r) =>
    let (_,back) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Entry) out i
    ok ⟨back r,u.primary⟩

theorem extend (v : Store) (small : v.val.length < Std.Usize.max) (e : Entry) (u : Update) :
    ∃ out, (if u.append then v.push e else ok v) = ok out ∧ out.val = extended v.val e u := by
  unfold extended
  split
  · exact returned (Vec.push_spec v e small)
  · exact ⟨v,rfl,rfl⟩

theorem writeback {v : Store} (small : v.val.length < Std.Usize.max) {e s : Entry} {u : Update}
    (safe : Safe v.val e u s) :
    ∃ w, publish v e u = ok w ∧ rows w = after v.val e u ∧ w.primary = u.primary := by
  obtain ⟨out,first,eq⟩ := extend v small e u
  rw [publish,first,bind_ok]
  cases edit : u.rewrite with
  | none => exact ⟨_,rfl,by simp [rows,after,edit,eq],rfl⟩
  | some pair =>
    obtain ⟨i,r⟩ := pair
    have lt := (safe.target edit).2.2.1
    have bound : i.val < out.length := by
      rw [Vec.length,eq,extended_len,count]
      omega
    obtain ⟨⟨b,back⟩,run,_,eback⟩ := returned (Vec.index_mut_usize_spec out i bound)
    subst back
    simp only [Vec.index_mut_slice_index,run,bind_ok]
    refine ⟨⟨out.set i r,u.primary⟩,rfl,?_,rfl⟩
    simp [rows,after,edit,eq]

theorem read (v : Variants) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Entry)
      v.variants.deref v.primary = ok (main v) := by
  simp [core.slice.Slice.get,core.slice.index.Usize.get,Vec.deref,main,head,rows]

theorem observe (v : Variants) :
    demand v = ok ((main v).any fun p => demanded p.2) := by
  rw [demand,Variants.undefined,read,bind_ok]
  cases main v with
  | none => rfl
  | some e =>
    obtain ⟨_,b⟩ := e
    cases b with
    | Defined _ => rfl
    | Undefined w d => cases w <;> rfl

#print axioms writeback
#print axioms observe

end Wasm.Signature
