import SortedPerm
import WasmExportList

/-! Sorting the exports moves them, and does nothing else. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList
open SortedPerm
namespace WasmExportOrder
variable {σ : Type} [Foreign σ] [Calls σ]

theorem bool_lawful : Lawful Bool.Insts.CoreCmpOrd.cmp :=
  ⟨fun a b => compare a.toNat b.toNat,inferInstanceAs (Std.TransCmp (compareOn Bool.toNat)),by
    intro a b; cases a <;> cases b <;> rfl⟩

theorem sorted_perm {T F K : Type} {key : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K} (law : Lawful ord.cmp) {s r : Slice T}
    {f : F} (h : alloc.slice.Slice.sort_by_key key ord s f = ok r) : r.val.Perm s.val := by
  unfold alloc.slice.Slice.sort_by_key at h
  split at h
  · cases same h; exact .rfl
  · obtain ⟨keyed,all,h⟩ := bind_ok.mp h
    split at h
    · obtain ⟨out,sorted,h⟩ := bind_ok.mp h
      cases same h
      have back := keyed_back all
      have := (stable_perm (law.order Prod.fst _) sorted).map Prod.snd
      rw [Slice.from_val,back] at this
      simpa using this
    · simp at h

theorem cached_perm {T F K : Type} {key : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K} (law : Lawful ord.cmp) {s r : Slice T}
    {f : F} (h : alloc.slice.Slice.sort_by_cached_key key ord s f = ok r) : r.val.Perm s.val :=
  sorted_perm (key := key) law h

/-- Ranking keeps every export with its symbol. -/
theorem in_order_perm {exports : alloc.collections.btree.map.BTreeMap String Ref alloc.alloc.Global} {order : bald_wasm_export_order.ExportOrder}
    {objects : Slice bald_wasm_object.object.Object} {out}
    (h : in_order exports order objects = ok out) : (out.val.map Prod.snd).Perm exports.entries := by
  unfold in_order at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨ranked,walked,h⟩ := bind_ok.mp h
  obtain ⟨⟨s,back⟩,split_,h⟩ := bind_ok.mp h
  cases same split_
  obtain ⟨t,sorted,h⟩ := bind_ok.mp h
  have moved := sorted_perm rank_lawful sorted
  cases same h
  have all : ranked.val.map Prod.snd = exports.entries := by
    unfold in_order_loop at walked
    have := walk (view := fun v : List (String × Ref) => v)
      (fun es (b x : alloc.vec.Vec ((Std.U8 × Std.Usize × Std.Usize) × String × Ref)) =>
        x.val.map Prod.snd = b.val.map Prod.snd ++ es) ?_ ?_ _ _ _ _ rfl walked
    · simpa [alloc.vec.Vec.with_capacity] using this
    · intro i b r here go
      cases here
      unfold in_order_loop.body at go
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      cases same go
      exact ⟨_,rfl,by simp⟩
    · intro i b r t ts here go
      cases here
      unfold in_order_loop.body at go
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      obtain ⟨_,_,go⟩ := bind_ok.mp go
      obtain ⟨_,pushed,go⟩ := bind_ok.mp go
      cases same go
      refine .inr ⟨_,_,rfl,rfl,fun x rest => ?_⟩
      rw [rest,push_vec pushed]
      simp
  rw [← all]
  exact moved.map _

theorem sort_perm {rows rows' : Slice Row} {ranks order wraps} (h : sort rows ranks order wraps = ok rows') : rows'.val.Perm rows.val := by
  unfold sort at h
  obtain ⟨b,_,h⟩ := bind_ok.mp h
  split at h
  · exact cached_perm rank_lawful h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    exact cached_perm (pair_lawful bool_lawful rank_lawful) h

#print axioms in_order_perm
#print axioms sort_perm
end WasmExportOrder
