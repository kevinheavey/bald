import DriverNumberedOriginsTables
import DriverBindOriginsWalk

open Aeneas Aeneas.Std Result LinkReference.Keys
open LinkReference.Equivalence.DriverBindOrigins
namespace DriverNumberedOrigins
variable {ω G : Type} [bald_resolve_walk.Foreign ω] {enabled : Bool} {s : Nat}
set_option maxHeartbeats 1200000

/-- The local number read from both occurrences, the rebased hash-table
entry and its slot in the original global allocation refer to one key. -/
def AtSlot (trace : DriverBindRegions.Trace G) (buf : List G) (s : Nat)
    (d : Region ω) (q : bald_resolve_names.Name) (id : Nat) : Prop :=
  ∃ walk, ∃ e : KeyNumbers.bald_resolve_names.ShardEntry, ∃ token, trace.calls[s]? = some walk ∧ walk.shard = s ∧ walk.base = d.base ∧
    (e.confirm,e.name_len) = q ∧ e.global_index.val = id ∧
    DriverBindRegions.shift d.base e ∈ walk.entries ∧
    (DriverBindRegions.shift d.base e).global_index.val = d.base.val + id ∧
    rebase e.global_index d.base = ok (DriverBindRegions.shift d.base e).global_index ∧
    walk.globals[id]? = some token ∧ buf[d.base.val + id]? = some token

theorem slot {ns : Slice DriverBindRegions.Row} {t : DriverBindRegions.Trace G}
    {buf : List G} {d : Region ω} {a : DriverBindRegions.Row} {q id}
    (h : DriverBindRegions.Bound ns buf enabled [] t) (at_ : ns.val[s]? = some a)
    (local_ : DriverBindRegions.Local a) (base : d.base = narrow (before ns.val s))
    (found : ∃ e ∈ a.2.2, (e.confirm,e.name_len) = q ∧ e.global_index.val = id) :
    AtSlot t buf s d q id := by
  obtain ⟨e,mem,key,idx⟩ := found
  obtain ⟨walk,call,sh,_,prefix_,part,len,_,entries⟩ := h.region at_
  have eq : walk.base = d.base := by
    rw [base,← prefix_]
    exact UScalar.eq_of_val_eq (narrow_val walk.base.bv.isLt).symm
  have small := (local_ e mem).2
  have inside : id < walk.globals.length := by rw [len,← idx]; exact small
  have limit := before_end ns.val (show s+1 ≤ ns.val.length from (List.getElem?_eq_some_iff.mp at_).1)
  obtain ⟨lt,row⟩ := List.getElem?_eq_some_iff.mp at_
  rw [before_step lt,row,← h.total,← prefix_,eq] at limit
  have upper : t.total.val < 2^32 := t.total.bv.isLt
  obtain ⟨_,val,run⟩ := DriverBindRegions.entry (e := e) (b := d.base) (by omega)
  refine ⟨walk,e,_,call,sh,eq,key,idx,?_,by rw [val,idx],run,List.getElem?_eq_getElem inside,?_⟩
  · rw [entries,eq]; exact List.mem_map_of_mem mem
  · rw [← eq,← List.getElem?_drop,← List.getElem?_take_of_lt (idx ▸ small : id < width a),← part]
    exact List.getElem?_eq_getElem inside

#print axioms slot
end DriverNumberedOrigins
