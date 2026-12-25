import ProviderPick

/-! What the drain queues for an undefined name of a member that it has
loaded: a reference to the provider that the scan reaches first from that
member, unless the provider is loaded already. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
namespace MemberReference

open ProviderPick (Ready row label several stored number Sooner)
abbrev Table := bald_resolve_lazy_table.LazyTable
abbrev Entry := bald_resolve_extract_queue.QueueEntry
abbrev Member := bald_resolve_lazy_providers.MemberIndex

/-- An ordinary reference to a provider. It waits in the queue until its
turn, whatever is defined by then. -/
structure Plain (q : Entry) (e : bald_resolve_lazy_table.EntryRef) (m : Member) (hidden : Bool) : Prop where
  entry : q.entry = e
  member : q.member = some m
  ordinary : q.upgrade_common = false
  waits : q.blocked = false ∧ q.after_provider = false ∧ q.expression = false
  visible : q.local = hidden

/-- No reference is blocked if Bald may load any archive again. -/
theorem blocks_free {o : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder} (free : o.skip_backward = false) (i r : Std.Usize) :
    o.blocks i r = ok false := by
  unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.blocks
  simp only [free,Bool.false_eq_true,ite_false]

/-- A reference is not blocked if GNU ld still comes to the archive. -/
theorem blocks_near {o : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder} (gnu : o.lld = false) {i r : Std.Usize}
    (near : o.backward i r = ok false) : o.blocks i r = ok false := by
  unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.blocks bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.common_backward
  simp only [gnu,Bool.false_eq_true,ite_false]
  split
  · exact (Straight.pass near _).trans rfl
  · rfl

/-- With the provider that `pick` chooses. -/
theorem queued {t : Table} {e : bald_resolve_lazy_table.EntryRef} {r : Std.Usize} {m : Member} (live : Slice Bool)
    (hidden : Bool) (pick : t.pick e r = ok m) (inside : number m < live.val.length) (free : ∀ j : Std.Usize, j.val = number m → t.order.blocks j r = ok false) :
    ∃ res, bald_resolve_extract_queue.QueueEntry.from_member t e r live hidden = ok res ∧
      ((live.val[number m]? = some true ∧ res = none) ∨
        (live.val[number m]? = some false ∧ ∃ q, res = some q ∧ Plain q e m hidden)) := by
  obtain ⟨i,r1,ei⟩ := ProviderPick.index_exact m
  obtain ⟨b,r2,eb⟩ := Straight.result (Slice.index_usize_spec live i (by rw [ei]; exact inside))
  have here : live.val[number m]? = some b := by rw [← ei,eb]; exact List.getElem?_eq_getElem _
  cases b with
  | true =>
    refine ⟨none,?_,.inl ⟨here,rfl⟩⟩
    exact (Straight.pass pick _).trans ((Straight.pass r1 _).trans (Straight.pass r2 _))
  | false =>
    have open_ := free i ei
    let q : Entry := ⟨e,some m,m,false,false,false,hidden,false,false,false,false⟩
    refine ⟨some q,?_,.inr ⟨here,q,rfl,?_⟩⟩
    · refine (Straight.pass pick _).trans ((Straight.pass r1 _).trans ((Straight.pass r2 _).trans ?_))
      refine (Straight.pass (x := t.order) rfl _).trans ((Straight.pass open_ _).trans ?_)
      exact Straight.pass (x := (⟨e,some m,m,false,false,false,false,false,false,false,false⟩ : Entry)) rfl _
    · exact ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,rfl⟩

/-- A name of one archive leads to its member. -/
theorem queued_only {t : Table} {e : bald_resolve_lazy_table.EntryRef} {r : Std.Usize} {meta_} (live : Slice Bool)
    (hidden : Bool) (h : stored t e = some meta_) (some_ : 0 < label e) (one : several e = false)
    (inside : number meta_.any_member < live.val.length) (free : t.order.skip_backward = false) :
    ∃ res, bald_resolve_extract_queue.QueueEntry.from_member t e r live hidden = ok res ∧
      ((live.val[number meta_.any_member]? = some true ∧ res = none) ∨
        (live.val[number meta_.any_member]? = some false ∧ ∃ q, res = some q ∧ Plain q e meta_.any_member hidden)) :=
  queued live hidden (ProviderPick.pick_only h some_ one r).1 inside fun j _ => blocks_free free j r

/-- A name of several archives leads to the one that comes first in the scan. -/
theorem queued_first {t : Table} {inputs : Nat} (ready : Ready t inputs) (plain : t.default_guards.entries = [])
    {e : bald_resolve_lazy_table.EntryRef} {meta_} (h : stored t e = some meta_) (some_ : 0 < label e) (many : several e = true)
    (r : Std.Usize) (hr : r.val < inputs) {ps : Slice bald_resolve_lazy_providers.Provider}
    (found : row t (label e) = some ps) (any : ps.val ≠ []) (within : ∀ p ∈ ps.val, number p.member < inputs)
    (live : Slice Bool) (size : live.val.length = inputs) (hidden : Bool) (free : t.order.skip_backward = false) :
    ∃ m, (∃ p ∈ ps.val, p.member = m) ∧ (∀ p ∈ ps.val, p.member = m ∨ Sooner t r.val (number m) (number p.member)) ∧
      ∃ res, bald_resolve_extract_queue.QueueEntry.from_member t e r live hidden = ok res ∧
        ((live.val[number m]? = some true ∧ res = none) ∨ (live.val[number m]? = some false ∧ ∃ q, res = some q ∧ Plain q e m hidden)) := by
  obtain ⟨m,pick,mem,first⟩ := ProviderPick.pick_first ready plain h some_ many r hr found any within
  obtain ⟨p,hp,eq⟩ := mem
  exact ⟨m,⟨p,hp,eq⟩,first,queued live hidden pick (by rw [size,← eq]; exact within p hp) fun j _ => blocks_free free j r⟩

#print axioms blocks_near
#print axioms queued_only
#print axioms queued_first
end MemberReference
