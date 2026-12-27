import LinkArchiveBuckets
import LinkKeyNumbering

/-! Visit the routed rows in order. A miss runs the translated
vacant branch, consuming one metadata slot. The final provider bits
can be attached immediately since neither the comparison nor the
ordinal key observes them. -/
open Aeneas Aeneas.Std Result ArchiveProbe ArchiveProbe.bald_resolve_lazy_shard ArchiveProbe.bald_resolve_lazy_buffers
namespace LinkReference.Archive
set_option maxHeartbeats 3600000

structure Filling where
  table : Shard
  used : Std.Usize

namespace Filling

def step (home : Bucket) (t : Catalog) (i : Nat) (x : Filling) (q : Keys.Stamp) :
    Result Filling := do
  let hit ← find x.table q
  match hit with
  | some _ => ok x
  | none =>
    let (e,used) ← LazyEntry.impl.fresh q.confirm q.length (Keys.hostIndex (t.start i)) x.used
    let ordinal ← NameOrdinal.impl.with_flags e.ordinal (t.multi i q) (t.dup i q)
    ok ⟨insert home x.table { e with ordinal },used⟩

structure Tracks (home : Bucket) (t : Catalog) (i : Nat) (x : Filling) (ss : List Keys.Stamp) : Prop where
  count : x.used.val = ss.length
  placed : Distributed home x.table (ss.map (t.pack i))

variable {t : Catalog} {home : Bucket} {i : Nat} {x : Filling} {q : Keys.Stamp}
    {ss qs : List Keys.Stamp}

theorem next_index (order : t.names i = Keys.Extra.order ss (q :: qs)) (miss : q ∉ ss) :
    q ∈ t.names i ∧ t.position i q = t.start i + ss.length := by
  change t.names i = Keys.Extra.order (Keys.Extra.appendNew ss q) qs at order
  rw [Keys.Extra.appendNew,ite_eq_right miss] at order
  rw [Catalog.position,order,Keys.Extra.member,Keys.Extra.stable _ _ q (by simp),
    List.idxOf_append,ite_eq_right miss]
  simp

theorem Tracks.next (h : Tracks home t i x ss) (fit : t.Fits) (lt : i < 16)
    (order : t.names i = Keys.Extra.order ss (q :: qs)) :
    ∃ y, step home t i x q = ok y ∧ Tracks home t i y (Keys.Extra.appendNew ss q) := by
  rw [step,found h.placed.covers,Keys.Extra.appendNew]
  by_cases mem : q ∈ ss
  · rw [ite_eq_left mem,ite_eq_left mem]
    exact ⟨x,by simp only [bind_ok],h⟩
  rw [ite_eq_right mem,ite_eq_right mem]
  obtain ⟨has,eq⟩ := next_index order mem
  have bound := (fit.inside lt has).2.2
  have space := fit.packed
  have base : (Keys.hostIndex (t.start i)).val = t.start i := Keys.host_index (by omega)
  have pos : (Keys.hostIndex (t.position i q)).val = t.position i q := Keys.host_index (by omega)
  obtain ⟨p,add,hp⟩ := Keys.returned (UScalar.add_spec (x := Keys.hostIndex (t.start i)) (y := x.used)
    (by rw [UScalar.max_USize_eq,base,h.count]; omega))
  have same : p = Keys.hostIndex (t.position i q) := by
    apply UScalar.eq_of_val_eq
    rw [hp,base,h.count,pos,eq]
  subst p
  obtain ⟨u,inc,hu⟩ := Keys.following x.used (by rw [h.count]; omega)
  obtain ⟨a,b,_,new,flags,_,_⟩ := create (Keys.hostIndex (t.position i q))
    (by rw [pos]; omega) (t.multi i q) (t.dup i q)
  have pack : t.pack i q = ⟨q.confirm,b,q.length⟩ := by
    have alloc : t.allocate i q = ok b := by simp [Catalog.allocate,new,flags]
    rw [Catalog.pack,alloc]; rfl
  refine ⟨⟨insert home x.table (t.pack i q),u⟩,?_,?_,?_⟩
  · simp [LazyEntry.impl.fresh,Keys.bothInc add,new,core.option.Option.expect,
      Keys.bothInc inc,flags,pack]
  · rw [hu,h.count,List.length_append]; rfl
  · rw [List.map_append]; exact h.placed.add (t.pack i q)

end Filling
end LinkReference.Archive
