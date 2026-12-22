import LinkReferenceBsd
import LinkReferenceOrigin

/-! Relate a sorted BSD index to its physical ranlib records and
the order in which the linker sees all providers of the same name. -/
namespace LinkReference.Bsd
open LinkObjects Relr.Elf Relr.Elf.Objects

def RawPair (b : ByteArray) (w strings stop count : Nat) (r : Pair) :=
  ∃ i < count, let pos := w+i*(2*w)
    r.start = strings + number b pos w ∧ r.start < stop ∧
    stringAt b r.start stop = .ok r.name ∧ r.name ≠ [] ∧
    r.offset = number b (pos+w) w

theorem sorted_map {b wide es} (ok : readIndex b .sorted wide = .ok es) :
    let w := if wide then 8 else 4
    let extent := number b 0 w
    let strings := 2*w+extent
    let stop := strings + number b (w+extent) w
    extent % (2*w) = 0 ∧ strings ≤ b.size ∧ stop ≤ b.size ∧
    ∃ rs : List Pair, es = rs.map Pair.entry ∧
      (∀ r ∈ rs, RawPair b w strings stop (extent/(2*w)) r) ∧
      rs.map Pair.name = (rs.map Pair.name).mergeSort (fun a b => decide (a ≤ b)) ∧
      covers stop strings (rs.mergeSort fun x y => x.start ≤ y.start) := by
  obtain ⟨_,_,rest⟩ := bind_read ok
  obtain ⟨_,sizes,rest⟩ := bind_read rest
  obtain ⟨_,bounds,read⟩ := bind_read rest
  obtain ⟨rs,rows,rest⟩ := bind_read read
  obtain ⟨_,ordered,rest⟩ := bind_read rest
  obtain ⟨_,full,eq⟩ := bind_read rest
  cases eq
  have lengths := checked sizes
  have limit := checked bounds
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at lengths limit
  refine ⟨lengths.1,lengths.2,limit.1.1,rs,rfl,?_,eq_of_beq (checked ordered),checked full⟩
  intro r mem
  obtain ⟨i,atRow,raw⟩ := (read_map rows r).mp mem
  obtain ⟨_,bound,rest⟩ := bind_read raw
  obtain ⟨name,decoded,rest⟩ := bind_read rest
  obtain ⟨_,present,eq⟩ := bind_read rest
  cases eq
  refine ⟨i,List.mem_range.mp atRow,rfl,of_decide_eq_true (checked bound),decoded,?_,rfl⟩
  simpa using checked present

private def perName (k : Nat) (e : Ar.Entry) := e.name == k

private theorem stable (order : Order) (es : List Ar.Entry) (k : Nat) :
    (canonical order es).filter (perName k) = es.filter (perName k) := by
  cases order with
  | physical => rfl
  | sorted =>
    let le := fun a b : Ar.Entry => decide (a.name ≤ b.name)
    have equal : (es.filter (perName k)).Pairwise (fun a b => le a b = true) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj _
      have same (n : Nat) (h : n < (es.filter (perName k)).length) :
          (es.filter (perName k))[n].name = k :=
        eq_of_beq (List.mem_filter.mp (List.getElem_mem h)).2
      simp [le,same i hi,same j hj]
    have sub := List.sublist_mergeSort (xs := es) (le := le)
      (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
      (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact fun a b => Nat.le_total a.name b.name)
      equal List.filter_sublist
    have part := sub.filter (perName k)
    simp only [List.filter_filter,Bool.and_self] at part
    exact (part.eq_of_length ((List.mergeSort_perm es le).filter (perName k)).length_eq.symm).symm

def Matches (es : List Ar.Entry) (ms : List Ar.Member) :=
  es.Perm (Ar.expected ms) ∧
    ∀ k, es.filter (perName k) = (Ar.expected ms).filter (perName k)

theorem providers {es order ms}
    (eq : canonical order es = canonical order (Ar.expected ms)) : Matches es ms := by
  constructor
  · cases order with
    | physical => exact List.Perm.of_eq eq
    | sorted =>
      have left : (canonical .sorted es).Perm es := List.mergeSort_perm ..
      rw [eq] at left
      exact left.symm.trans (List.mergeSort_perm ..)
  · intro k
    rw [← stable order es,← stable order (Ar.expected ms),eq]

theorem first_provider {es ms} (same : Matches es ms) (k : Nat) (pool : Nat → Bool) :
    (es.find? (fun e => pool e.offset && e.name == k)).map Ar.Entry.offset =
      (ms.find? (fun m => pool m.offset && LinkResolve.provides k m.object)).map Ar.Member.offset := by
  rw [← Ar.first_provider]
  have ordered := congrArg (List.find? (fun e : Ar.Entry => pool e.offset)) (same.2 k)
  simp [List.find?_filter,perName,Bool.and_comm] at ordered
  simpa [Bool.beq_eq_decide_eq] using congrArg (Option.map Ar.Entry.offset) ordered

end LinkReference.Bsd
