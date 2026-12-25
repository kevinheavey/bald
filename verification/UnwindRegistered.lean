import UnwindFound
import UnwindWalk

/-! A static program without a search table still finds its records: the startup file registers all of them from its own place on. This proves the
condition `registered` from what the file has there. The order of the records does not matter. -/
namespace SystemLink.Stages
open Meaning Frames

/-- Functions that share no address, in any order. -/
def Disjoint (ss : List Span) : Prop := (∀ s ∈ ss, 0 < s.size) ∧ ss.Pairwise fun s t => s.code+s.size ≤ t.code ∨ t.code+t.size ≤ s.code

def ordered (ss : List Span) : List Span := ss.mergeSort fun s t => s.code ≤ t.code

theorem Disjoint.apart {ss : List Span} (h : Disjoint ss) : Apart (ordered ss) := by
  have perm := List.mergeSort_perm ss fun s t => decide (s.code ≤ t.code)
  have sorted : (ordered ss).Pairwise fun s t => decide (s.code ≤ t.code) = true :=
    List.pairwise_mergeSort (fun a b c x y => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) ss
  have clear := (List.Perm.pairwise_iff (fun h => h.symm) perm).mpr h.2
  refine (sorted.and clear).imp_of_mem fun {s t} ms mt ⟨le,either⟩ => ?_
  have a := h.1 s (perm.mem_iff.mp ms)
  have b := h.1 t (perm.mem_iff.mp mt)
  simp only [decide_eq_true_eq] at le
  omega

def spanOf (r : Frames.Row) : Span := ⟨r.code,r.size,r.record⟩

/-- The records that the file has from `start` on describe these functions. -/
def spans (xs : List Piece) : List Span := ((xs.filterMap Piece.row).map spanOf).filter (·.size != 0)

private theorem count_le {b : ByteArray} {off addr : Nat} : ∀ (xs : List Piece) (p : Nat), Laid b off addr p xs → 8*xs.length ≤ total xs
  | [], _, _ => by simp [total]
  | x :: xs, p, laid => by
    have := count_le xs _ laid.2.2.2
    have big := laid.1
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

private theorem rows_ordered (rs : List Frames.Row) : ((rs.filter (·.size != 0)).mergeSort fun s t => s.code ≤ t.code).map spanOf =
    ordered ((rs.map spanOf).filter (·.size != 0)) := by
  rw [List.map_mergeSort (r := fun s t : Frames.Row => decide (s.code ≤ t.code)) (s := fun s t : Span => decide (s.code ≤ t.code)) (fun _ _ _ _ => rfl)]
  rw [ordered,List.filter_map]
  rfl

theorem listing_laid {c : Case} {start room p : Nat}
    (segment : (c.view.segments.findSome? fun s =>
      if s.kind == 1 && s.vaddr ≤ start && start < s.vaddr+s.filesz then some (s.vaddr+s.filesz-start) else none) = some room)
    (near : c.near start room = some p) {xs : List Piece} (laid : Laid c.bytes p start p xs) (fits : total xs+4 ≤ room) (whole : p+room ≤ c.bytes.size)
    (disjoint : Disjoint (spans xs)) : c.listing start = some ((ordered (spans xs)).map Span.row).toArray := by
  unfold Case.listing
  simp only [segment,near,Option.bind_eq_bind,Option.bind_some]
  have few := count_le xs _ laid
  rw [walk_laid xs room p laid (by omega) (by omega),Option.bind_some,index_laid xs laid (by omega)]
  simp only [Except.toOption,Option.bind_some,List.filter_toArray]
  have same := rows_ordered (xs.filterMap Piece.row)
  have apart : Apart (ordered (spans xs)) := disjoint.apart
  unfold spans at apart ⊢
  rw [← same] at apart ⊢
  generalize ((xs.filterMap Piece.row).filter (·.size != 0)).mergeSort _ = rs at apart ⊢
  have clear : ((List.range (rs.toArray.size-1)).all fun i => decide (rs.toArray[i]!.code+rs.toArray[i]!.size ≤ rs.toArray[i+1]!.code)) = true := by
    simp only [List.all_eq_true,List.mem_range,List.size_toArray,decide_eq_true_eq]
    intro i lt
    rw [getElem!_pos _ i (by simp; omega),getElem!_pos _ (i+1) (by simp; omega)]
    have := (List.pairwise_iff_getElem.mp apart i (i+1) (by simp; omega) (by simp; omega) (by omega)).2
    simpa [spanOf] using this
  have inside : p+total xs+4 ≤ p+room := by omega
  simp only [guard,inside,clear,ite_true]
  simp [spanOf,Span.row,Function.comp_def]

/-- What a file has from `start` on: records up to an end marker, among them these. -/
structure Follows (c : Case) (start : Nat) (ds : List (Described × Nat)) (room p : Nat) (xs : List Piece) : Prop where
  segment : (c.view.segments.findSome? fun s =>
    if s.kind == 1 && s.vaddr ≤ start && start < s.vaddr+s.filesz then some (s.vaddr+s.filesz-start) else none) = some room
  near : c.near start room = some p
  laid : Laid c.bytes p start p xs
  fits : total xs+4 ≤ room
  whole : p+room ≤ c.bytes.size
  disjoint : Disjoint (spans xs)
  has : ∀ x ∈ ds, ∃ code, Listing.codeOf c x.1 = some code ∧ ⟨code,x.1.size,x.2⟩ ∈ spans xs

theorem Follows.found {c : Case} {start room p : Nat} {ds : List (Described × Nat)} {xs : List Piece} (h : Follows c start ds room p xs) :
    ∃ rows, c.listing start = some rows ∧ Listing.found c rows ds = true := by
  refine ⟨_,listing_laid h.segment h.near h.laid h.fits h.whole h.disjoint,found_of_apart c h.disjoint.apart fun x mem => ?_⟩
  obtain ⟨code,is,row⟩ := h.has x mem
  exact ⟨code,is,List.mem_mergeSort.mpr row⟩

/-- The startup file of a static program registers all records from its own place on. -/
theorem registered_of_follows {c : Case} {ds : List (Described × Nat)} (each : ∀ x ∈ c.present, Frames.named (c.data x.1) = true →
    ∃ room p xs, Follows c x.2 (ds.filter fun (d,_) => c.program.atoms[x.1]!.file ≤ c.program.atoms[d.atom]!.file) room p xs) :
    Listing.registered c ds = true := by
  simp only [Listing.registered,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true]
  right
  rintro ⟨i,start⟩ mem
  cases named : Frames.named (c.data i) with
  | false => exact .inl rfl
  | true =>
    obtain ⟨room,p,xs,h⟩ := each _ mem named
    obtain ⟨rows,listing,found⟩ := h.found
    simp only [listing,Option.any_some]
    exact .inr found

#print axioms registered_of_follows
#print axioms Disjoint.apart
#print axioms listing_laid
end SystemLink.Stages
