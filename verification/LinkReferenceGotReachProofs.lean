import LinkReferenceGotReach
import LinkReferenceLoongArchFields
import LinkReferenceRiscVFields
import LinkReferenceArchProofs

/-! A direct address sequence which fits the instruction fields must
survive the conservative interval check used for GOT selection. -/
namespace LinkReference.Arch.GotReach
open LinkObjects LinkPlan

/-- Reintroducing slots can add edges from the table. If all the
selected ids were live without these edges, section GC still keeps
the whole list in order, even when the table contents change. -/
theorem kept_after_slots {s t : Source} {r : Resolve} {ps qs : List Part}
    (gc : s.gc = true) (roots : s.roots ⊆ t.roots) (more : edges s r ⊆ edges t r)
    (selected : ∀ p ∈ qs, belongs t p.block)
    (ids : qs.map (·.block.id) ⊆ (keptBy s r Part.block ps).map (·.block.id)) :
    keptBy t r Part.block qs = qs := by
  have grow : LinkResolve.live s.roots (edges s r) ⊆ LinkResolve.live t.roots (edges t r) := by
    intro x h
    rw [LinkResolve.live_exact] at h ⊢
    induction h with
    | root h => exact .root (roots h)
    | step _ edge ih => exact .step ih (more edge)
  unfold keptBy
  rw [List.filter_eq_self.mpr (show ∀ p ∈ qs, (belongs t ∘ Part.block) p from selected)]
  apply List.filter_eq_self.mpr
  intro q mem
  obtain ⟨p,keep,eq⟩ := List.mem_map.mp (ids (List.mem_map.mpr ⟨q,mem,rfl⟩))
  have live := (List.mem_filter.mp keep).2
  simp [reachable,gc] at live
  simp only [Function.comp_apply,reachable,Bool.or_eq_true,List.contains_iff_mem]
  exact .inr (eq ▸ grow live)

/-- Script output still passes through the checked load allocator.
A live label in a file without a declared header starts beyond the
x0 and C.LUI ranges, even at a script-specified address. -/
theorem resident {j : Job} {s : Slot} {x : Nat}
    (ordinary : j.options.declaredFileHdr = false)
    (ok : Supported j) (here : s ∈ slots j) (inside : x ≤ s.part.size) :
    0x400000 ≤ s.piece.addr + x ∧ s.piece.addr + x < 2^47 := by
  obtain ⟨mem,_,left,right,_⟩ := slot_span here
  obtain ⟨base,_,limit,_⟩ := Packing.bounds mem
  have top : endAt j < 2^47 := ok.1
  change s.output.region.stop ≤ endAt j at limit
  simp only [headerBase,ordinary,Bool.false_and,Bool.false_eq_true,ite_false,origin] at base
  unfold Packing.Piece.stop at right
  unfold Slot.part at inside
  omega

theorem auipc {first last low high pc dest a b : Nat} {w' : Nat × Nat}
    (src : first ≤ pc ∧ pc ≤ last) (dst : low ≤ dest ∧ dest ≤ high)
    (ok : RiscV.pair a b ((dest : Int) - pc) = .ok w') :
    overlaps first last low high := by
  obtain ⟨_,h,_⟩ := bind_read ok
  have range := checked h
  simp only [decide_eq_true_eq] at range
  simp only [overlaps,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem page {first last low high pc dest a w : Nat}
    (src : first ≤ pc ∧ pc ≤ last) (dst : low ≤ dest ∧ dest ≤ high)
    (ok : LoongArch.page a pc dest = .ok w) :
    overlaps first last low high := by
  obtain ⟨_,_,step⟩ := bind_read ok
  obtain ⟨_,h,_⟩ := bind_read step
  have range := checked h
  simp only [decide_eq_true_eq] at range
  simp only [overlaps,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem pcaddi {first last low high pc dest rd w : Nat}
    (src : first ≤ pc ∧ pc ≤ last) (dst : low ≤ dest ∧ dest ≤ high)
    (ok : LoongArch.pcaddi rd ((dest : Int) - pc) = .ok w) :
    overlaps first last low high := by
  obtain ⟨_,encoded,_⟩ := bind_read ok
  obtain ⟨_,h,_⟩ := bind_read encoded
  have range := checked h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at range
  simp only [overlaps,Bool.and_eq_true,decide_eq_true_eq]
  omega

end LinkReference.Arch.GotReach
