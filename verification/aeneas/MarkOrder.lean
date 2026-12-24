import LateMarks
import RootMarks

/-! The parts of the marking in the order in which `gc_early`, `gc_drain` and `gc_finish` run them. -/
open Aeneas Aeneas.Std Result bald_gc_closure bald_gc_unwind bald_gc_unwind.late bald_gc_unwind.roots bald_gc_unwind.conditional
open ChaseWaiting ConditionalEdges LateMarks RootMarks
namespace MarkOrder
variable {M : Type} {held : M → Set Id} {follows : Id → Id → Prop} {names : Set Id → Set Id} {kept : Id → Prop}

/-- The pinned sections and the entry point, a drain and the fixpoint, then the late roots and the last marking. The late
marking has one more group if the link has markers such as `__start_x`. `more` says that it has something to follow. This
follows the Rust by hand, since the functions around these parts do not translate. -/
def marking (late : Late M) (pins : Roots M) (all : Roots M) (pinned entry late_ : Slice Id) (early : Slice ArmedFdeGroup)
    (earlyShared : Std.Usize) (groups : Slice ArmedFdeGroup) (shared : Std.Usize) (more metadata : Bool) (m : M) : Result M := do
  let (w,m) ← mark_roots pins pinned (alloc.vec.Vec.new _) m
  let (w,m) ← mark_roots all entry w m
  let m ← late.conditionalPassesInst.drain m w
  let m ← fixpoint late.conditionalPassesInst m early earlyShared
  let (w,m) ← mark_roots all late_ (alloc.vec.Vec.new _) m
  mark_late late m groups shared w (more || !w.val.isEmpty) metadata

private theorem two_roots {pins all : Roots M} (a : Answers pins held kept) (b : Answers all held fun _ => True) (pinned entry : Slice Id)
    {w1 w2 : alloc.vec.Vec Id} {m m1 m2 : M} (none_ : held m = ∅) (r1 : mark_roots pins pinned (alloc.vec.Vec.new _) m = ok (w1,m1))
    (r2 : mark_roots all entry w1 m1 = ok (w2,m2)) :
    held m2 = {s | s ∈ pinned.val ∧ kept s} ∪ {s | s ∈ entry.val} ∧ ∀ n, n ∈ w2.val ↔ n ∈ held m2 := by
  obtain ⟨s1,l1⟩ := mark_roots_exact a pinned r1
  obtain ⟨s2,l2⟩ := mark_roots_exact b entry r2
  refine ⟨by rw [s2,s1,none_]; simp,fun n => ?_⟩
  rw [l2,l1,none_]
  have up : n ∈ held m1 → n ∈ held m2 := fun h => by rw [s2]; exact .inl h
  by_cases mid : n ∈ held m1 <;> simp [mid,up]

/-- The marks at the end are the least set that holds the roots, early and late, is closed under all edges and holds what
kept metadata names. That the marking runs in two steps does not show. -/
theorem marking_exact (late : Late M) (c : Marking late.conditionalPassesInst.MarksInst held follows)
    (asks : ChaseSteps.Asks late.conditionalPassesInst.MarksInst held) (together : Together late.conditionalPassesInst held follows)
    (named : Named late held names) (monotone : ∀ s t, s ⊆ t → names s ⊆ names t) {pins all : Roots M} (a : Answers pins held kept)
    (b : Answers all held fun _ => True) (pinned entry late_ : Slice Id) (early groups : Slice ArmedFdeGroup) (earlyShared shared : Std.Usize)
    (armed : Armed early.val earlyShared.val) (armed' : Armed groups.val shared.val) (sub : ∀ G ∈ early.val, G ∈ groups.val)
    (more metadata : Bool) (same : more = false → ∀ G ∈ groups.val, G ∈ early.val) {m m' : M} (none_ : held m = ∅)
    (run : marking late pins all pinned entry late_ early earlyShared groups shared more metadata m = ok m') :
    held m' = Least (fun a b => Kept groups.val a b ∨ follows a b) (if metadata then names else fun _ => ∅)
      ({s | s ∈ pinned.val ∧ kept s} ∪ {s | s ∈ entry.val} ∪ {s | s ∈ late_.val}) := by
  unfold marking at run
  obtain ⟨⟨w1,m1⟩,r1,run⟩ := ScanFrames.split run
  obtain ⟨⟨w2,m2⟩,r2,run⟩ := ScanFrames.split run
  obtain ⟨m3,r3,run⟩ := ScanFrames.split run
  obtain ⟨m4,r4,run⟩ := ScanFrames.split run
  obtain ⟨⟨w5,m5⟩,r5,run⟩ := ScanFrames.split run
  simp only [uncurry] at r2 r3 run
  obtain ⟨first,listed⟩ := two_roots a b pinned entry none_ r1 r2
  obtain ⟨added,closed⟩ := together.drain _ _ _ r3 (fun n h => (listed n).mp h) fun n h => .inl ((listed n).mpr h)
  have middle := fixpoint_exact _ c asks together early earlyShared armed closed r4
  have closed4 : Closed (fun a b => Kept early.val a b ∨ follows a b) (held m4) := by
    rw [middle]
    rintro x y e ⟨z,hz,path⟩
    exact ⟨z,hz,path.tail e⟩
  obtain ⟨s5,l5⟩ := mark_roots_exact b late_ r5
  have fresh : ∀ n, n ∈ w5.val ↔ n ∈ held m5 ∧ n ∉ held m4 := fun n => by rw [l5]; simp
  have ends := mark_late_exact late c asks together named monotone groups shared armed' (more || !w5.val.isEmpty) metadata (w := w5) (by
      split
      · refine ⟨fun n h => ((fresh n).mp h).1,fun n h => ?_⟩
        by_cases old : n ∈ held m4
        · exact .inr fun k e => by rw [s5]; exact .inl (closed4 n k (.inr e) old)
        · exact .inl ((fresh n).mpr ⟨h,old⟩)
      · rename_i quiet
        simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_true,Bool.not_eq_false,List.isEmpty_iff] at quiet
        have still : held m5 = held m4 := by
          refine Set.Subset.antisymm (fun n h => ?_) (by rw [s5]; exact Set.subset_union_left)
          by_contra no
          have := (fresh n).mpr ⟨h,no⟩
          rw [quiet.2] at this
          exact List.not_mem_nil this
        rw [still]
        exact fun x y e hx => closed4 x y (e.imp_left fun ⟨G,mem,k⟩ => ⟨G,same quiet.1 G mem,k⟩) hx) run
  rw [ends]
  -- Both starts give the same least set, since the early marks are reached from the early roots.
  ext n
  refine ⟨fun h t base closed' m => h t ?_ closed' m,fun h t base closed' m => h t ?_ closed' m⟩
  · rw [s5]
    rintro x (hx | ⟨hx,_⟩)
    · rw [middle] at hx
      obtain ⟨y,hy,path⟩ := hx
      obtain ⟨z,hz,path'⟩ := added.2 y hy
      rw [first] at hz
      have start : z ∈ t := base (.inl hz)
      have next : y ∈ t := by
        clear path hy
        induction path' with
        | refl => exact start
        | tail _ e ih => exact closed' _ _ (.inr e) ih
      clear path'
      induction path with
      | refl => exact next
      | tail _ e ih => exact closed' _ _ (e.imp_left fun ⟨G,mem,k⟩ => ⟨G,sub G mem,k⟩) ih
    · exact base (.inr hx)
  · rintro x (hx | hx)
    · refine base ?_
      rw [s5]
      refine .inl ?_
      rw [middle]
      exact ⟨x,added.1 (by rw [first]; exact hx),.refl⟩
    · exact base (by rw [s5]; exact .inr ⟨hx,trivial⟩)

#print axioms marking_exact
end MarkOrder
