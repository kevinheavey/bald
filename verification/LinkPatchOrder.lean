import LinkPatchParallel

/-! Parallel workers may copy a gap in pieces. An interleaving of
the pieces has the same complete byte stream as the serial writer,
even for one-byte pieces. -/
namespace LinkPatch.Parallel
open Relr Relr.Store Relr.Elf

theorem exclusive {ws : List Write} (apart : ws.Pairwise LinkDelta.Apart) (p : Nat) :
    (events p ws).length ≤ 1 := by
  induction ws with
  | nil => simp [events]
  | cons w ws ih =>
    rw [List.pairwise_cons] at apart
    rw [events,List.filterMap_cons]
    cases h : hit p w with
    | none => exact ih apart.2
    | some b =>
      have inside : ¬ (p < w.offset ∨ w.offset+w.bytes.length ≤ p) := by
        simp only [← miss,h,reduceCtorEq,not_false_eq_true]
      have none : events p ws = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro x m
        have d := apart.1 x m
        unfold LinkDelta.Apart stop at d
        exact (miss _ _).mpr (by omega)
      change ((b :: events p ws).length ≤ 1)
      rw [none]
      exact Nat.le_refl _

theorem events_eq {ws schedule : List Write} {stride : Nat}
    (apart : ws.Pairwise LinkDelta.Apart)
    (ran : schedule.Perm (splitAll stride ws)) (p : Nat) :
    events p schedule = events p ws := by
  have perm : (events p schedule).Perm (events p (splitAll stride ws)) := ran.filterMap (hit p)
  rw [splitAll_events] at perm
  have short := exclusive apart p
  generalize events p ws = history at perm short ⊢
  cases history with
  | nil => exact perm.eq_nil
  | cons x xs =>
    cases xs with
    | nil => exact List.Perm.eq_singleton perm
    | cons => simp at short

theorem same {ws schedule : List Write} {stride : Nat}
    (apart : ws.Pairwise LinkDelta.Apart)
    (ran : schedule.Perm (splitAll stride ws)) (f : File) :
    queue f schedule = queue f ws := by
  funext p
  rw [last_byte,last_byte,events_eq apart ran]

private theorem from_piece (stride o : Nat) (bs : List Nat) :
    ∀ w ∈ pieces stride o bs, ∀ x ∈ w.bytes, x ∈ bs := by
  rw [pieces]
  split
  · simp
  split
  · simp
  · intro w mem x h
    rcases List.mem_cons.mp mem with rfl | later
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop (from_piece stride (o+stride) (bs.drop stride) w later x h)
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

private theorem fits {ws schedule : List Write} {n stride : Nat}
    (room : LinkDelta.Fits n ws) (ran : schedule.Perm (splitAll stride ws)) :
    LinkDelta.Fits n schedule := by
  intro w h
  obtain ⟨x,m,part⟩ := List.mem_flatMap.mp (ran.mem_iff.mp h)
  obtain ⟨bound,width⟩ := room x m
  exact ⟨pieces_bound stride _ n _ bound w part,
    fun b kb => width b (from_piece stride _ _ w part b kb)⟩

theorem complete (old : ByteArray) {ws schedule : List Write} {stride : Nat}
    (apart : ws.Pairwise LinkDelta.Apart) (room : LinkDelta.Fits old.size ws)
    (ran : schedule.Perm (splitAll stride ws)) :
    ∃ b, ByteStore.batch old ws = some b ∧ ByteStore.batch old schedule = some b ∧
      b.size = old.size ∧ bytes b = queue (bytes old) ws := by
  obtain ⟨b,h⟩ := ByteStore.batchTotal old ws room
  obtain ⟨c,k⟩ := ByteStore.batchTotal old schedule (fits room ran)
  obtain ⟨len,serial⟩ := ByteStore.batchExact _ _ _ h
  obtain ⟨size,parallel⟩ := ByteStore.batchExact _ _ _ k
  rw [same apart ran,← serial] at parallel
  refine ⟨b,h,?_,len,serial⟩
  rw [k]
  apply congrArg some
  refine ByteArray.ext_getElem (size.trans len.symm) fun i hi hj => ?_
  have eq := congrFun parallel i
  exact UInt8.toNat_inj.mp (by simpa only [bytes,dite_eq_left hi,dite_eq_left hj] using! eq)

end LinkPatch.Parallel
