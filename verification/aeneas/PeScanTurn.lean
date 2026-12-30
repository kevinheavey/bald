import PeScanMember
import PeScanFiles

/-! Which turn the walk for GNU ld takes next: the files of the command line that are read by then, or the first entry of the queue. -/
open Aeneas Aeneas.Std Result bald_pe_extract_scan
namespace PeScanRust
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem last_ok {T : Type} (l : List T) : (l.getLast? = none → l = []) ∧ ∀ x, l.getLast? = some x → ∃ r, l = r ++ [x] := by
  refine ⟨fun h => by simpa using h,fun x h => ?_⟩
  exact ⟨l.dropLast,(List.dropLast_append_getLast? x h).symm⟩

theorem min_u64 (a b : Std.U64) : (core.cmp.impls.OrdU64.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdU64.min]
  split <;> scalar_tac

private theorem root_event {o : Option Entry} {r : Option Std.U64} (h : core.option.Option.map
    bald_archive_extract.member_order.ScheduledMembers.next_event.closure.Insts.CoreOpsFunctionFnOnceTupleShared1TupleU64UsizeUsizeU64UsizeU64 o () = ok r) : r = o.map (·.1) := by
  cases o with
  | none => cases same h; rfl
  | some e => obtain ⟨_,a,b⟩ := bind_ok.mp h; cases same a; cases same b; rfl

private theorem heap_event {o : Option Entry} {r : Option Std.U64} (h : core.option.Option.map
    bald_archive_extract.member_order.ScheduledMembers.next_event.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1ReverseTupleU64UsizeUsizeU64UsizeU64 o () = ok r) : r = o.map (·.1) := by
  cases o with
  | none => cases same h; rfl
  | some e => obtain ⟨_,a,b⟩ := bind_ok.mp h; cases same a; cases same b; rfl

/-- **`next_event`** is the first visit that an entry waits for. -/
theorem next_event_ok {m : bald_archive_extract.member_order.ScheduledMembers} {o : Option Std.U64} (good : Good m)
    (h : bald_archive_extract.member_order.ScheduledMembers.next_event m = ok o) :
    (o = none → waits m = []) ∧ ∀ v, o = some v → (∀ e ∈ waits m, v.val ≤ e.1.val) ∧ ∃ e ∈ waits m, e.1.val = v.val := by
  have heap (y : Entry) (l) (e : (m.queue : List Entry) = y::l) : ∀ e ∈ (m.queue : List Entry), y.1.val ≤ e.1.val := by
    have up := good.heap
    rw [e] at up ⊢
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.le_refl _
    · have := up.first.1 z hz; unfold Below at this; omega
  have list (y : Entry) (l) (e : m.roots.val = l ++ [y]) : ∀ e ∈ m.roots.val, y.1.val ≤ e.1.val := by
    have up := good.roots
    rw [e,List.reverse_append] at up
    rw [e]
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · have := (Up.first (l := l.reverse) (by simpa using up)).1 z (by simpa using hz); unfold Below at this; omega
    · cases List.mem_singleton.mp hz; exact Nat.le_refl _
  unfold bald_archive_extract.member_order.ScheduledMembers.next_event at h
  obtain ⟨o1,last,h⟩ := bind_ok.mp h
  cases same last
  obtain ⟨root,r,h⟩ := bind_ok.mp h
  obtain ⟨o2,peek,h⟩ := bind_ok.mp h
  cases same peek
  obtain ⟨queued,q,h⟩ := bind_ok.mp h
  obtain ⟨ln,ls⟩ := last_ok m.roots.val
  unfold waits
  cases el : m.roots.val.getLast? with
  | none =>
    have el' : (alloc.vec.Vec.deref m.roots).val.getLast? = none := by simpa [alloc.vec.Vec.deref] using el
    rw [el'] at r
    cases root_event r
    rw [ln el,List.append_nil]
    cases eq : (m.queue : List Entry) with
    | nil => rw [eq] at q; cases heap_event q; cases same h; exact ⟨fun _ => rfl,nofun⟩
    | cons y l =>
      rw [eq] at q; cases heap_event q; cases same h
      exact ⟨nofun,fun v e => by cases e; rw [← eq]; exact ⟨heap y l eq,y,by rw [eq]; exact List.mem_cons_self,rfl⟩⟩
  | some z =>
    have el' : (alloc.vec.Vec.deref m.roots).val.getLast? = some z := by simpa [alloc.vec.Vec.deref] using el
    rw [el'] at r
    cases root_event r
    obtain ⟨lz,ez⟩ := ls z el
    have lower := list z lz ez
    cases eq : (m.queue : List Entry) with
    | nil =>
      rw [eq] at q; cases heap_event q; cases same h
      exact ⟨nofun,fun v e => by cases e; exact ⟨by simpa using lower,z,by rw [ez]; simp,rfl⟩⟩
    | cons y l =>
      rw [eq] at q; cases heap_event q
      obtain ⟨i,mn,h⟩ := bind_ok.mp h
      cases same mn; cases same h
      refine ⟨nofun,fun v e => ?_⟩
      cases e
      rw [← eq]
      refine ⟨?_,?_⟩
      rotate_left
      · rw [min_u64]
        dsimp only
        rcases Nat.le_total y.1.val z.1.val with le | le
        · exact ⟨y,List.mem_append_left _ (by rw [eq]; exact List.mem_cons_self),(Nat.min_eq_right le).symm⟩
        · exact ⟨z,List.mem_append_right _ (by rw [ez]; simp),(Nat.min_eq_left le).symm⟩
      intro w hw
      rw [min_u64]
      dsimp only
      rcases List.mem_append.mp hw with hw | hw
      · have := heap y l eq w hw; omega
      · have := lower w hw; omega

end PeScanRust
