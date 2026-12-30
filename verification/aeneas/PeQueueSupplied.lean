import PeQueueGroup
import PeQueueTurns

/-! What Bald's queue takes for granted, and what holds between its steps. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member Ahead Due Known News Steps Meant Lists)

/-- What was read of a member is what the member says, but for names that the walk has met before. -/
structure Right (spot : Place) (s : State) (m : Member) (l : Loaded) : Prop where
  plain : l.parsed.anti_dependencies.val = []
  spelt : ∀ x ∈ l.parsed.alternates.val, x.1.val.map (·.val) = spot.key x.2.1.val
  news : News (s.defined · = true) (Known s) (spot.w.member m) (readsOf l.parsed l.fresh)

variable {L I N C : Type}

/-- What Bald's queue needs of a loader. `good` is what holds of the loader while the walk is in a state. -/
structure Loads (spot : Place) (li : Load L C) (good : State → L → Prop) : Prop where
  /-- It is only asked for members that define the name that they are loaded for. -/
  lists : Lists spot.w
  /-- It holds when the walk has met more names. -/
  later : ∀ {s t : State} {l : L}, good s l → (∀ id, s.defined id = true → t.defined id = true) → (∀ id, s.needed id = true → t.needed id = true) →
    t.pulled = s.pulled → good t l
  one : ∀ {s : State} {q : Queue} {l l' : L} {m : Std.Usize × Std.U64} {reason : Std.Usize} {fetching frontier x}, good s l → s.pulled (plainly m) = false → reason.val ∈ (spot.w.member (plainly m)).defines →
    Shows spot q {s with pulled := PeQueue.mark s.pulled (plainly m), loaded := s.loaded ++ [.member (plainly m) reason.val]} →
    bald_archive_extract.IdState.frontier q.selection.state fetching 0#u64 = ok frontier → li.load l m reason frontier = ok (.Ok x,l') →
    good {s with pulled := PeQueue.mark s.pulled (plainly m)} l' ∧ ∀ y, li.coreconvertIntoSelf_LoadedLoadedInst.into x = ok y → Right spot s (plainly m) y
  many : ∀ {s : State} {l l' : L} {members : Slice Wanted} {stop : Bool} {loaded : alloc.vec.Vec Loaded}, good s l → (members.val.map (·.1)).Nodup →
    (∀ x ∈ members.val, s.pulled (plainly x.1) = false) → (∀ x ∈ members.val, x.2.val ∈ (spot.w.member (plainly x.1)).defines) → li.load_run l members stop = ok (loaded,l') →
    good {s with pulled := PeQueue.marks s.pulled ((members.val.take loaded.val.length).map plain)} l' ∧
      List.Forall₂ (fun x y => Right spot s (plainly x.1) y) (members.val.take loaded.val.length) loaded.val

/-- What a run of the queue takes for granted. -/
structure Supplied (spot : Place) (key : Nat → List Nat) (li : Load L C) (ii : core.ops.function.Fn I Std.Usize (Option bald_pe_library_index.LibraryIndex))
    (ni : core.ops.function.Fn N (Std.Usize × Std.Usize) (Slice Std.U8)) (good : State → L → Prop) (d : Drain L I N) : Prop where
  banned : d.banned.keys = []
  /-- No exports of members that are only known from an earlier walk. -/
  late : d.late_exports.entries = []
  /-- What the libraries offer. -/
  library : ∀ slot o, ii.call d.lookups.1 slot = ok o → match o with
    | none => spot.w.index slot.val = []
    | some l => Indexed key ni d.lookups.2 slot l (spot.w.index slot.val)
  loader : Loads spot li good

/-- What a run doesn't change. -/
def Same (d e : Drain L I N) : Prop := e.lookups = d.lookups ∧ e.banned = d.banned ∧ e.late_exports = d.late_exports

theorem Same.refl (d : Drain L I N) : Same d d := ⟨rfl,rfl,rfl⟩

theorem Same.trans {d e f : Drain L I N} (h : Same d e) (k : Same e f) : Same d f := ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.trans h.2.2⟩

theorem Same.supplied {spot : Place} {key : Nat → List Nat} {li : Load L C} {ii : core.ops.function.Fn I Std.Usize (Option bald_pe_library_index.LibraryIndex)}
    {ni : core.ops.function.Fn N (Std.Usize × Std.Usize) (Slice Std.U8)} {good : State → L → Prop} {d e : Drain L I N} (same_ : Same d e)
    (h : Supplied spot key li ii ni good d) : Supplied spot key li ii ni good e :=
  ⟨by rw [same_.2.1]; exact h.banned,by rw [same_.2.2]; exact h.late,by rw [same_.1]; exact h.library,h.loader⟩

/-- **What holds between the steps**, of the queue and the loader. -/
structure Held (spot : Place) (good : State → L → Prop) (q : Queue) (l : L) (s : State) : Prop where
  shows : Shows spot q s
  due : Due s
  ahead : Ahead spot.w spot.news s
  meant : Meant spot.w s
  good : good s l

/-- The loader goes on when the walk does something else than loading. -/
theorem Held.next {spot : Place} {li : Load L C} {good : State → L → Prop} (loader : Loads spot li good) {q r : Queue} {l : L} {s t : State} (h : Held spot good q l s)
    (shows : Shows spot r t) (due : Due t) (meant : Meant spot.w t) (grows : PeQueue.Grows s t) : Held spot good r l t :=
  ⟨shows,due,h.ahead.grows grows,meant,loader.later h.good grows.defined grows.needed grows.pulled⟩

end PeQueueRust
