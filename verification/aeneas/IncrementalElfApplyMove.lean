import IncrementalElfApply

/-! Supply Moving.move from a successful producer execution. Only range
separation and the original image/room contract concern the allocator. -/
open Aeneas Aeneas.Std Result bald_elf_replace_placed
open ReplacedLink (Layout Placed Moves Free Follows Did)
namespace IncrementalElf.Apply
open Moving (Queue Call Request Resolver Sends Plan requests file Delivery)

variable {F N : Type} {inst : Resolver F} {ctx : F} {rooms : List Room}

/-- Each direct file extent misses the initial rooms. -/
def Separate (rooms : List Room) (rs : List Request) : Prop :=
  ∀ r ∈ rs, (∀ q ∈ rooms, ¬(q.start.val ≤ r.1 ∧ r.1 - q.start.val < q.bytes.val.length)) →
    ∀ q ∈ rooms, q.offset.val + q.bytes.val.length ≤ r.2.1 ∨ r.2.1 + r.2.2.length ≤ q.offset.val

theorem apart {calls : List Call} {rs : List Request}
    (matched : List.Forall₂ (Sends inst ctx rooms) calls rs) (sep : Separate rooms rs) :
    ∀ p ∈ calls, (∀ q ∈ rooms, ¬PutBytes.Holds q p.1) →
      ∀ k, PutBytes.Home inst ctx rooms p.1 k → ∀ q ∈ rooms, AnyOrder.Apart (PutBytes.Room.all q) (k,p.2.val) := by
  induction matched with
  | nil => simp
  | @cons p r ps rs h _ ih =>
    intro c mem
    rcases List.mem_cons.mp mem with rfl | m
    · intro out k home q hq
      have direct := sep r List.mem_cons_self (by rw [← h.1]; exact out) q hq
      rw [← h.2.1,List.length_map] at direct
      rw [h.2.2 k home]
      exact direct
    · exact ih (fun x hx => sep x (List.mem_cons_of_mem _ hx)) c m

theorem writes {old new : Layout N UInt8} {kept gone fresh : List (Placed N UInt8)}
    {initial : Slice Room} {result : Queue} {image out : List Std.U8}
    {rows : List Freed} {sections : List Plain} {machine : Mir.Machine} {kind : Kind}
    (moves : Moves old new kept gone fresh) (free : Free new kept fresh)
    (follows : Follows old new kept)
    (plan : Plan new gone fresh (Mir.trap machine) (fun a n => Mir.clears (kind a n)) image.length)
    (bound : image.length ≤ Std.Usize.max)
    (stamp : ∀ s ∈ new.stamp, s.stop ≤ image.length)
    (good : PutBytes.Good image.length initial.val)
    (same : PutBytes.now image [] initial.val = image)
    (sep : Separate initial.val (requests (Mir.trap machine) gone fresh))
    (oldRows : List.Forall₂ (Abandons inst ctx initial.val) rows gone)
    (newRows : List.Forall₂ (Copies inst ctx initial.val) sections fresh)
    (ran : run inst ctx Mir.body machine kind rows sections initial Moving.empty = ok (.Ok result))
    (delivery : Delivery image result out) :
    out.length = image.length ∧
    Did new gone fresh (bytes (file image)) (bytes (file out)) ∧
    Writes old new (file image) (Production.publish new.zero new.stamp (file out)) ∧
    ∀ j, (∀ p ∈ gone, ¬p.Has j) → (∀ p ∈ fresh, ¬p.Has j) →
      (∀ s ∈ new.stamp, ¬(s.start ≤ j ∧ j < s.stop)) →
      bytes (Production.publish new.zero new.stamp (file out)) j = bytes (file image) j := by
  obtain ⟨calls,last,pending,matched,puts,finished⟩ := produced plan bound oldRows newRows _ _ _ ran
  exact Moving.move moves free follows plan stamp ⟨good,same,apart matched sep⟩ matched puts finished delivery

/-- Err is returned before invoking the continuation. This includes
the real room-overrun path as well as failed offset_of. -/
theorem stops {a : Std.U64} {s : Slice Std.U8} {rs rs' : Slice Room} {q q' : Queue} {msg : String}
    (fail : put inst rs ctx q a s = ok (.Err msg,rs',q')) (next : Stream) :
    send inst ctx a s next rs q = ok (.Err msg) := by
  simp [send,fail]

theorem unmapped {a : Std.U64} {q : Queue} {msg : String}
    (failed : inst.call ctx a = ok (.Err msg)) (next : Stream)
    (machine : Mir.Machine) (kind : Kind) (n : Std.U64) (nz : n.val ≠ 0) (fits : n.val ≤ Std.Usize.max) :
    release inst ctx Mir.body machine kind (a,n,true) next Moving.noRooms q = ok (.Err msg) := by
  simp only [release,Mir.decision,Bool.true_or,↓reduceIte]
  exact stops (Moving.refused _ _ _ (by simp [repeated,fits,nz]) _ failed) next

#print axioms apart
#print axioms writes
#print axioms stops
#print axioms unmapped
end IncrementalElf.Apply
