import JobserverTokens
import Straight

/-! Tokens that a job holds keep their bytes and order, and the sender retries only the byte that did not go out. -/
open Aeneas Aeneas.Std Result
namespace bald_jobserver_tokens
set_option linter.unusedSimpArgs false

theorem record_exact (s : State) (t : Std.U8) (room : s.tokens.val.length < Std.Usize.max) :
    ∃ r, State.record s t = ok r ∧ r.tokens.val = s.tokens.val ++ [t] ∧
      r.peak.val = max s.peak.val (s.tokens.val.length + 1) ∧ r.stopped = s.stopped := by
  obtain ⟨v,run,value⟩ := Straight.result (alloc.vec.Vec.push_spec s.tokens t room)
  unfold State.record
  simp only [run,bind_ok,bind_tc_ok,lift]
  refine ⟨_,rfl,value,?_,rfl⟩
  simp only [core.cmp.impls.OrdUsize.max_val,alloc.vec.Vec.len_val,alloc.vec.Vec.length,value,List.length_append,
    List.length_singleton]

/-- A detached batch is the suffix of the requested length. -/
theorem detach_exact (s : State) (count : Std.Usize) (held : count.val ≤ s.tokens.val.length) :
    ∃ v r, State.detach s count = ok (v,r) ∧ v.val = s.tokens.val.drop (s.tokens.val.length - count.val) ∧
      r.tokens.val = s.tokens.val.take (s.tokens.val.length - count.val) ∧ r.peak = s.peak ∧ r.stopped = s.stopped := by
  have len : (alloc.vec.Vec.len s.tokens).val = s.tokens.val.length := by simp
  obtain ⟨z,run,wrapped,value⟩ := Straight.minusSize (alloc.vec.Vec.len s.tokens) count (by omega)
  rw [len] at value
  unfold State.detach
  simp only [run,wrapped,lift,bind_ok,bind_tc_ok,alloc.vec.Vec.split_off]
  rw [ite_eq_left (by omega)]
  simp only [bind_ok,bind_tc_ok]
  refine ⟨_,{ s with tokens := _ },rfl,?_,?_,rfl,rfl⟩ <;> simp only [alloc.vec.Vec.from_val,value]

theorem drain_exact (s : State) : ∃ v r, State.drain s = ok (v,r) ∧ v = s.tokens ∧ r.tokens.val = [] ∧
    r.peak = s.peak ∧ r.stopped = s.stopped := by
  refine ⟨s.tokens,{ s with tokens := alloc.vec.Vec.new _ },?_,rfl,rfl,rfl,rfl⟩
  simp only [State.drain,core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,bind_tc_ok,uncurry]
/-- The state after a run of reads. -/
def recordAll (s : State) : List Std.U8 → Result State
  | [] => ok s
  | t :: l => do
    let s ← State.record s t
    recordAll s l

theorem recordAll_exact (s : State) (l : List Std.U8) (room : s.tokens.val.length + l.length ≤ Std.Usize.max) :
    ∃ r, recordAll s l = ok r ∧ r.tokens.val = s.tokens.val ++ l ∧
      r.peak.val = max s.peak.val (if l = [] then 0 else s.tokens.val.length + l.length) := by
  induction l generalizing s with
  | nil => exact ⟨s,rfl,by simp,by simp⟩
  | cons t l ih =>
    rw [List.length_cons] at room
    obtain ⟨r,run,held,peak,-⟩ := record_exact s t (by omega)
    obtain ⟨e,runs,all,top⟩ := ih r (by rw [held,List.length_append,List.length_singleton]; omega)
    refine ⟨e,by simp only [recordAll,run,runs,bind_ok,bind_tc_ok],by rw [all,held,List.append_assoc]; rfl,?_⟩
    rw [top,peak,held,List.length_append,List.length_singleton,List.length_cons,ite_eq_right (List.cons_ne_nil _ _)]
    split
    · next h => subst h; simp
    · omega

/-- Cancellation returns every byte that was read once: the idle suffix first, then the rest with any late reads. -/
theorem cancellation_exact (s : State) (empty : s.tokens.val = []) (held late : List Std.U8) (idle : Std.Usize)
    (within : idle.val ≤ held.length) (room : held.length + late.length ≤ Std.Usize.max) :
    ∃ batch rest e, (do
        let s ← recordAll s held
        let (batch,s) ← State.detach s idle
        let s ← recordAll s late
        let (rest,s) ← State.drain s
        ok (batch,rest,s)) = ok (batch,rest,e) ∧
      batch.val = held.drop (held.length - idle.val) ∧ rest.val = held.take (held.length - idle.val) ++ late ∧
      e.tokens.val = [] := by
  obtain ⟨a,runA,heldA,-⟩ := recordAll_exact s held (by rw [empty,List.length_nil]; omega)
  rw [empty,List.nil_append] at heldA
  obtain ⟨batch,b,runB,batchEq,heldB,-⟩ := detach_exact a idle (by rw [heldA]; exact within)
  rw [heldA] at batchEq heldB
  obtain ⟨c,runC,heldC,-⟩ := recordAll_exact b late (by rw [heldB,List.length_take]; omega)
  obtain ⟨rest,e,runD,restEq,emptyE,-⟩ := drain_exact c
  refine ⟨batch,rest,e,?_,batchEq,by rw [restEq,heldC,heldB],emptyE⟩
  simp only [runA,runB,runC,runD,bind_ok,bind_tc_ok,uncurry]

/-- The failures after which the sender waits and tries again. -/
def Retryable (e : core.io.error.ErrorKind) : Prop := e = .Interrupted ∨ e = .WouldBlock

section Sending
variable {W T : Type} (write : core.ops.function.FnMut W Std.U8 (core.result.Result Unit core.io.error.ErrorKind))
  (wait : core.ops.function.FnMut T Unit Unit)

/-- How a list of bytes goes out: a byte that fails for a passing reason is tried again after one wait, and any other
outcome moves on to the next byte. -/
inductive Sends : List Std.U8 → W × T → W × T → Prop
  | done (s) : Sends [] s s
  | sent {b l w t w' e} (r : write.call_mut w b = ok (.Ok (),w')) (next : Sends l (w',t) e) : Sends (b :: l) (w,t) e
  | lost {b l w t w' e k} (r : write.call_mut w b = ok (.Err k,w')) (kind : ¬ Retryable k) (next : Sends l (w',t) e) :
      Sends (b :: l) (w,t) e
  | again {b l w t w' t' e k} (r : write.call_mut w b = ok (.Err k,w')) (kind : Retryable k)
      (waited : wait.call_mut t () = ok ((),t')) (next : Sends (b :: l) (w',t') e) : Sends (b :: l) (w,t) e

private theorem next_byte (it : core.slice.iter.Iter Std.U8) (b : Std.U8) (l : List Std.U8)
    (h : it.slice.val.drop it.i = b :: l) :
    core.slice.iter.IteratorSliceIter.next it = ok (some b,{ it with i := it.i + 1 }) ∧
      it.slice.val.drop (it.i + 1) = l := by
  have lt : it.i < it.slice.val.length := by
    by_contra no
    rw [List.drop_eq_nil_of_le (by omega)] at h
    cases h
  rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at h
  refine ⟨?_,h.2⟩
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (by simpa using lt)]
  rw [← h.1]
  rfl

/-- One turn of the outer loop sends one byte. -/
private theorem turn (it : core.slice.iter.Iter Std.U8) (b : Std.U8) (l : List Std.U8) (w : W) (t : T)
    (h : it.slice.val.drop it.i = b :: l) :
    send_tokens_loop0 write wait it w t = (do
      let (w,t) ← send_tokens_loop0_loop0 write wait b w t
      send_tokens_loop0 write wait { it with i := it.i + 1 } w t) := by
  conv_lhs => rw [send_tokens_loop0,loop.eq_1]
  simp only [send_tokens_loop0.body,(next_byte it b l h).1,bind_ok,bind_tc_ok,uncurry]
  erw [Aeneas.Std.bind_assoc]
  congr 1
  funext x
  obtain ⟨w,t⟩ := x
  simp only [bind_ok,bind_tc_ok,uncurry]
  rfl

private theorem course {l : List Std.U8} {s e : W × T} (h : Sends write wait l s e) (it : core.slice.iter.Iter Std.U8)
    (left : it.slice.val.drop it.i = l) : send_tokens_loop0 write wait it s.1 s.2 = ok e := by
  induction h generalizing it with
  | done s =>
    have ge : ¬ it.i < it.slice.len := by
      have := List.drop_eq_nil_iff.mp left
      simpa using this
    rw [send_tokens_loop0,loop.eq_1]
    simp only [send_tokens_loop0.body,core.slice.iter.IteratorSliceIter.next,dite_eq_right ge,bind_ok,bind_tc_ok,uncurry]
  | @sent b l w t w' e r _ ih =>
    rw [turn write wait it b l w t left]
    have inner : send_tokens_loop0_loop0 write wait b w t = ok (w',t) := by
      rw [send_tokens_loop0_loop0,loop.eq_1]
      simp only [send_tokens_loop0_loop0.body,r,bind_ok,bind_tc_ok,uncurry]
    simp only [inner,bind_ok,bind_tc_ok,uncurry]
    exact ih _ (next_byte it b l left).2
  | @lost b l w t w' e k r kind _ ih =>
    rw [turn write wait it b l w t left]
    have inner : send_tokens_loop0_loop0 write wait b w t = ok (w',t) := by
      rw [send_tokens_loop0_loop0,loop.eq_1]
      simp only [send_tokens_loop0_loop0.body,r,bind_ok,bind_tc_ok,uncurry]
      cases k <;> simp_all [Retryable]
    simp only [inner,bind_ok,bind_tc_ok,uncurry]
    exact ih _ (next_byte it b l left).2
  | @again b l w t w' t' e k r kind waited _ ih =>
    have inner : send_tokens_loop0_loop0 write wait b w t = send_tokens_loop0_loop0 write wait b w' t' := by
      conv_lhs => rw [send_tokens_loop0_loop0,loop.eq_1]
      rcases kind with rfl | rfl <;>
        simp only [send_tokens_loop0_loop0.body,r,waited,bind_ok,bind_tc_ok,uncurry,ite_true] <;> rfl
    have after := ih it left
    rw [turn write wait it b l w' t' left] at after
    rw [turn write wait it b l w t left,inner]
    exact after

/-- The sender follows exactly that course. -/
theorem send_exact (tokens : Slice Std.U8) {w : W} {t : T} {e : W × T} (h : Sends write wait tokens.val (w,t) e) :
    send_tokens write wait tokens w t = ok e := by
  unfold send_tokens
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok]
  exact course write wait h ⟨tokens,0⟩ rfl
end Sending

/-- A pipe that fails for a passing reason as often as `failures` says and then accepts every byte. -/
structure Pipe where
  failures : List core.io.error.ErrorKind
  sent : List Std.U8
  calls : Nat

def Pipe.write : core.ops.function.FnMut Pipe Std.U8 (core.result.Result Unit core.io.error.ErrorKind) where
  FnOnceInst := ⟨fun p _ => match p.failures with
    | [] => ok (.Ok ())
    | k :: _ => ok (.Err k)⟩
  call_mut p b := match p.failures with
    | [] => ok (.Ok (),{ p with sent := p.sent ++ [b], calls := p.calls + 1 })
    | k :: l => ok (.Err k,{ p with failures := l, calls := p.calls + 1 })

def Pipe.wait : core.ops.function.FnMut Nat Unit Unit where
  FnOnceInst := ⟨fun _ _ => ok ()⟩
  call_mut n _ := ok ((),n + 1)

/-- Every byte goes out once and in order, and the sender waits once for each failure. -/
theorem send_retries (tokens : Slice Std.U8) (failures : List core.io.error.ErrorKind)
    (passing : ∀ k ∈ failures, Retryable k) (some_ : tokens.val ≠ []) :
    send_tokens Pipe.write Pipe.wait tokens ⟨failures,[],0⟩ 0 =
      ok (⟨[],tokens.val,tokens.val.length + failures.length⟩,failures.length) := by
  have clear : ∀ (l sent : List Std.U8) (c n : Nat), Sends Pipe.write Pipe.wait l (⟨[],sent,c⟩,n)
      (⟨[],sent ++ l,c + l.length⟩,n) := by
    intro l
    induction l with
    | nil => intro sent c n; rw [List.append_nil]; exact .done _
    | cons b l ih =>
      intro sent c n
      refine .sent rfl ?_
      have := ih (sent ++ [b]) (c+1) n
      rw [List.append_assoc,List.singleton_append,show c + 1 + l.length = c + (l.length + 1) by omega] at this
      exact this
  apply send_exact
  obtain ⟨b,l,eq⟩ := List.exists_cons_of_ne_nil some_
  rw [eq]
  have : ∀ (fs : List core.io.error.ErrorKind), (∀ k ∈ fs, Retryable k) → ∀ c n,
      Sends Pipe.write Pipe.wait (b :: l) (⟨fs,[],c⟩,n) (⟨[],b :: l,c + (b :: l).length + fs.length⟩,n + fs.length) := by
    intro fs
    induction fs with
    | nil => intro _ c n; exact clear (b :: l) [] c n
    | cons k fs ih =>
      intro all c n
      refine .again rfl (all k List.mem_cons_self) rfl ?_
      have := ih (fun k m => all k (List.mem_cons_of_mem _ m)) (c+1) (n+1)
      rw [show c + 1 + (b :: l).length + fs.length = c + (b :: l).length + (fs.length + 1) by omega,
        show n + 1 + fs.length = n + (fs.length + 1) by omega] at this
      exact this
  simpa using this failures passing 0 0

#print axioms record_exact
#print axioms detach_exact
#print axioms drain_exact
#print axioms cancellation_exact
#print axioms send_exact
#print axioms send_retries
end bald_jobserver_tokens
