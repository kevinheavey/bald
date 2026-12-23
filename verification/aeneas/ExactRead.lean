import InputCacheIo

/-! A cache file is used only if exactly the expected bytes were read. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_input_cache_io
set_option linter.unusedSimpArgs false

abbrev Bytes := List Std.U8
abbrev Append (T : Type) := core.ops.function.FnMut T (alloc.vec.Vec Std.U8)
  (core.result.Result Std.Usize rustix.backend.io.errno.Errno × alloc.vec.Vec Std.U8)

/-- What one call reads: some bytes, none at the end of the file, or an error. -/
inductive Event where
  | bytes (chunk : Bytes)
  | error (e : Std.U16)

def Event.read : Event → Bytes
  | .bytes chunk => chunk
  | .error _ => []

/-- Another call follows after some bytes or an interruption. -/
def Event.goes : Event → Prop
  | .bytes chunk => chunk ≠ []
  | .error e => e = 4#u16

/-- Calls give these events, in order. Each adds its bytes to the vector and returns their number. -/
def Gives {T : Type} (inst : Append T) : T → List Event → Prop
  | _, [] => True
  | t, e :: es => ∀ data : alloc.vec.Vec Std.U8, ∃ r t' data', inst.call_mut t data = ok ((r,data'),t') ∧
      data'.val = data.val ++ e.read ∧ Gives inst t' es ∧
      match e with
      | .bytes chunk => ∃ n, r = .Ok n ∧ n.val = chunk.length
      | .error e => r = .Err e

def total (events : List Event) : Bytes := events.flatMap Event.read

private theorem one {T : Type} (inst : Append T) (expected : Std.Usize) (t : T) (data : alloc.vec.Vec Std.U8) (e : Event)
    (es : List Event) (gives : Gives inst t (e :: es)) (more : data.val.length < expected.val) :
    ∃ t' data', data'.val = data.val ++ e.read ∧ Gives inst t' es ∧
      (e.goes → read_candidate.read_with_loop.body inst expected t data = ok (cont (t',data'))) ∧
      (¬ e.goes → read_candidate.read_with_loop.body inst expected t data = ok (done none)) := by
  obtain ⟨r,t',data',run,is,next,kind⟩ := gives data
  refine ⟨t',data',is,next,?_,?_⟩ <;> intro go <;> cases e with
  | bytes chunk =>
    obtain ⟨n,rfl,size⟩ := kind
    have : (n.val = 0) ↔ chunk = [] := by rw [size]; simp
    simp only [Event.goes] at go
    simp only [read_candidate.read_with_loop.body,run,bind_ok]
    have lt : alloc.vec.Vec.len data < expected := by change (alloc.vec.Vec.len data).val < _; simpa using more
    simp only [lt,ite_true]
    change (match n.val with | 0 => ok (done none) | _ => ok (cont (t',data'))) = _
    split <;> simp_all
  | error e =>
    subst kind
    simp only [Event.goes] at go
    have lt : alloc.vec.Vec.len data < expected := by change (alloc.vec.Vec.len data).val < _; simpa using more
    simp [read_candidate.read_with_loop.body,run,lt,go,rustix.backend.io.errno.Errno.INTR,
      rustix.backend.io.errno.Errno.Insts.CoreCmpPartialEqErrno.eq]

private theorem finish {T : Type} (inst : Append T) (expected : Std.Usize) (t : T) (data : alloc.vec.Vec Std.U8)
    (full : expected.val ≤ data.val.length) : read_candidate.read_with_loop.body inst expected t data =
      ok (done (if data.val.length = expected.val then some data else none)) := by
  have lt : ¬ alloc.vec.Vec.len data < expected := by change ¬ (alloc.vec.Vec.len data).val < _; simpa using full
  have eq : alloc.vec.Vec.len data = expected ↔ data.val.length = expected.val := by
    rw [UScalar.eq_equiv]; simp
  simp [read_candidate.read_with_loop.body,lt,eq,core.bool.Bool.then_some]

private theorem scan {T : Type} (inst : Append T) (expected : Std.Usize) (last : Option Event) (stops : ∀ e ∈ last, ¬ e.goes)
    (events : List Event) (t : T) (data : alloc.vec.Vec Std.U8) (gives : Gives inst t (events ++ last.toList))
    (goes : ∀ e ∈ events, e.goes)
    (before : ∀ a b, events = a ++ b → b ≠ [] → data.val.length + (total a).length < expected.val)
    (ends : if last.isSome then data.val.length + (total events).length < expected.val
      else expected.val ≤ data.val.length + (total events).length) :
    ∃ o, read_candidate.read_with_loop inst expected t data = ok o ∧
      o.map (·.val) = if (data.val ++ total events).length = expected.val then some (data.val ++ total events) else none := by
  induction events generalizing t data with
  | nil =>
    unfold read_candidate.read_with_loop
    rw [loop.eq_def]
    cases last with
    | none =>
      have full : expected.val ≤ data.val.length := by simpa [total] using ends
      refine ⟨_,by simp only [finish inst expected t data full,bind_ok]; rfl,?_⟩
      by_cases h : data.val.length = expected.val <;> simp [total,h]
    | some e =>
      have more : data.val.length < expected.val := by simpa [total] using ends
      obtain ⟨t',data',-,-,-,stop⟩ := one inst expected t data e [] gives more
      refine ⟨none,by simp only [stop (stops e rfl),bind_ok],?_⟩
      simp [total,Nat.ne_of_lt more]
  | cons e es ih =>
    have more : data.val.length < expected.val := by simpa [total] using before [] (e :: es) rfl (by simp)
    obtain ⟨t',data',is,next,go,-⟩ := one inst expected t data e (es ++ last.toList) gives more
    have joined (l : List Event) : data'.val ++ total l = data.val ++ total (e :: l) := by
      rw [is]; simp [total]
    have length (l : List Event) := congrArg List.length (joined l)
    simp only [List.length_append] at length
    obtain ⟨o,run,out⟩ := ih t' data' next (fun x h => goes x (List.mem_cons_of_mem _ h))
      (fun a b split ne => by rw [length]; exact before (e :: a) b (by rw [split]; rfl) ne) (by rw [length]; exact ends)
    refine ⟨o,?_,by rw [out,joined]⟩
    rw [← run]
    unfold read_candidate.read_with_loop
    rw [loop.eq_def]
    simp only [go (goes e List.mem_cons_self),bind_ok]

/-- Any number of short reads and interruptions join to the expected bytes. The end of the file or another error before
them gives nothing, and so does a file that delivers too many. `events` are the calls before the one that ends the read:
each leaves too few bytes, and `last` is an end or an error that comes too early, if there is one. -/
theorem read_exact {T : Type} (inst : Append T) (expected : Std.Usize) (t : T) (events : List Event) (last : Option Event)
    (gives : Gives inst t (events ++ last.toList)) (goes : ∀ e ∈ events, e.goes) (stops : ∀ e ∈ last, ¬ e.goes)
    (before : ∀ a b, events = a ++ b → b ≠ [] → (total a).length < expected.val)
    (ends : if last.isSome then (total events).length < expected.val else expected.val ≤ (total events).length) :
    ∃ o, read_candidate.read_with inst expected t = ok o ∧
      o.map (·.val) = if (total events).length = expected.val then some (total events) else none := by
  have empty : (alloc.vec.Vec.with_capacity Std.U8 expected).val = [] := by simp [alloc.vec.Vec.with_capacity]
  obtain ⟨o,run,is⟩ := scan inst expected last stops events t (alloc.vec.Vec.with_capacity Std.U8 expected) gives goes
    (by simpa [empty] using before) (by simpa [empty] using ends)
  exact ⟨o,run,by simpa [empty] using is⟩

#print axioms read_exact
end bald_input_cache_io
