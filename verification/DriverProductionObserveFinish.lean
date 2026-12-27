import DriverProductionObserveCalls
import DriverProductionObservePaths

/-! Build the table run from returned values. Failure at either gate
needs no layout or writer evidence. The trace is an output of the
proof and does not determine the value of the driver's run. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open LinkRoutes LinkSchedule

variable {T : Types} {ε G P R D L : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {fs : T.Files} {args : T.Args}
  {r : Sites T ε G P R D L} {pop : P} {p : Prepared c x us}

/-- Retain the error itself, including which operation returned it.
On success the bytes are those left by the checked writer. -/
def Outcome (r : Sites T ε G P R D L) (pop : P) (result : Except ε ByteArray)
    (ok : Bool) (events : List (Atom Call)) : Prop :=
  match r.bind pop with
  | .error e => ok = false ∧ events = bindFailure ∧ result = .error e
  | .ok a =>
    match r.diagnose pop a with
    | .error e => ok = false ∧ events = undefinedFailure ∧ result = .error e
    | .ok d => ok = true ∧ events = success ∧ result = r.checked d

def Observed (c : Calls T) (fs : T.Files) (args : T.Args)
    (r : Sites T ε G P R D L) (pop : P) : Prop :=
  ∃ ok events t, Returns table .link ok events ∧
    Does c serial fs args (start c) events t ∧ Atom.foreign ∉ events ∧
    (r.run fs args).toOption = (if ok then t.out else none) ∧
    (ok = true → t.out.isSome) ∧ Outcome r pop (r.run fs args) ok events

/-- At a failed gate the continuation quantifies over an empty set.
In particular no permissions are needed on a hypothetical file after
a failed undefined check. -/
def ReachedOutput (r : Sites T ε G P R D L) (pop : P) (p : Prepared c x us) : Prop :=
  ∀ a, r.bind pop = .ok a → ∀ d, r.diagnose pop a = .ok d → Nonempty (Output r p a d)

/-- Stop at the first failure or expose the exact native continuation
and state handed to layout. No assumption about any later call. -/
theorem reach {s : State T} {xs : T.Inputs} {g : G}
    (entry : Entry r fs args g pop) (gates : Gates r pop p)
    (opened : Does c serial fs args (start c)
      [.call .openInputs true,.call .select true,.call .parse true] s)
    (cmd : s.command = some (x,xs)) (objs : s.objects = some us) :
    Observed c fs args r pop ∨
      ∃ a d, r.bind pop = .ok a ∧ r.diagnose pop a = .ok d ∧
        r.run fs args = r.checked d ∧
        Does c serial fs args (start c) (beforeUndefined ++ [.call .undefined true])
          {p.kept s (r.binding a) with checked := some ()} := by
  have ready : Does c serial fs args (start c) beforeBind (p.ready s) :=
    append opened (p.prepare cmd objs)
  have returned := entry.result.trans gates.finish
  cases bind : r.bind pop with
  | error e =>
    have bad : c.bind x us p.dropped p.winners = none := by rw [gates.bind,bind]; rfl
    have failed : r.run fs args = .error e := by rw [returned,bind]; rfl
    exact .inl ⟨false,bindFailure,_,returnsBind.1,append ready (p.collision cmd objs bad),
      returnsBind.2,by rw [failed]; rfl,by simp,
      by rw [Outcome,bind]; exact ⟨rfl,rfl,failed⟩⟩
  | ok a =>
    have bound : c.bind x us p.dropped p.winners = some (r.binding a) := by
      rw [gates.bind,bind]; rfl
    have kept : Does c serial fs args (start c) beforeUndefined (p.kept s (r.binding a)) :=
      append ready (p.keep cmd objs bound)
    have next : r.run fs args = (r.diagnose pop a).bind r.checked := by
      rw [returned,bind]; exact gates.bound a bind
    cases check : r.diagnose pop a with
    | error e =>
      have bad : c.undefined x us (r.binding a) (c.kept p.dropped) = none := by
        rw [gates.diagnose a bind,check]; rfl
      have failed : r.run fs args = .error e := by rw [next,check]; rfl
      exact .inl ⟨false,undefinedFailure,_,returnsUndefined.1,append kept (p.missing cmd objs bad),
        returnsUndefined.2,by rw [failed]; rfl,by simp,
        by simp [Outcome,bind,check,failed]⟩
    | ok d =>
      have ok : c.undefined x us (r.binding a) (c.kept p.dropped) = some () := by
        rw [gates.diagnose a bind,check]; rfl
      have done : r.run fs args = r.checked d := by rw [next,check]; rfl
      exact .inr ⟨a,d,rfl,check,done,append kept (p.checked cmd objs ok)⟩

theorem finish {s : State T} {xs : T.Inputs} {g : G}
    (entry : Entry r fs args g pop) (gates : Gates r pop p)
    (output : ReachedOutput r pop p)
    (opened : Does c serial fs args (start c)
      [.call .openInputs true,.call .select true,.call .parse true] s)
    (cmd : s.command = some (x,xs)) (objs : s.objects = some us) (hint : s.hints = c.first) :
    Observed c fs args r pop := by
  rcases reach entry gates opened cmd objs with done | ⟨a,d,bind,check,done,steps⟩
  · exact done
  obtain ⟨o⟩ := output a bind d check
  let u := {p.kept s (r.binding a) with checked := some ()}
  obtain ⟨t,written,out⟩ := o.execute (s := u) (fs := fs) (args := args) cmd objs rfl rfl rfl hint
  have full := append steps written
  exact ⟨true,success,t,returnsSuccess.1,full,
    returnsSuccess.2,by rw [done,o.result,out]; rfl,by rw [out]; exact fun _ => rfl,
    by simp [Outcome,bind,check,done]⟩

#print axioms reach
#print axioms finish
end LinkReference.Equivalence.DriverProductionObserve
