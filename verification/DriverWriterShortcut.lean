import DriverWriterShortcutMir
import DriverProductionObserve

/-! The write_sections part of DriverProductionObserve.Output. Only the
two synthetic labels are projected here. In particular there is no
claim that applying addends, edits, auxiliary writes or tail writes in
the enclosing write_parallel leaves the image alone. -/
namespace LinkReference.Equivalence.DriverProductionObserve.WriterShortcut
open LinkRoutes LinkSchedule DriverProductionRoot

structure Invocation (D F S Par Image E A : Type) where
  fields : Fields D F S
  serial : Bool
  calls : CallsAt Par Image E A
  par : Par

variable {D F S Par Image E A : Type} {T : Types}
  (v : Invocation D F S Par Image E A)

structure Absent (m : Fields D F S) : Prop where
  info : m.info = none
  ifunc : m.ifunc_sections = none
  interp : m.interp_phdr = none
  eh : m.eh_sec = none

def Invocation.run (z : ByteArray) := execute v.fields v.serial v.calls v.par z

def Invocation.side (z : ByteArray) := v.calls.content_side v.par (v.calls.new z)

/-- Neither a cut nor stuck execution produces a pair. The outer Option
measures coverage, distinct from each of the two Rust Results. -/
def Invocation.pair (z : ByteArray) : Option (Pair E A) := do
  let (_, .returned p) ← v.run z | none
  return p

/-- Content and addend status in the caller's question-mark order.
The post-borrow bytes here are at closure return, before apply_noting. -/
def status (p : Pair E A) : Except E ByteArray := do
  let () ← p.1.1
  let _ ← p.1.2
  return p.2

/-- Only the join blocks can dispatch dynamic or unwind. Both are cut
points. A returned direct execution contributes no stores to either
label, including on content failure. No list is inferred at a cut. -/
def Invocation.skipped (z : ByteArray) : Option Stores := do
  let (_, .returned _) ← v.run z | none
  return []

variable {v} (h : Absent v.fields) (z : ByteArray)
include h

theorem returned :
    v.run z = some (shortcut, .returned (((v.side z).1, .ok (v.calls.default18 ())),
      (v.side z).2)) :=
  write_sections _ _ _ _ _ h.info h.ifunc h.interp h.eh

theorem pair_eq :
    v.pair z = some (((v.side z).1, .ok (v.calls.default18 ())), (v.side z).2) := by
  unfold Invocation.pair
  rw [returned h]; rfl

theorem skipped_eq : v.skipped z = some [] := by
  unfold Invocation.skipped
  rw [returned h]; rfl

theorem contentOnly :
    (v.pair z).map status = some ((v.side z).1.map fun _ => (v.side z).2) := by
  rw [pair_eq h]
  cases (v.side z).1 <;> rfl

theorem refusal (e : E) (bad : (v.side z).1 = .error e) :
    (v.pair z).map status = some (.error e) ∧
    ((v.pair z).bind fun p => (status p).toOption) = none ∧ v.skipped z = some [] := by
  refine ⟨by rw [contentOnly h, bad]; rfl, ?_, skipped_eq h z⟩
  rw [pair_eq h,bad]; rfl

theorem labels :
    let b := (v.side z).1.toOption.isSome
    Returns table .sections b [.call Call.contents b,.call Call.dynamic true,.call Call.unwind true] ∧
    v.skipped z = some [] := by
  refine ⟨?_, skipped_eq h z⟩
  generalize (v.side z).1.toOption.isSome = b
  refine ⟨2, ⟨[.enter .contentSide (some b),did .dynamic,did .unwind],b⟩,
    by cases b <;> decide +kernel, rfl, ?_⟩
  refine .enter (bs := [.call Call.contents b]) (as := [.call Call.dynamic true,.call Call.unwind true])
    (by intro _ eq; exact Option.some.inj eq.symm) ?_ (.call (by intro _ eq; exact Option.some.inj eq.symm) (.call (by intro _ eq; exact Option.some.inj eq.symm) .nil))
  exact ⟨⟨[.call Call.contents (some b)],b⟩, by cases b <;> decide +kernel, rfl,
    .call (by intro _ eq; exact Option.some.inj eq.symm) .nil⟩

omit h

abbrev Locate (T : Types) (D F S Par Image E A : Type) :=
  T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses →
    Option (Invocation D F S Par Image E A × ByteArray)

/-- Install just the synthetic projections in production_observed's
tail. Fall back to the original calls outside this proof's coverage. -/
def project (tail : Calls T) (locate : Locate T D F S Par Image E A) : Calls T :=
  let skipped := fun x us b s a => (locate x us b s a).bind fun (i, bytes) => i.skipped bytes
  {tail with
    dynamic := fun x us b s a => (skipped x us b s a).or (tail.dynamic x us b s a)
    unwind := fun x us b s a => (skipped x us b s a).or (tail.unwind x us b s a)}

variable {front : Front T} {tail : Calls T} {locate : Locate T D F S Par Image E A}
  {x : T.Settings} {us : List T.Object} {b : T.Binding} {f : T.Shape} {a : T.Addresses}

include h

/-- The original tail's synthetic results can even both be none. -/
theorem projected (front : Front T)
    (atLayout : locate x us b (tail.sections f) a = some (v,z)) :
    (calls front (project tail locate)).dynamic x us b (tail.sections f) a = some [] ∧
    (calls front (project tail locate)).unwind x us b (tail.sections f) a = some [] := by
  simp [calls, project, atLayout, skipped_eq h, Option.or]

/-- Build the jobs record without needing either synthetic equation.
The other four equations remain with their respective owners. -/
def writers (front : Front T) (h : Absent v.fields)
    (atLayout : locate x us b (tail.sections f) a = some (v,z))
    {size : Nat} {one : Content} {four five : Stores}
    (extent : tail.extent x us b (tail.sections f) a = some size)
    (contents : tail.contents x us b (tail.sections f) a = some one)
    (tables : tail.tables x us b (tail.sections f) a = some four)
    (headers : tail.headers x us b (tail.sections f) a = some five) :
    Writers (calls front (project tail locate)) x us b f a :=
  ⟨size,one,[],[],four,five,extent,contents,(projected h z front atLayout).1,
    (projected h z front atLayout).2,tables,headers⟩

/-- Exactly Output.staticImage and Output.noFrames, also for an
independently assembled jobs record on the projected calls. -/
theorem emptyJobs (w : Writers (calls front (project tail locate)) x us b f a)
    (atLayout : locate x us b (tail.sections f) a = some (v,z)) :
    w.two = [] ∧ w.three = [] := by
  obtain ⟨dyn,unw⟩ := projected h z front atLayout
  exact ⟨Option.some.inj (w.dynamic.symm.trans dyn),Option.some.inj (w.unwind.symm.trans unw)⟩

variable {G P R U L : Type} (r : Native T E G P R U L) (l : L)

/-- Output.buffer at the actual closure boundary. The caller identifies
the slice on entry and supplies the continuation *after* the pair is
returned. It still owes the effect of apply_noting on default addends,
edits, auxiliary writes and the tail. In particular the continuation law
is only about a given pair and does not establish its production. -/
theorem bufferArm (resume : Pair E A → Except E ByteArray)
    (failed : ∀ e, r.fresh l = .error e → r.buffer l = .error e)
    (entered : ∀ bytes, r.fresh l = .ok bytes →
      ∀ p, v.pair bytes = some p → r.buffer l = resume p)
    (content : ∀ bytes, r.fresh l = .ok bytes →
      r.content l bytes = (v.side bytes).1.map fun _ => (v.side bytes).2)
    (after : ∀ bytes, r.fresh l = .ok bytes →
      ∀ result image, v.side bytes = (result,image) →
      resume ((result, .ok (v.calls.default18 ())), image) = (do
        let () ← result
        let t ← r.tables l image
        r.headers l t)) :
    r.buffer l = (do
      let bytes ← r.fresh l
      let i ← r.content l bytes
      let t ← r.tables l i
      r.headers l t) := by
  cases hz : r.fresh l with
  | error e => exact failed e hz
  | ok bytes =>
    rw [entered bytes hz _ (pair_eq h bytes),
      after bytes hz (v.side bytes).1 (v.side bytes).2 rfl]
    change _ = (do
      let i ← r.content l bytes
      let t ← r.tables l i
      r.headers l t)
    rw [content bytes hz]
    cases (v.side bytes).1 <;> rfl

omit h

/-- Both paths have inhabitants, including an error with a changed
slice. The marker addend detects replacing default by a zero value. -/
private def probe (one : Bool) (result : Except Nat Unit) :
    Invocation Unit Unit Unit Unit ByteArray Nat Nat :=
  ⟨⟨none,none,none,none⟩,one,⟨id,fun _ bytes => (result, bytes.push 42),fun _ => 37⟩,()⟩

example : Absent (probe false (.error 5)).fields := ⟨rfl,rfl,rfl,rfl⟩
example : (probe true (.ok ())).pair ByteArray.empty =
    some ((.ok (),.ok 37),ByteArray.empty.push 42) := rfl
example : (probe false (.error 5)).pair ByteArray.empty =
    some ((.error 5,.ok 37),ByteArray.empty.push 42) := rfl
example : ((probe false (.error 5)).pair ByteArray.empty).map status =
    some (.error 5) := rfl
example : ({probe true (.ok ()) with fields.interp_phdr := some ()}).skipped
    ByteArray.empty = none := rfl
example : ({probe false (.ok ()) with fields.eh_sec := some ()}).pair
    ByteArray.empty = none := rfl

#print axioms projected
#print axioms writers
#print axioms returned
#print axioms pair_eq
#print axioms contentOnly
#print axioms refusal
#print axioms labels
#print axioms emptyJobs
#print axioms bufferArm
end LinkReference.Equivalence.DriverProductionObserve.WriterShortcut
