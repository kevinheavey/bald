import LinkBindingRepair
import LinkInvocation
import LinkUnwind

/-!
A checked publication policy. The producer may fail or return arbitrary
bytes on either attempt. Only a checked value can reach the publisher.
-/
namespace LinkObjects.Driver
open LinkPlan Relr.Elf

def Allowed (v : Invocation) (file : ByteArray) : Prop :=
  ∃ cmd i j l, LinkConfig.parse v.args = .ok cmd ∧ cmd.argv = v.args ∧
    v.inputs cmd = .ok i ∧ i.read = .ok j ∧ placements j file = .ok l ∧
    Unwind.Certified (i.regular ++ i.archive) j l file ∧
    (Certified ⟨i,.published file,[]⟩ ∨ Certified ⟨i,.forwarded file,[]⟩)

structure Approval (v : Invocation) where
  file : ByteArray
  valid : Allowed v file

/-- A failed direct check may only be recovered by proving the complete
forwarding certificate. Keep both failure reasons for diagnostics. -/
private def body (i : Inputs) (j : Job) (src : i.read = .ok j) (b : ByteArray) :
    ResultOf { l : Layout // placements j b = .ok l ∧
      (Certified ⟨i,.published b,[]⟩ ∨ Certified ⟨i,.forwarded b,[]⟩) } :=
  match directOk : audit j [] b with
  | .ok o =>
    .ok ⟨o.layout,(audited directOk).1,.inl (accept_sound (c := [])
      (result := (update j.source [], some (j,o))) (by
        simp [accept,src,directOk,Bind.bind,Except.bind,pure,Except.pure]))⟩
  | .error e =>
    match via : forward j b with
    | .ok o =>
      .ok ⟨o.layout,(forward_sound via).1,.inr (accept_sound (c := [])
        (result := (update j.source [], some (j,o))) (by
          simp [accept,src,via,Bind.bind,Except.bind,pure,Except.pure]))⟩
    | .error err => .error s!"{e}, {err}"

def check (v : Invocation) (b : ByteArray) : ResultOf (Approval v) := do
  match parsed : LinkConfig.parse v.args with
  | .error e => throw e
  | .ok cmd =>
    match inputs : v.inputs cmd with
    | .error e => throw e
    | .ok i =>
      match src : i.read with
      | .error e => throw e
      | .ok j =>
        let l ← body i j src b
        match more : Unwind.audit (i.regular ++ i.archive) j l.val b with
        | .error e => throw e
        | .ok () =>
          return ⟨b,cmd,i,j,l.val,parsed,LinkConfig.parse_exact parsed,inputs,src,
            l.property.1,Unwind.audit_sound more,l.property.2⟩

inductive Route where
  | warm | fresh
  deriving Repr, DecidableEq

/-- Use the same program with an IO fallback in the executable and a
pure fallback in the proof. A warm success does not run the fresh link. -/
def choose {m : Type → Type} [Monad m] (v : Invocation)
    (warm : ResultOf ByteArray) (fresh : m (ResultOf ByteArray)) :
    m (ResultOf (Route × Approval v)) := do
  match warm.bind (check v) with
  | .ok a => return .ok (.warm,a)
  | .error e =>
    match (← fresh).bind (check v) with
    | .ok a => return .ok (.fresh,a)
    | .error err => return .error s!"warm: {e}, fresh: {err}"

structure Request where
  invocation : Invocation
  warm : ResultOf ByteArray
  fresh : ResultOf ByteArray
  renameSucceeded : Bool

def proposal (r : Request) : ResultOf (Route × Approval r.invocation) :=
  choose (m := Id) r.invocation r.warm r.fresh

/-- Refusal requires failure of both paths, including when the producer
returned success but delivered an unacceptable file. -/
theorem fallback (r : Request) :
    match proposal r with
    | .ok (.warm,a) => r.warm.bind (check r.invocation) = .ok a
    | .ok (.fresh,a) => (∃ e, r.warm.bind (check r.invocation) = .error e) ∧
        r.fresh.bind (check r.invocation) = .ok a
    | .error _ => (∃ e, r.warm.bind (check r.invocation) = .error e) ∧
        (∃ e, r.fresh.bind (check r.invocation) = .error e) := by
  unfold proposal choose
  cases hw : r.warm.bind (check r.invocation) <;>
    cases hf : r.fresh.bind (check r.invocation) <;>
    simp [hw,hf,Bind.bind,pure]

/-- The filesystem contract supplies one atomic outcome. Before that
point staging may fail without changing the public file. -/
def run (r : Request) : ResultOf (Route × Approval r.invocation) := do
  let a ← proposal r
  if r.renameSucceeded then return a
  else throw "publication failed"

def commit (old : Option ByteArray) (r : Request) : Option ByteArray :=
  match run r with
  | .ok (_,a) => some a.file
  | .error _ => old

theorem publication_exact (r : Request) (a : Route × Approval r.invocation) :
    run r = .ok a ↔ proposal r = .ok a ∧ r.renameSucceeded := by
  unfold run
  cases h : proposal r <;> cases e : r.renameSucceeded <;>
    simp [h,e,Bind.bind,Except.bind,pure,Except.pure]

theorem publish_or_preserve (old : Option ByteArray) (r : Request) :
    match run r with
    | .ok _ => ∃ b, commit old r = some b ∧ Allowed r.invocation b
    | .error _ => commit old r = old := by
  unfold commit
  cases run r with
  | error => rfl
  | ok pair => exact ⟨pair.2.file,rfl,pair.2.valid⟩

/-- A sequence of failures cannot erase a prior success or make a stale
file appear to be a publication for a later command. -/
theorem history (old : Option ByteArray) (rs : List Request) :
    let last := rs.foldl commit old
    (last = old ∧ ∀ r ∈ rs, (run r).toOption = none) ∨
      ∃ pre r post b, rs = pre ++ r :: post ∧ last = some b ∧ Allowed r.invocation b ∧
        (run r).toOption.isSome ∧ ∀ x ∈ post, (run x).toOption = none := by
  induction rs generalizing old with
  | nil => simp
  | cons r rs ih =>
    dsimp only [List.foldl]
    rcases ih (commit old r) with ⟨eq,failed⟩ | ⟨pre,x,post,b,h,rest⟩
    · rw [eq]
      cases h : run r with
      | error e => exact .inl ⟨by simp [commit,h],List.forall_mem_cons.mpr ⟨by rw [h]; rfl,failed⟩⟩
      | ok pair => exact .inr ⟨[],r,rs,pair.2.file,rfl,by simp [commit,h],pair.2.valid,
          by rw [h]; rfl,failed⟩
    · exact .inr ⟨r::pre,x,post,b,by simp [h],rest⟩


/-- One set of inputs and one placement witness both unwind lookup and
the revision run with the MIR binder and writer. The physical certificate
provides a fallback for every proposed placement and old state. -/
theorem Approval.revision {v : Invocation} (a : Approval v) :
    ∃ cmd i j l t, LinkConfig.parse v.args = .ok cmd ∧ v.inputs cmd = .ok i ∧
      i.read = .ok j ∧ placements j a.file = .ok l ∧ Unwind.output a.file = .ok t ∧
      (∀ pc s, (∃ r, Unwind.search t.index pc = some r ∧ r.span = s) ↔
        Unwind.Live (i.regular ++ i.archive) j l s ∧ Unwind.Contains s pc) ∧
      ∀ (old : State) proposed size reuse extra,
        let rev : Revision := ⟨j.source,proposed,size,l,a.file.size,reuse,extra⟩
        let result := LinkBindingRepair.stepMir old rev
        result.1 ≠ .refused ∧ Correct j.source result.2.out ∧
          observations result.2.out = expected j.source := by
  obtain ⟨cmd,i,j,l,parsed,_,inputs,src,placed,unwind,cert⟩ := a.valid
  obtain ⟨t,p,lookup⟩ := unwind.lookup
  refine ⟨cmd,i,j,l,t,parsed,inputs,src,placed,p,lookup,?_⟩
  intro old proposed size reuse extra rev result
  dsimp only [result, rev]
  rw [LinkBindingRepair.step_eq]
  rcases cert with direct | forwarded
  · obtain ⟨job,o,read,pl,_,_,run⟩ := replayable direct rfl
    change i.read = .ok job at read
    rw [src] at read
    cases read
    rw [placed] at pl
    have layout := (Except.ok.inj pl).symm
    rw [layout] at run
    obtain ⟨ok,correct,_⟩ := run old proposed size reuse extra
    exact ⟨ok,correct,correct.observations_eq⟩
  · obtain ⟨job,layout,w,read,pl,_,run⟩ := forwarded_replayable forwarded rfl
    change i.read = .ok job at read
    rw [src] at read
    cases read
    rw [placed] at pl
    cases pl
    obtain ⟨ok,correct,_⟩ := run old proposed size reuse extra
    exact ⟨ok,correct,correct.observations_eq⟩

end LinkObjects.Driver
