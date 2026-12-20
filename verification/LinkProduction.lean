import LinkInputs
import LinkDiscovery
import LinkClosure
import LinkComdat
import LinkDriver
import LinkDependencies
import LinkPlacement

/-! Join the Rust input report and cache bytes to the *same* invocation
and file approved for publication. The report and metadata are untrusted.
Their provenance, the service calls and the rename remain external. -/
namespace LinkObjects.Production
open LinkPlan

structure Evidence where
  report : LinkInputs.Report
  notes : List String
  cache : ByteArray
  side : ByteArray

structure Checked {v : Invocation} (a : Driver.Approval v) (e : Evidence) where
  job : Job
  proposal : Layout
  inputs : LinkInputs.check v e.report = .ok ()
  deps : dependencies v e.notes = .ok ()
  read : e.report.source.read = .ok job
  placed : placements job a.file = .ok proposal
  metadata : Placement.Certified v job proposal a.file e.cache e.side

def check {v : Invocation} (a : Driver.Approval v) (e : Evidence) :
    ResultOf (Checked a e) := do
  match inputs : LinkInputs.check v e.report with
  | .error err => throw err
  | .ok () =>
    match deps : dependencies v e.notes with
    | .error err => throw err
    | .ok () =>
      match read : e.report.source.read with
      | .error err => throw err
      | .ok job =>
        match placed : placements job a.file with
        | .error err => throw err
        | .ok l =>
          match audited : Placement.audit v job l a.file e.cache e.side with
          | .error err => throw err
          | .ok p =>
            let ok := Placement.audit_sound audited
            return ⟨job,p,inputs,deps,read,by rw [ok.1,placed],ok.2⟩

/-- With the actual layout available, reuse succeeds even for arbitrary
old bytes and cache rows. No fallback placement is needed on that branch. -/
private theorem route {s : Source} {l : Layout} {n : Nat} {o : Output}
    (good : LinkResolve.Sound s.input) (full : rebuild s l n = some o)
    (old : State) (extra : Cache) (reuse : Bool) :
    let rev : Revision := ⟨s,l,n,l,n,reuse,extra⟩
    (step old rev).1 = if reuse then .patch else .full := by
  intro rev
  have valid := (LinkResolve.valid_exact _).mpr good
  have patchable := patch_exact old rev
  change (patch old rev).isSome = (rebuild s l n).isSome at patchable
  rw [full] at patchable
  unfold step
  change LinkResolve.valid rev.source.input = true at valid
  rw [ite_eq_left valid]
  cases reuse
  · simp [rev,full]
  · cases h : patch old rev with
    | none => rw [h] at patchable; contradiction
    | some x => simp [rev] at h ⊢

variable {v : Invocation} {a : Driver.Approval v} {e : Evidence}

theorem Checked.file (c : Checked a e) :
    (Certified ⟨e.report.source,.published a.file,[]⟩ ∨
      Certified ⟨e.report.source,.forwarded a.file,[]⟩) ∧
    Unwind.Certified (e.report.source.regular ++ e.report.source.archive) c.job c.proposal a.file := by
  obtain ⟨cmd,parsed,_,_,_,_,inputs⟩ := LinkInputs.exact_source c.inputs
  obtain ⟨cmd',i,j,l,h,_,src,read,pl,unwind,cert⟩ := a.valid
  rw [parsed] at h
  cases h
  rw [inputs] at src
  cases src
  rw [c.read] at read
  cases read
  rw [c.placed] at pl
  cases pl
  exact ⟨cert,unwind⟩

/-- Resolution, revision, cache updates and the physical file all use the
source actually reported by the input probe. The route refers to the
reconstruction policy, independently of Rust's choice of producer. -/
theorem Checked.revision (c : Checked a e) (old : State) (extra : Cache) (reuse : Bool) :
    let s := c.job.source
    let rev : Revision := ⟨s,c.proposal,a.file.size,c.proposal,a.file.size,reuse,extra⟩
    let result := LinkComdat.stepMir old rev
    (Certified ⟨e.report.source,.published a.file,[]⟩ ∨
      Certified ⟨e.report.source,.forwarded a.file,[]⟩) ∧
    Unwind.Certified (e.report.source.regular ++ e.report.source.archive) c.job c.proposal a.file ∧
    result.1 = (if reuse then .patch else .full) ∧ Correct s result.2.out ∧
    (∀ row ∈ result.2.cache, usable s.input row.key row) ∧
    ∀ l n o, rebuild s l n = some o → observations result.2.out = observations o := by
  intro s rev result
  obtain ⟨cert,unwind⟩ := c.file
  refine ⟨cert,unwind,?_⟩
  have feasible : LinkResolve.Sound s.input ∧ ∃ o, rebuild s c.proposal a.file.size = some o := by
    rcases cert with direct | forwarded
    · obtain ⟨j,o,ref,r,p,_,_,correct,full,_⟩ := direct
      change e.report.source.read = .ok j at r
      rw [c.read] at r
      cases r
      rw [c.placed] at p
      exact ⟨correct.resolved,ref,by rw [Except.ok.inj p]; exact full⟩
    · obtain ⟨j,o,_,r,p,full,correct,_⟩ := forwarded
      change e.report.source.read = .ok j at r
      rw [c.read] at r
      cases r
      rw [c.placed] at p
      exact ⟨correct.resolved,o,by rw [Except.ok.inj p]; exact full⟩
  obtain ⟨good,o,full⟩ := feasible
  dsimp only [result]
  rw [LinkComdat.step_eq]
  have r : (step old rev).1 = (if reuse then .patch else .full) := route good full old extra reuse
  have d := step_exact old rev
  rw [r] at d
  refine ⟨r,?_⟩
  cases reuse <;> exact d

/-- For either producer, the published bytes and the checked metadata
identify one layout. Failed publication is covered by Driver.publish_or_preserve. -/
theorem publication {r : Driver.Request} {mode} {approved : Driver.Approval r.invocation}
    (run : Driver.run r = .ok (mode,approved)) (c : Checked approved e)
    (prior : Option ByteArray) (old : State) (extra : Cache) (reuse : Bool) :
    Driver.commit prior r = some approved.file ∧
    Placement.Certified r.invocation c.job c.proposal approved.file e.cache e.side ∧
    (let rev : Revision := ⟨c.job.source,c.proposal,approved.file.size,c.proposal,
      approved.file.size,reuse,extra⟩
     let result := LinkComdat.stepMir old rev
     result.1 = (if reuse then .patch else .full) ∧
     observations result.2.out = expected c.job.source) := by
  obtain ⟨_,_,which,correct,_⟩ := c.revision old extra reuse
  exact ⟨by simp [Driver.commit,run],c.metadata,which,correct.observations_eq⟩

theorem Checked.discovery (c : Checked a e) {r j} (h : LinkDiscovery.Verified v r j) :
    j = c.job ∧ LinkDiscovery.Verified v r c.job := by
  have same : j = c.job := by
    obtain ⟨cmd,parsed,_,_,_,_,inputs⟩ := LinkInputs.exact_source c.inputs
    obtain ⟨cmd',i,_,p,src,read,_⟩ := h
    rw [parsed] at p
    cases p
    rw [inputs] at src
    cases src
    rw [c.read] at read
    exact (Except.ok.inj read).symm
  exact ⟨same,same ▸ h⟩

open LinkLayout Relr.Elf Relr.Store

/-- Keep the old physical bytes, even for a retained forwarding entry.
The logical reconstruction does not contain the forwarding jump. -/
structure Physical (c : Checked a e) where
  image : Image
  forwarded : Bool
  size : image.size = a.file.size
  data : image.bytes = bytes a.file
  fields : if forwarded then ∃ w, Forward.Checked c.job c.proposal a.file w ∧
      image = Forward.physical c.job c.proposal a.file w
    else image.fields = plan c.job.source c.proposal (oracle c.job.source.input)
  valid : Valid image
  prior : ∀ next after force, (forwarded → Forward.name ∈ force) →
    LinkClosure.Prior ⟨c.job.source,c.proposal,next,after,force⟩ image

theorem Checked.physical (c : Checked a e) : Nonempty (Physical c) := by
  have cert := c.file.1
  rcases cert with direct | forwarded
  · obtain ⟨job,o,_,r,p,b,n,ok,_⟩ := direct
    change e.report.source.read = .ok job at r
    rw [c.read] at r
    cases r
    rw [c.placed] at p
    exact ⟨o.image,false,n,b,by rw [Except.ok.inj p]; exact ok.fields,ok.valid,fun _ _ _ _ =>
      LinkClosure.direct_prior ok (Except.ok.inj p).symm⟩
  · obtain ⟨job,o,w,r,p,_,_,ok,_⟩ := forwarded
    change e.report.source.read = .ok job at r
    rw [c.read] at r
    cases r
    rw [c.placed] at p
    rw [← Except.ok.inj p] at ok
    exact ⟨Forward.physical _ _ _ w,true,rfl,rfl,⟨w,ok,rfl⟩,ok.1,fun _ _ _ ask =>
      LinkClosure.thunk_prior ok rfl (ask rfl)⟩

variable {v' : Invocation} {a' : Driver.Approval v'} {e' : Evidence}
    {c : Checked a e} {d : Checked a' e'}

def movement (old : Physical c) (now : Physical d) : LinkClosure.Edit :=
  ⟨c.job.source,c.proposal,d.job.source,d.proposal,
    if old.forwarded || now.forwarded then [Forward.name] else []⟩

/-- Cross the boundary between two accepted invocations using their
cache placements and the checked reverse-index answer. No logical copy
of the old file and no premise about untouched padding is needed. -/
theorem transition (old : Physical c) (now : Physical d) (users changed : List Nat)
    (ok : LinkClosure.check (movement old now)
      (d.job.source.input.regular.drop (d.job.options.extra .certificate).length ++ d.job.source.input.archive)
      users) :
    let selected := writes (LinkClosure.keep (movement old now) changed users) now.image.fields
    ∀ f ∈ now.image.fields, read (queue (bytes a.file) selected) f.file f.width =
      read (bytes a'.file) f.file f.width := by
  have prior : LinkClosure.Prior (movement old now) old.image :=
    old.prior _ _ _ (by intro fw; simp [fw])
  rw [← old.data,← now.data]
  exact (LinkClosure.physical_eq prior now.valid ok changed).2

end LinkObjects.Production
