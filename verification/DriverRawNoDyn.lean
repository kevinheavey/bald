import DriverDirectInputs

/-! Raw GNU arguments and the reference library boundary. A failed object edit
does not invalidate the exclusion of shared inputs. A production parser can
still return arbitrary data outside the premises of LibraryClaim. -/
namespace LinkReference.Equivalence.DriverRawNoDyn
open CoreLink (Files Snapshot bind_ok)
open DriverGnuDomain DriverStripParity DriverDomainOpen DriverDirectLibPair DriverDirectInputs
open DriverNoLibraries DriverNoLibChoice
open SystemLink (Input SharedFile Resolved Options)
open SystemLink.Stages SystemLink.Meaning
open LinkReference.System (snap_ok)

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

variable {disk : Files} {strip : Bool} {paths : List String}
  {src : ScriptSource.State} {o : Options} {xs : List Input}

/-- The two fields of the global claim are insensitive to *any* change
on the supplied path/byte pairs. No ObjectFile.read success is required. -/
theorem claim (domain : Domain disk (argv strip paths))
    (read other : String → String → ByteArray → Option Library) (tables : ByteArray → Prop)
    (same : ∀ p n b, ¬ Supplied disk (arguments (entries paths)) p b → other p n b = read p n b) :
    LibraryClaim other tables ↔ LibraryClaim read tables := by
  obtain ⟨s,_,files,_,exclude⟩ := probes domain
  rw [files] at exclude
  have agree (p n b f) (ok : SharedFile.read p n b = .ok f) : other p n b = read p n b :=
    same p n b fun supplied => exclude p b supplied n f ok
  constructor <;> intro h <;> constructor
  · intro p n b f l ok
    rw [← agree p n b f ok]
    exact h.sound p n b f l ok
  · intro p n b f sp sn ok
    rw [← agree p n b f ok]
    exact h.complete p n b f sp sn ok
  · intro p n b f l ok
    rw [agree p n b f ok]
    exact h.sound p n b f l ok
  · intro p n b f sp sn ok
    rw [agree p n b f ok]
    exact h.complete p n b f sp sn ok

/-- The actual retained command has no library requests or search additions.
The source read succeeds independently of the later object reader. -/
theorem command (domain : Domain disk (argv strip paths)) :
    ∃ j : Command.Job, job strip paths = pure j ∧ j.kind = .executable ∧ j.fixed = true ∧
      j.inputs = paths.map item ∧ j.dirs = [] ∧ j.loading = Command.defaults.job.loading ∧
      j.loading.interpreter = none ∧ j.loading.soname = none ∧ j.loading.tags = [] ∧
      j.loading.rpaths = [] ∧ j.loading.nearby = [] ∧ j.loading.asks = [] ∧
      j.loading.lists = [] ∧ j.loading.versionScript = none ∧ j.dependencies = none ∧
      ∃ s, (j.read : Snapshot _).run disk = .ok (s,none) ∧
        s.files = arguments (entries paths) ∧ System.copying j s = [] ∧
        s.files.filterMap (probe disk) = [] ∧
        ∀ p b, Supplied disk s.files p b → ∀ n f, SharedFile.read p n b ≠ .ok f := by
  obtain ⟨s,ok,files,empty,exclude⟩ := probes domain
  rw [exactJob domain] at ok
  exact ⟨_,exactJob domain strip,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    s,ok,files,by cases strip <;> rfl,empty,exclude⟩

/-- Recover the stronger object parser contract only at a successful opening.
Neither program selection nor resolution of any symbol is required. -/
theorem opened (domain : Domain disk (argv strip paths))
    (ok : (job strip paths >>= System.opened).run disk = .ok (src,o,xs)) :
    let j := (state strip paths).job
    Regular disk src.files ∧ Resolved.shareds xs = [] ∧
      (System.behind j src o xs : Snapshot _).run disk = .ok [] ∧
      System.copied (System.copying j src) o xs [] = .ok [] := by
  obtain ⟨files,batch,_,empty,behind,copy⟩ := opening domain ok
  refine ⟨?_,empty,behind,copy⟩
  rw [files] at batch ⊢
  have direct : ∀ p ∈ (entries paths).map Prod.fst, Direct disk p := by
    simpa [entries,Function.comp_def] using directOfDomain domain
  exact recover direct (r := ⟨(state strip paths).job.finish,o⟩) rfl rfl batch

/-- Fields used by the dynamic directory condition. -/
def Static (o : Options) : Prop :=
  o.kind = .exec ∧ o.interp = none ∧ o.soname = none ∧ o.runpaths = [] ∧ o.tags = []

private theorem settings (domain : Domain disk (argv strip paths))
    (ok : (System.opened (state strip paths).job : Snapshot _).run disk = .ok (src,o,xs)) :
    Static o := by
  obtain ⟨s,read,_⟩ := sources domain
  rw [exactJob domain] at read
  change ((state strip paths).job.read : Snapshot _).run disk = _ at read
  unfold System.opened at ok
  obtain ⟨⟨_,_⟩,first,ok⟩ := snap_ok.mp ok
  rw [read] at first
  cases first
  obtain ⟨m,_,ok⟩ := snap_ok.mp ok
  obtain ⟨opts,set,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  split at ok
  · obtain ⟨_,failed,_⟩ := snap_ok.mp ok
    cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,adjust,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  obtain ⟨_,pull,exported⟩ := bind_ok.mp (System.lift_ok.mp adjust)
  unfold System.pulling at pull
  rw [show (state strip paths).job.loading.globs = [] from rfl] at pull
  cases pull
  unfold System.exporting at exported
  obtain ⟨_,_,exported⟩ := bind_ok.mp exported
  rw [show (state strip paths).job.finish.exports = none from rfl] at exported
  cases exported
  have projected : ((System.settings (System.yielding (state strip paths).job) m none :
      Snapshot _).run disk).toOption.map (fun v => (v.kind,v.interp,v.soname,v.runpaths,v.tags)) =
      some (.exec,none,none,[],[]) := by cases strip <;> rfl
  rw [set] at projected
  simp only [Except.toOption,Option.map_some,Option.some.injEq,Prod.mk.injEq] at projected
  exact projected

private theorem settled {fate index} (h : Static o)
    (ok : SystemLink.settleNames o xs = .ok (fate,index)) : Static fate.options := by
  unfold SystemLink.settleNames at ok
  obtain ⟨⟨r,_⟩,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  have loader : o.loader r = o.interp := by simp [SystemLink.Options.loader,h.2.1]
  rw [loader]
  unfold SystemLink.Fate.make
  split
  · simp only [Id.run_bind]
    split <;> exact h
  · exact h

variable {p : Selection}

private theorem program (domain : Domain disk (argv strip paths))
    (run : (System.program (state strip paths).job : Snapshot _).run disk = .ok p) :
    Static p.options := by
  unfold System.program at run
  obtain ⟨⟨_,_,_⟩,first,run⟩ := snap_ok.mp run
  obtain ⟨_,info,run⟩ := bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨_,_⟩,names,run⟩ := bind_ok.mp run
  obtain ⟨⟨last,_⟩,trimmed,run⟩ := bind_ok.mp run
  cases run
  obtain ⟨_,kept⟩ := (SystemLink.trim_exact trimmed).2
  change Static last.options
  rw [kept.options]
  refine settled ?_ names
  have h := settings domain first
  unfold System.informed at info
  dsimp only at info
  split at info <;> obtain ⟨_,_,info⟩ := bind_ok.mp info <;> cases info <;> exact h

/-- Arbitrary loader observations, including a missing string at a
DT_NEEDED offset. Even a single invalid name is too many. -/
theorem loads {r : Resolved} (empty : r.libraries = #[]) (ns : List (Option (List Nat))) :
    r.loads ns = true ↔ ns = [] := by
  unfold Resolved.loads
  rw [empty]
  cases ns <;> simp

structure Selected (p : Selection) : Prop where
  options : Static p.options
  libraries : p.link.source.libraries = #[]
  outside : p.link.source.outside = []

theorem selected (domain : Domain disk (argv strip paths))
    (run : (job strip paths >>= System.program).run disk = .ok p) : Selected p := by
  obtain ⟨libs,outside,_⟩ := selectionRows domain run {} []
  rw [exactJob domain] at run
  exact ⟨program domain run,libs,outside⟩

theorem runOfAsk (d : Domain disk (argv strip paths))
    (ask : AsksSystemFor inv disk (argv strip paths) p) :
    (job strip paths >>= System.program).run disk = .ok p := by
  obtain ⟨hands,_,run,_⟩ := ask
  cases hands with
  | intro _ _ interpreted _ _ _ _ =>
    rw [parsed d] at interpreted
    cases Except.ok.inj interpreted
    rw [exactJob d]
    exact run

/-- At the claim boundary the successful reference program is already
part of Asks. No output, producer report or object reads are assumed. -/
theorem asked {args : List String} (domain : Domain disk args)
    (ask : AsksSystemFor inv disk args p) : Selected p := by
  obtain ⟨b,ps,rfl,rest⟩ := domain
  have d : Domain disk (argv b ps) := ⟨b,ps,rfl,rest⟩
  exact selected d (runOfAsk d ask)

/-- A model load observation and a reported list are compared separately.
Nothing here certifies the provenance of the implementation's list. -/
theorem Selected.observations (h : Selected p) (c : Chosen) (extra : List Section)
    (ns : List (Option (List Nat))) :
    ((p.grown extra).link.source.loads ns = true ↔ ns = []) ∧
    (LibraryRow c (p.grown extra) ↔ c.libraries = []) :=
  ⟨loads h.libraries ns,(row_iff _ _).trans (exactLoads (p := p.grown extra) h.libraries c)⟩

#print axioms selected
#print axioms asked
#print axioms Selected.observations
#print axioms claim
#print axioms command
#print axioms opened
end LinkReference.Equivalence.DriverRawNoDyn
