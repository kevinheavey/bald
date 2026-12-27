import DriverClashNativeBranch
import DriverDriveRefusalScope

/-! Static GNU, WithoutGc, eh_frame_hdr off. Install the observed normal
calls only. The outer driver supplies expansion, loading and the prepared
join. No successful resolution, diagnosis or image is assumed. -/
namespace LinkReference.Equivalence.DriverClashNative
open DriverProductionObserve DriverProductionRoot DriverClashJoin DriverGnuDomain
open LinkRoutes (Types Calls)
open bald_resolve_shard_state.bald_args_diagnostics (ResolveError)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L ρ σ τ : Type}
  [bald_resolve_shard_state.Foreign ρ] [bald_resolve_walk.Foreign σ]
  [reporter_walk.Foreign τ] [reporter_walk.Calls τ]
  (b : Bindings (between T) ρ) (extra : Pushes (between T))
  (render : List ResolveError → Bool → String) (resolution : String → ε)
  (r : Native T ε G P R D L) (g : G) (pop : P)

/-- Continue with the old success-side calls only if the strict check
passes. The two question marks are related to these binds by agrees. -/
def binder : Except ε R :=
  (r.comdat pop).bind fun d =>
    report render resolution (fun _ => r.bind pop)
      (finish b extra (r.settings g) (r.objects pop) d (r.winners pop))

def native : Native T ε G P R D L :=
  { r with
    bind := binder b extra render resolution r g
    finish := fun z => (binder b extra render resolution r g z).bind (r.bound z) }

variable (front : Front T) (tail : Calls T)
  (p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop))

def table : Calls T := {tail with bind := (reached b extra).calls.bind}

def prepared : DriverProductionObserve.Prepared (calls front (table b extra tail)) (r.settings g) (r.objects pop) :=
  ⟨p.shards,p.dropped,p.classes,p.globals,p.comdat,p.classify,p.off,p.ordinary⟩

/-- Earlier leaves are compared on the actual prepared arguments.
Their success follows from the successful fork projections. -/
structure Forks : Prop where
  globals : (r.globals pop).toOption = tail.globals (r.settings g) (r.objects pop)
  comdat : (r.comdat pop).toOption = tail.comdat (r.settings g) (r.objects pop)
  classify : (r.classify pop).toOption = tail.classify (r.settings g) (r.objects pop) p.dropped
  winners : r.winners pop = p.winners

private theorem success {X : Type} {v : Except ε X} {a} (h : v.toOption = some a) :
    v = .ok a := by
  cases v with
  | error => cases h
  | ok => exact congrArg Except.ok (Option.some.inj h)

variable (site : Site σ τ (b.collected p.winners))

theorem gates (fork : Forks r g pop front tail p)
    (delivery : Delivery b site (r.settings g) (r.objects pop) p.dropped) :
    let n := native b extra render resolution r g
    Gates n pop (prepared b extra r g pop front tail p) ∧
      ∃ sent, Sent b extra site (r.settings g) (r.objects pop) p.dropped sent ∧
        n.bind pop = .error (resolution (render sent false)) := by
  obtain ⟨sent,trace,noBind⟩ := payload b extra site delivery
  have drop := success (fork.comdat.trans p.comdat)
  let n := native b extra render resolution r g
  have err : n.bind pop = .error (resolution (render sent false)) := by
    change binder b extra render resolution r g pop = _
    rw [binder,drop,fork.winners]
    simp only [Except.bind,trace.1,report]
  refine ⟨⟨success (fork.globals.trans p.globals),drop,fork.winners,
    success (fork.classify.trans p.classify),?_,rfl,?_,?_,?_⟩,sent,trace,err⟩
  · intro a ok
    rw [err] at ok
    contradiction
  · rw [err]
    exact noBind
  · intro a ok
    rw [err] at ok
    contradiction
  · intro a ok
    rw [err] at ok
    contradiction

/-- Both local premises of DriverRefusalDisk.clash on one prepared
winner. The disk and entry obligations stay entirely with that caller.
The native failure fixes the existential error returned by that lemma. -/
theorem premises (fork : Forks r g pop front tail p)
    (delivery : Delivery b site (r.settings g) (r.objects pop) p.dropped) :
    let n := native b extra render resolution r g
    let q := prepared b extra r g pop front tail p
    Gates n pop q ∧
    (table b extra tail).bind (n.settings g) (n.objects pop) q.dropped q.winners = none ∧
    ∃ sent, Sent b extra site (r.settings g) (r.objects pop) p.dropped sent ∧
      let e := resolution (render sent false)
      n.bind pop = .error e ∧ n.finish pop = .error e ∧
      finishPath ∧ bindPath ∧ runPath ∧
      ∀ body, through (report render resolution (fun _ => r.bind pop)
        (finish b extra (r.settings g) (r.objects pop) p.dropped p.winners))
        body (r.bound pop) = .ok (.Err e) := by
  obtain ⟨gs,sent,trace,failed⟩ := gates b extra render resolution r g pop front tail p site fork delivery
  refine ⟨gs,?_,sent,trace,failed,?_,finishChecked,bindChecked,runChecked,?_⟩
  · exact gs.bind.trans (by rw [failed]; rfl)
  · rw [gs.finish,failed]
    rfl
  · intro body
    exact (residual render resolution (fun _ => r.bind pop) body (r.bound pop) trace.1).2.2.2

/-- The original fixed-snapshot interface also preserves this exact
payload, even when the displayed message resembles a script error. -/
theorem refusal (aux : DriverDriveSites.Aux ε G) (resolve : String → String) (display : ε → String)
    (fork : Forks r g pop front tail p)
    (delivery : Delivery b site (r.settings g) (r.objects pop) p.dropped)
    (loaded : r.load g = .ok pop) :
    let n := native b extra render resolution r g
    ∃ sent, Sent b extra site (r.settings g) (r.objects pop) p.dropped sent ∧
      (DriverDriveSites.project n (DriverDriveRefusal.install aux Clash.files resolve display)
        Clash.files).expanded g = .error (resolution (render sent false)) := by
  obtain ⟨gs,sent,trace,failed⟩ := gates b extra render resolution r g pop front tail p site fork delivery
  exact ⟨sent,trace,DriverDriveRefusal.clash aux resolve display
    (native b extra render resolution r g) loaded gs _ failed⟩

#print axioms gates
#print axioms premises
#print axioms refusal
end LinkReference.Equivalence.DriverClashNative
