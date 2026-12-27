import DriverNoDynamicInfoAuth
import DriverRawNoDyn

/-! The GNU driver projection uses the command's list *requests*, not the
cardinality of the resulting pattern set. An empty requested list and
no request are different. Option::filter cannot synthesize a request.
The implementation/reference boundary is equality of the observed flags,
input library count and machine. No choice of interpreter is needed. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open LinkReference SystemLink.Meaning DriverGnuDomain DriverStripParity
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def switches (kind : SystemLink.Output) (loading : Command.Loading)
    (supplied empty : Bool) (keep : List (String × Bool) → Bool) : String → Bool
  | "pie" => kind == .pie
  | "shared" => kind == .shared
  | "export" => loading.exportDynamic
  | "list" => ((if loading.lists.isEmpty then none else some loading.lists).filter keep).isSome
  | "given" => supplied
  | "empty" => empty
  | _ => false

def fast (e : String → Bool) (dsos : Nat) (auth got : Bool) : Option Bool := do
  let p ← observed pic e
  let l ← observed loaderTree e
  let f ← observed forceTree e
  observed bypass fun
    | "records" => auth
    | "got" => got
    | "loader" => l
    | "force" => f
    | "pic" => p
    | "empty" => dsos == 0
    | _ => false

theorem selected (e : String → Bool) (n : Nat) (auth got : Bool) :
    fast e n auth got = some (!(auth || got ||
      (e "pie" && !e "shared" && e "given" && !e "empty") ||
      (!e "lld" && e "empty" && (e "export" || e "list")) ||
      (e "pie" || e "shared")) && n == 0) := by
  unfold fast
  rw [position,(flags e).1,(flags e).2]
  exact decision _

def dynamicGuard (info : Option (Option Unit)) (iplt interp : Bool) : Option Bool := do
  let v ← info
  observed writerTree fun
    | "info" => v.isSome
    | "ifunc" => iplt
    | "interp" => interp
    | _ => false

theorem remaining (iplt interp : Bool) :
    dynamicGuard (some none) iplt interp = some (iplt || interp) := by
  unfold dynamicGuard
  simp only [writer]
  rfl

/-- Program inputs to the final two projections, after excluding both
authentication sources. No premise about the value of force_dynamic,
pie_loader, pic, requires_metadata or the presence of output metadata. -/
theorem ordinary (p : Selection) (j : Command.Job)
    (kind : p.options.kind = .exec) (libs : p.link.source.libraries = #[])
    (exports : j.loading.exportDynamic = false) (lists : j.loading.lists = [])
    (supplied empty : Bool) (keep : List (String × Bool) → Bool) :
    fast (switches p.options.kind j.loading supplied empty keep)
      p.link.source.libraries.size false false = some true := by
  rw [selected,kind,libs]
  simp [switches,exports,lists]

theorem raw {disk : CoreLink.Files} {args : List String} {p : Selection}
    (domain : Domain disk args) (ask : AsksSystemFor inv disk args p) :
    p.options.machine = .x86 ∧ p.link.source.libraries = #[] ∧
    ∃ s : Command.State, (inv.interpret args : CoreLink.Snapshot _) = pure s ∧
      s.job.fixed = true ∧ ∀ supplied empty keep,
      fast (switches p.options.kind s.job.loading supplied empty keep)
        p.link.source.libraries.size false false = some true := by
  have h := DriverRawNoDyn.asked domain ask
  refine ⟨?_,h.libraries,?_⟩
  · cases ask with
    | intro _ _ _ cover _ =>
      have x := (Bool.and_eq_true _ _ |>.mp cover).1
      exact eq_of_beq x
  · obtain ⟨b,ps,rfl,rest⟩ := domain
    have d : Domain disk (argv b ps) := ⟨b,ps,rfl,rest⟩
    exact ⟨state b ps,parsed d,rfl,ordinary p _ h.options.1 h.libraries rfl rfl⟩

/-- Static search mode does not force the fast branch. The command
still has fixed=true, with export-dynamic and an empty interpreter. -/
theorem staticExport (j : Command.Job) (fixed : j.fixed = true) :
    let changed := {j with loading.exportDynamic := true}
    changed.fixed = true ∧ fast (switches .exec changed.loading false true (fun _ => false))
      0 false false = some false := by
  refine ⟨fixed,?_⟩
  rw [selected]
  rfl

theorem reject : let e := switches .exec {} false true (fun _ => true)
    fast e 1 false false = some false ∧ fast e 0 true false = some false ∧
    fast e 0 false true = some false ∧
    fast (switches .pie {} false true (fun _ => false)) 0 false false = some false ∧
    fast (switches .exec {lists := [("empty",true)]} false true (fun _ => true))
      0 false false = some false ∧ layoutInfo (some false) = none := by
  simp only [selected]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms selected
#print axioms remaining
#print axioms ordinary
#print axioms raw
#print axioms staticExport
#print axioms reject
end LinkReference.Equivalence.DriverNoDynamicInfo
