import LinkEvaluate
import DriverGnuDomain

/-! The optional -s in the raw ld.bfd domain. Track the entire parsed
state, including the option history, before comparing intake. -/
namespace LinkReference.Equivalence.DriverStripParity
open CoreLink (Files Snapshot)
open LinkReference.Command DriverGnuDomain

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def flags : ScriptSource.Flags := {static := true}

def item (p : String) : ScriptSource.Item := .input (.file p flags)

def history (strip : Bool) :=
  ["--static"] ++ (if strip then ["--strip-all"] else []) ++ ["--z","-z noexecstack","--output"]

private def initial (strip : Bool) (items : List ScriptSource.Item) : State :=
  {defaults with
    leading := true, flags, job.inputs := items, job.output := "out",
    job.given := history strip, job.loading.executableStack := false,
    job.finish.strip := if strip then .all else .nothing}

def state (strip : Bool) (paths : List String) : State :=
  {initial strip (paths.map item) with job.fixed := true}

private theorem options (strip : Bool) (paths : List String) :
    parse defaults (argv strip paths) = parse (initial strip []) paths := by
  have eq : (fun ps => parse defaults (argv strip ps)) = parse (initial strip []) := by
    cases strip <;> kernel_rfl
  exact congrFun eq paths

private theorem word {p : String} (hp : path p = true) (s : State) (rest : List String) :
    parse s (p :: rest) = parse (s.add p) rest := by
  simp only [path,Bool.and_eq_true] at hp
  have first := hp.1.2
  have dash : p.startsWith "-" = false := by
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨tail,e⟩
    rw [← e] at first
    change false = true at first
    contradiction
  have twice : p.startsWith "--" = false := by
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨tail,e⟩
    rw [← e] at first
    change false = true at first
    contradiction
  rewrite [parse]
  · simp [longName,dash,twice]
  · intro e
    subst p
    contradiction

private theorem suffix (strip : Bool) (paths : List String) (clean : ∀ p ∈ paths, path p = true)
    (items : List ScriptSource.Item) :
    parse (initial strip items) paths = .ok (initial strip (items ++ paths.map item)) := by
  induction paths generalizing items with
  | nil => rw [List.map_nil,List.append_nil]; rfl
  | cons p ps ih =>
    rw [word (clean _ List.mem_cons_self)]
    change parse (initial strip (items ++ [item p])) ps = _
    rw [ih (fun q h => clean q (List.mem_cons_of_mem _ h)),List.append_assoc]
    rfl

variable {disk : Files} {paths : List String} {strip : Bool}

private theorem domain (h : Domain disk (argv strip paths)) :
    paths ≠ [] ∧ paths.length ≤ 64 ∧ ∀ p ∈ paths, Direct disk p := by
  obtain ⟨s,ps,e,rest⟩ := h
  have eq : paths = ps := by
    cases strip <;> cases s <;> simp [argv] at e <;> exact e
  exact eq.symm ▸ rest

theorem toggle (h : Domain disk (argv strip paths)) (other : Bool) :
    Domain disk (argv other paths) :=
  ⟨other,paths,rfl,domain h⟩

theorem parsed (h : Domain disk (argv strip paths)) :
    (inv.interpret (argv strip paths) : Snapshot _) = pure (state strip paths) := by
  have clean : ∀ p ∈ paths, path p = true := fun p hp => ((domain h).2.2 p hp).1
  rw [DriverGnuDomain.interpret h,options,suffix strip paths clean,List.nil_append]
  cases strip <;> rfl

/-- Complete state equality after exactly two updates. The -z keyword
and the option taking it both have entries in the canonical history. -/
theorem difference (paths : List String) :
    state true paths = {state false paths with
      job.finish.strip := .all
      job.given := ["--static","--strip-all","--z","-z noexecstack","--output"]} ∧
    (state false paths).job.finish.strip = .nothing ∧
    (state false paths).job.given = ["--static","--z","-z noexecstack","--output"] :=
  ⟨rfl,rfl,rfl⟩

/-- Response expansion preserves each argv, including the optional word.
Both invocations have the same static file arguments after parsing. -/
theorem intake (h : Domain disk (argv strip paths)) (b : Bool) :
    inv.select (argv b paths) = .ok (⟨.bfd,false⟩,argv b paths) ∧
    (inv.expand (argv b paths) : Snapshot _) = pure (argv b paths) ∧
    (inv.interpret (argv b paths) : Snapshot _) = pure (state b paths) ∧
    ((state b paths).job.retained : Snapshot _) = pure (state b paths).job ∧
    (state b paths).job.inputs = paths.map item ∧
    (state b paths).job.options = defaults.job.options ∧
    (state b paths).job.kind = .executable ∧ (state b paths).job.fixed = true ∧
    (state b paths).job.output = "out" ∧ (state b paths).job.loading.executableStack = false := by
  have d := toggle h b
  refine ⟨profile d,expansion d,parsed d,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases b <;> rfl

/-- The script and direct input expansion is identical, including any error. -/
theorem read (paths : List String) :
    ((state true paths).job.read : Snapshot _) = (state false paths).job.read := rfl

/-- This equality also holds before specializing to x86-64 and no script. -/
theorem settings (paths : List String) :
    (System.settings (System.yielding (state true paths).job) (m := Snapshot)) =
    (System.settings (System.yielding (state false paths).job) (m := Snapshot)) := by
  have eq : (fun ps => System.settings (System.yielding (state true ps).job) (m := Snapshot)) =
      (fun ps => System.settings (System.yielding (state false ps).job) (m := Snapshot)) := by
    kernel_rfl
  exact congrFun eq paths

/-- Execute the same invocation and retain-symbols step as Invocation.link. -/
def job (b : Bool) (paths : List String) : Snapshot Job := do
  (← inv.interpret (argv b paths)).job.retained

theorem exactJob (h : Domain disk (argv strip paths)) (b : Bool) :
    job b paths = pure (state b paths).job := by
  rw [job,parsed (toggle h b)]
  exact (intake h b).2.2.2.1

/-- The prefix of System.opened up to the point where gathering starts. -/
def prepare (j : Job) : Snapshot (ScriptSource.State × SystemLink.Options) := do
  let (src,text) ← j.read
  let o ← System.settings (System.yielding j) (← System.target src) text
  return (src,o)

theorem parity (h : Domain disk (argv strip paths)) :
    (job true paths >>= fun j => j.read) = (job false paths >>= fun j => j.read) ∧
    (job true paths >>= prepare) = (job false paths >>= prepare) := by
  rw [exactJob h,exactJob h]
  refine ⟨read paths,?_⟩
  change prepare (state true paths).job = prepare (state false paths).job
  unfold prepare
  rw [read,settings]

#print axioms parsed
#print axioms difference
#print axioms intake
#print axioms parity
end LinkReference.Equivalence.DriverStripParity
