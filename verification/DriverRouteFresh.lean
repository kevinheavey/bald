import DriverFreshExitsRoutes

/-!
Foreign errors on the direct ld.bfd path. As in DriverFreshExits this
models guards by inspection. The option tests below are for its literal
argv only, with no environment overrides. The Rust hand-through of those
settings, the materialized objects and the layout observations is external.
-/
namespace LinkReference.Equivalence.DriverRouteFresh
open CoreLink (Files Snapshot)
open DriverFreshExits DriverRouteEvidence
open SystemLink.Meaning (Covers)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- prepare_population, after selection and before materialization.
Overapproximate permitted GC replay by its first conjunct. Include every
fallible extraction report and command_line's trace-symbol write. -/
def beforeParse (j : Command.Job) : Bool :=
  j.gc || j.reports.trace != 0 || j.reports.whyExtract.isSome ||
    j.reports.archiveStats.isSome || (j.options.flavor == some .lld && !j.traced.isEmpty)

/-- After materialization try_with_load_order checks a one-based rank.
On fresh GNU inputs this is either the position in extraction order or
in visit_order (or zero for an absent entry). Check even the largest
possible rank, without constructing a 31-bit vector. -/
def overflow (rank : Nat) := decide (0x80000000 ≤ rank)

def rankRisk (order : List Nat) := overflow order.length

def DirectOrder (order : List Nat) : Prop :=
  order.Nodup ∧ order ⊆ List.range 2

theorem ranks {order} (h : DirectOrder order) : rankRisk order = false := by
  have bound := h.1.length_le_of_subset h.2
  rw [List.length_range] at bound
  unfold rankRisk overflow
  exact decide_eq_false (by omega)

/-- secure_gateway_veneers calls append even on GNU x86. An empty ARM
scan alone does not rule out reading a previous import library.
resume_output_preparation checks the first nonzero machine for SPARCV9
and each AArch64 input for execute-only sections (allow any flags). -/
def afterLoaded (importLibrary xo relocatable : Bool) (machines : List Nat) : Bool :=
  (!relocatable && (importLibrary || machines.contains 40)) ||
    machines.find? (· != 0) == some 43 ||
    (xo && !relocatable && machines.contains 183)

theorem native {ms : List Nat} (h : ∀ m ∈ ms, m = 62) (xo rel : Bool) :
    afterLoaded false xo rel ms = false := by
  have absent : ∀ m, m ≠ 62 → m ∉ ms := fun m ne mem => ne (h m mem)
  have first : ms.find? (· != 0) ≠ some 43 :=
    fun eq => absent 43 (by decide) (List.mem_of_find?_eq_some eq)
  simp [afterLoaded,absent 40 (by decide),absent 183 (by decide),first]

/-- check_sections returns a deferred error only on architectures
that relax code. On x86 an error with no script fails assignment itself.
The script pass can independently supply an earlier pending message. -/
def pending (o : SystemLink.Options) (script sections : Option String) : Option String :=
  (if o.script.isSome then script else none).or
    (if o.machine == .riscv || o.machine == .loongarch then sections else none)

structure Checks where
  extracted : List Nat
  visits : List Nat
  script : Option String
  sections : Option String
  scans : List Bool

/-- Only the switches of the fixed response-free command are interpreted
here. In particular no option argument is a switch. -/
def previousLibrary (words : List String) : Bool :=
  words.any fun w => w == "--in-implib" || w.startsWith "--in-implib="

structure Risks where
  reports : Bool
  order : Bool
  resume : Bool

def risk (j : Command.Job) (d : Checks) (ms : List Nat) : Risks :=
  ⟨beforeParse j, rankRisk d.extracted || rankRisk d.visits,
    afterLoaded (previousLibrary argv) (argv.contains "--xosegment")
      j.finish.relocatable ms⟩

def layout (j : Command.Job) (o : SystemLink.Options) (d : Checks) : Layout where
  machine := o.machine
  relocatable := j.finish.relocatable
  lld := j.options.flavor == some .lld
  branchOption := if argv.contains "--branch-to-branch" then some true else none
  optLevel := none
  optimizeBB := argv.contains "--optimize-bb-jumps"
  packed := j.packRelative.getD false
  noInhibit := j.given.contains "--noinhibit-exec" || j.given.contains "--noinhibit_exec"
  relaxableGot := d.scans
  overlap := pending o d.script d.sections
  -- bald-args-values accepts -z execute-only-report= only in LLD mode.
  executeOnlyReport := j.options.flavor == some .lld &&
    argv.any (·.startsWith "execute-only-report=")

private def fields (k : Command.Job) :=
  (beforeParse k,k.kind,k.finish.relocatable,k.packRelative,k.options.flavor)

theorem options {fs j} (hand : HandsFor driver fs argv j) :
    beforeParse j = false ∧ j.kind = .executable ∧ j.finish.relocatable = false ∧
      j.packRelative = none ∧ j.options.flavor = some .gnu := by
  obtain ⟨_,_,one,_,_,_,_⟩ := hand
  have computes : (fun disk : Files => ((driver.interpret argv : Snapshot _).run disk).toOption.map
      (fun st => fields st.job)) =
      (fun _ => some (false,.executable,false,none,some .gnu)) := by kernel_rfl
  have parsed := congrFun computes fs
  rw [one] at parsed
  simpa only [fields,Prod.mk.injEq] using Option.some.inj parsed

theorem ordinary {fs j o d} (hand : HandsFor driver fs argv j) (cover : Covers o = true)
    (got : ∀ b ∈ d.scans, b = false) : Ordinary j (layout j o d) := by
  obtain ⟨_,fixed,finalImage,pack,gnu⟩ := options hand
  simp only [Covers,Bool.and_eq_true,beq_iff_eq] at cover
  refine ⟨fixed,finalImage,rfl,?_,rfl,.inl ?_,rfl,?_,got,?_,?_⟩
  · simp [layout]
  · simp [layout,gnu]
  · simp [layout,pack]
  · simp [layout,pending,cover.1,Option.isNone_iff_eq_none.mp cover.2]
  · simp [layout,gnu]

#print axioms ranks
#print axioms native
#print axioms options
#print axioms ordinary
end LinkReference.Equivalence.DriverRouteFresh
