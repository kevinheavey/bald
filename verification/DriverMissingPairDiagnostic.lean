import DriverMissingPair

/-! A concrete selection report and diagnostic table for the static link.
The table uses its own numbering. No successful scan is assumed. -/
namespace LinkReference.Equivalence.DriverGnuDomain.MissingPair
open SystemLink SystemLink.Meaning SystemLink.Stages DriverMissingStrong
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
attribute [local cbv_eval] Std.HashSet.ofArray_eq_ofList
attribute [local cbv_opaque] LinkReference.System.named

def report : Chosen where
  files := [("a.o",0),("b.o",0)]
  kept := .ofList [(("a.o",0),1),(("a.o",0),3),(("a.o",0),4),
    (("b.o",0),1),(("b.o",0),2),(("b.o",0),3)]
  homes := .ofList [("_start",.inside ("a.o",0) 1 0),("g",.missing),("f",.inside ("b.o",0) 1 0)]

theorem fits : report.Fits program := by
  apply List.all_eq_true.mp
  have exports : exported program.options program.link = [] := by cbv
  have none_ : exportable program.options program.link = [] := by cbv
  have same : report.misexported program = [] := by
    unfold Chosen.misexported
    rw [exports,none_]
    kernel_rfl
  unfold Chosen.conditions
  rw [same]
  cbv

theorem uses : report.uses program = [(0,use)] := by cbv

def table : Table where
  globals := #[⟨"g",0,true,1,0⟩,⟨"f",1,false,0,0⟩,⟨"_start",1,false,0,0⟩]
  undefined := [0]
  tail := 3
  lookup f s := if f = 0 then [none,some 2,some 0][s]?.join
    else if f = 1 && s = 1 then some 1 else none
  fail := true
  reportObjects := true
  ignored := []

theorem tracks : Tracks program report table := by
  constructor
  · intro i g row lt rank
    change i < 3 at lt
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact List.mem_cons_self
    · have h : g = ⟨"f",1,false,0,0⟩ := Option.some.inj row.symm
      rw [h] at rank; cases rank
    · have h : g = ⟨"_start",1,false,0,0⟩ := Option.some.inj row.symm
      rw [h] at rank; cases rank
  · intro f r used k _
    unfold k
    rw [uses,List.mem_singleton,Prod.mk.injEq] at used
    obtain ⟨rfl,rfl⟩ := used
    exact ⟨0,table.globals[0],rfl,rfl,by decide_cbv⟩
  · exact fun _ => ⟨rfl,rfl,rfl⟩

theorem found {live} (kept : (0,use) ∈ live) : 0 ∈ table.errors live := by
  obtain ⟨i,id,bad⟩ := diagnostic (evidence rooted fits lacks) tracks
    (live := live) (by rw [uses]; simpa using kept)
  rw [site.1] at id
  have eq : 0 = i := Option.some.inj id
  exact eq.symm ▸ bad

theorem controls :
    table.errors (report.uses program) = [0] ∧
    table.errors [] = [] ∧
    {table with ignored := ["g"]}.errors (report.uses program) = [] ∧
    {table with globals := table.globals.modify 0 fun g => {g with strong := 0}}.errors
      (report.uses program) = [] := by
  rw [uses]; decide +kernel

theorem weakUse :
    let k := program.link.key code.file use.symbol
    let source := program.link.source
    let optional := {source with globals := source.globals.modify k fun g => {g with strong := false}}
    {program.plan with link := {program.link with source := optional}}.lacks k = false := by cbv

/-- The row and liveness premises hold together on this selection. -/
theorem witness :
    Domain files args ∧ RootUse program code use ∧
    program.plan.lacks (program.link.key code.file use.symbol) = true ∧
    report.Fits program ∧ Tracks program report table ∧
    table.errors (report.uses program) = [0] ∧ referenceFor inv files args = none :=
  ⟨member,rooted,lacks,fits,tracks,controls.1,refused⟩

variable {i : Between} {calls : LinkRoutes.Calls i.types}

/-- Allow the implementation to choose its own IDs. Keep the relationship
to its selected rows separate from the contract of the undefined check. -/
structure Checks (calls : LinkRoutes.Calls i.types) where
  chosen : LinkRoutes.Program i.types → Chosen
  rows : LinkRoutes.Program i.types → Table
  live : LinkRoutes.Program i.types → List (Nat × Reloc)
  select : ∀ x, LinkRoutes.Stage.inputs calls files args = some x →
    (chosen x).Fits program ∧ Tracks program (chosen x) (rows x) ∧
      (chosen x).uses program ⊆ live x
  pass : ∀ x : LinkRoutes.Program i.types,
    calls.undefined x.settings x.files x.binding x.live = some () →
      (rows x).errors (live x) = []

theorem pipeline (checks : Checks calls) : (driven calls).link files args = none :=
  DriverMissingStrong.refuses rooted lacks checks.chosen checks.rows checks.live checks.select checks.pass

/-- A trace of this one invocation suffices. Even if the archive walker
has no kernel equations, a successful return contradicts the diagnostic. -/
theorem driver (checks : Checks calls) {mix r trace state}
    (faith : LinkRoutes.Faithful calls files args) (threads : LinkRoutes.Threads mix)
    (run : LinkSchedule.Returns LinkRoutes.table .link r trace)
    (does : LinkRoutes.Does calls mix files args (LinkRoutes.start calls) trace state) :
    r = false := by
  cases r with
  | false => rfl
  | true =>
    obtain ⟨_,_,ok⟩ := (LinkRoutes.driver faith threads run does).1 rfl
    rw [← driven_link, pipeline checks] at ok
    cases ok

theorem routed (direct : NoMembers) (checks : Checks calls) {mix bald}
    (faith : ∀ fs xs, Domain fs xs → MeantFor inv fs xs → LinkRoutes.Faithful calls fs xs)
    (threads : LinkRoutes.Threads mix) (runs : DrivesFor calls inv mix Domain bald) :
    bald files args = none :=
  (drives_asked faith threads runs member (asks direct)).trans (pipeline checks)

#print axioms witness
#print axioms routed
#print axioms driver
#print axioms fits
#print axioms found
#print axioms controls
#print axioms weakUse
#print axioms pipeline
end LinkReference.Equivalence.DriverGnuDomain.MissingPair
