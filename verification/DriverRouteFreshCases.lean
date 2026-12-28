import DriverRouteFreshExecution
import DriverFreshExitsCases
import DriverPositiveExample

/-! A live PC32 use on the same disk as the reference success. The
Calls model checks magic and returns empty output, as in the route
witness. This tests the premises together, not agreement of images. -/
namespace LinkReference.Equivalence.DriverRouteFresh.Cases
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverFreshExits (argv Fresh eager)
open DriverFreshExits.Cases (cold pick)
open DriverPositiveExample
open DriverWitness (passes mix follow_within)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

-- Expose the byte reader even inside the recursive string-table scan.
private def scan (read : Nat → Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | p, n+1 => if read p = 0 then some p else scan read (p+1) n

open Relr.Elf in
private theorem scan_eq (b : ByteArray) : terminator b = scan (bytes b) := by
  funext p n
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [terminator,scan,ih]

open Relr.Elf Relr.Elf.Objects in
theorem fresh : Fresh PC.files cold := by
  have left : eager PC.first = some (.object 0 false) := by
    rw [← PC.one_is]
    -- Use the checked digit table for every byte read by the object parser.
    delta eager readInfoAs readInfoFor readSection indexedSymbols indexedSymbol
      resolveIndex readSymbol indexTable directoryEncoding sectionCount sectionNames
      number nameAt stringAt label
    simp only [scan_eq,funext PC.one_bytes,PC.one_size]
    decide +kernel
  exact ⟨by kernel_rfl,by kernel_rfl,⟨PC.first,by kernel_rfl,left⟩,
    ⟨LinkShared.second,by kernel_rfl,DriverFreshExits.Cases.right⟩⟩

def checks : Checks := ⟨[],[0,1],none,none,[false,false]⟩

theorem materialized : ∃ t : LinkRoutes.State Witness.types.types,
    replay Witness.stages mix PC.files argv passes (start Witness.stages) = some t ∧
    Materialized (i := Witness.types) PC.files id t ∧ t.out = some ByteArray.empty := by
  have result : (replay Witness.stages mix PC.files argv passes (start Witness.stages)).map
      (fun s => (s.objects,s.out)) =
      some (some [PC.first,LinkShared.second],some ByteArray.empty) := by kernel_rfl
  obtain ⟨t,run,eq⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨objs,out⟩ := Prod.mk.inj eq
  refine ⟨t,run,⟨⟨PC.first,LinkShared.second,objs,rfl,rfl⟩,?_⟩,out⟩
  intro path mem b read
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> simp [PC.files] at read <;> subst b <;> kernel_rfl

theorem positive :
    AsksSystemFor DriverFreshExits.driver PC.files argv PC.program ∧
    referenceFor DriverFreshExits.driver PC.files argv = some PC.own ∧ ¬ Excused PC.program ∧
    ∃ t, Returns (route (guarded clear) .settled) .link true passes ∧
      Returns table .link true passes ∧ Does Witness.stages mix PC.files argv (start Witness.stages) passes t ∧
      Atom.foreign ∉ passes ∧ t.out = some ByteArray.empty := by
  obtain ⟨ask,ref,no⟩ := PC.bfd
  refine ⟨ask,ref,no,?_⟩
  obtain ⟨hand,_,_,cover,_⟩ := ask
  obtain ⟨t,run,objects,out⟩ := materialized
  have extracted : DirectOrder checks.extracted := by unfold DirectOrder; decide
  have visits : DirectOrder checks.visits := by unfold DirectOrder; decide
  have got : ∀ b ∈ checks.scans, b = false := by decide
  refine ⟨t,execution (pool := .caller) PC.bfd.1 hand fresh objects extracted visits got ?_ run out⟩
  unfold observed
  rw [DriverFreshExits.proceeds (DriverFreshExits.ordinary_guards fresh hand),
    safe hand objects extracted visits]
  have done := settled (inv := DriverFreshExits.driver) (files := PC.files) (args := argv)
    ⟨hand,PC.program.options,cover,rfl⟩ (ordinary hand cover got)
  rw [done]
  exact ⟨40,follow_within (pick := pick) (by decide +kernel)⟩

theorem controls :
    beforeParse { gc := true } = true ∧
    beforeParse { reports := { whyExtract := some "why" } } = true ∧
    beforeParse { reports := { archiveStats := some "stats" } } = true ∧
    beforeParse { reports := { trace := 1 } } = true ∧
    overflow 0x7fffffff = false ∧ overflow 0x80000000 = true ∧
    afterLoaded (previousLibrary ["--in-implib=old.o"]) false false [62,62] = true ∧
    afterLoaded false false false [0,43] = true ∧
    afterLoaded false false false [62,40] = true ∧
    afterLoaded false true false [62,183] = true ∧
    pending { machine := .riscv } none (some "overlap") = some "overlap" ∧
    pending { machine := .x86 } none (some "overlap") = none := by decide +kernel

theorem edges :
    let report : Path := ⟨[.enter .select (some true),.foreign],false⟩
    let order : Path := ⟨[.enter .selectBeside (some true),did .parse,.foreign],false⟩
    let resume : Path := ⟨[.enter .loaded (some true),.foreign],false⟩
    report ∈ guarded {clear with reports := true} .population ∧
    order ∈ guarded {clear with order := true} .population ∧
    resume ∈ guarded {clear with resume := true} .prepare ∧
    report ∉ guarded clear .population ∧ order ∉ guarded clear .population ∧
    resume ∉ guarded clear .prepare ∧
    ⟨[.foreign],false⟩ ∈ guarded clear .prepare ∧
    ⟨[.enter .select (some true),.call .parse (some false)],false⟩ ∈ guarded clear .population := by
  decide

#print axioms fresh
#print axioms materialized
#print axioms positive
#print axioms controls
#print axioms edges
end LinkReference.Equivalence.DriverRouteFresh.Cases
