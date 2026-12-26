import DriverBindOrdinary
import DriverUseHome

/-! Nonvacuity on the two GNU commands. Compute the strict choice on the
PC32 objects. No owner or home from DriverHomePair is supplied to resolve
the reference. The duplicate control changes only the caller bytes. -/
namespace LinkReference.Equivalence.DriverBindOrdinary.Pair
open SystemLink SystemLink.Meaning SystemLink.Stages LinkEvaluate LinkRoutes
open DriverRouteEvidence.Witness (args o1)
open DriverPositiveExample.PC (a inputs program files fate)
open SystemExample (b)
open DriverHomePair (report pc32)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 100000000
attribute [local cbv_opaque] LinkReference.System.named

evaluated result : CoreLink.Result Choosing := (request o1).choose inputs
evaluated chosen : Choosing := result.toOption.getD {}
evaluated objects : List ObjectFile := chosen.files.toList
evaluated drops : List (Std.HashSet Nat) := chosen.dropped.toList

theorem pair : chosen.files = #[a,b] := by
  apply Array.toList_inj.mp
  rw [objects_is]
  rfl

private theorem opts : OrdinaryOptions o1 := by
  constructor <;> kernel_rfl

private theorem check (u : ObjectFile) (groups : u.comdats = [])
    (names : u.symbols.all (fun y => decide (definedNames y.name = [y.name])) = true)
    (rows : (List.range u.symbols.size).all (fun j =>
      let y := u.symbols[j]!
      decide (y.binding ≠ 0 → 0 < j ∧ y.binding = 1 ∧ y.location ≠ .common ∧
        u.loses {} y = false)) = true) : PlainFile u := by
  refine ⟨groups,fun y hy => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp names y hy),?_⟩
  intro j lt
  exact of_decide_eq_true (List.all_eq_true.mp rows j (List.mem_range.mpr lt))

private theorem plainA : PlainFile a := check a rfl (by cbv) (by cbv)
private theorem plainB : PlainFile b := check b rfl (by cbv) (by cbv)

private theorem plainPair {c : Choosing} {u : ObjectFile} (first : PlainFile u)
    (objs : c.files.toList = [u,b]) (lost : c.dropped.toList = [{},{}]) : Plain c := by
  constructor
  · intro x mem
    rw [← Array.mem_toList_iff,objs] at mem
    simp at mem
    rcases mem with rfl | rfl
    · exact first
    · exact plainB
  · intro i lt
    rw [← Array.length_toList,objs] at lt
    rw [← Array.getElem?_toList,lost]
    change i < 2 at lt
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

noncomputable def named := System.named inputs fate.link

theorem success : Success o1 inputs named chosen program := by
  refine ⟨opts,?_,?_,plainPair plainA (by rw [pair]) (by rw [drops_is]; rfl),?_,?_,?_⟩
  · rw [result_is,← chosen_is]; rfl
  · unfold Chosen.choose
    rw [DriverPositiveExample.PC.settles]
    change (trim inputs fate DriverPositiveExample.PC.index).bind _ = _
    rw [DriverPositiveExample.PC.trims]
    rfl
  · rw [pair,DriverHomePair.pair]
  · rw [pair]
    change ["a.o","b.o"].Nodup
    decide
  · rw [pair]
    intro x mem
    simp at mem
    rcases mem with rfl | rfl <;> decide +kernel

private theorem parsed : Ideal.objects (DriverTwicePair.Model.stages false) files args =
    some chosen.files.toList := by
  rw [pair,← opts.strict]
  exact DriverTwicePair.Model.pc_parsed

private theorem provider : DriverStrongHome.Strong chosen.files "f" 1 1 := by
  rw [pair]
  exact ⟨by decide +kernel,by decide +kernel,by kernel_rfl,rfl,.inl ⟨1,rfl⟩⟩

private theorem start : DriverStrongHome.Strong chosen.files "_start" 0 1 := by
  rw [pair]
  exact ⟨by decide +kernel,by decide +kernel,by kernel_rfl,rfl,.inl ⟨1,rfl⟩⟩

/-- All reports populated by the new walk pass the definitions check,
whether the caller's text was retained or discarded. -/
theorem passes (r : Chosen) (table : r.homes = (binding chosen.files).homes) :
    r.moved program = [] ∧ (r.conditions program)[2]? = some ("definitions",true) := by
  refine success.definitions ?_ table
  have entry : Provided chosen (program.link.name DriverHomePair.entry) := by
    rw [show program.link.name DriverHomePair.entry = "_start" by kernel_rfl]
    exact ⟨by decide +kernel,0,1,start⟩
  have target : Provided chosen (program.link.name DriverHomePair.target) := by
    rw [show program.link.name DriverHomePair.target = "f" by kernel_rfl]
    exact ⟨by decide +kernel,1,1,provider⟩
  intro k mem
  rw [DriverHomePair.used] at mem
  split at mem
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact entry
    · exact target
  · obtain rfl := List.mem_singleton.mp mem
    exact entry

/-- A real loaded record at byte 168 of a.o uses row 2. The result of
the strict model bind and the reference both point to b.o row 1. -/
theorem positive :
    DriverGnuDomain.Domain files args ∧
    AsksSystemFor DriverGnuDomain.inv files args program ∧
    ∃ w, Ideal.binding (DriverTwicePair.Model.stages false) files args = some w ∧
      (w "_start").winner = some (0,1) ∧
      (w "f").winner = some (1,1) ∧
      chosen.owner "f" = (.regular 1 1,false) ∧
      (∃ f s, DriverPCNumber.Direct files program 0 DriverPCNumber.Examples.src a f ∧
        f.sections[1]? = some s ∧ LinkObjects.rowOffsets f s = [168] ∧
        DriverDomainRela.decode a.bytes 168 = pc32) ∧
      (0,pc32) ∈ report.uses program ∧
      let k := program.link.key 0 pc32.symbol
      k ∈ report.used program ∧ k ∉ report.moved program ∧
      program.link.source.globals[k]!.owner = .regular 1 1 ∧
      program.link.definition k = some (1,b.symbols[1]!) ∧
      Chosen.home program k = .inside ("b.o",0) 1 0 := by
  obtain ⟨bound,exact_⟩ := success.bind parsed
  have use : (0,pc32) ∈ report.uses program := by
    rw [DriverHomePair.uses,DriverHomePair.live]
    exact .head _
  have order : DirectOrder chosen := by unfold DirectOrder; rw [pair]; cbv
  have target := (exact_ "f" 1 1).mpr provider
  refine ⟨DriverGnuDomain.pc,DriverPositiveExample.PC.bfd.1,_,bound,
    (exact_ "_start" 0 1).mpr start,target,success.owner_iff.mpr target,?_,use,?_⟩
  · obtain ⟨f,read⟩ := DriverPCNumber.Examples.sourceRead
    obtain ⟨s,slot,_,_,rows,_,decoded,_⟩ := DriverLivePair.sourceRows read
    refine ⟨f,s,read,slot,rows,?_⟩
    change DriverDomainRela.decode DriverPositiveExample.PC.one 168 = _
    rw [DriverPositiveExample.PC.one_is]
    exact decoded.symm
  have spelled : referenceName chosen.files[0]!.symbols[pc32.symbol]!.name = "f" := by
    rw [pair]; cbv
  obtain ⟨used,_,_,owner,defn,home,moved⟩ := success.relocation order use
    (by rw [pair]; decide +kernel) (by rw [pair]; decide +kernel)
    (by rw [pair]; kernel_rfl) (by rw [pair]; kernel_rfl)
    (by rw [spelled]; decide +kernel) (f := 1) (j := 1) (by rw [spelled]; exact provider)
  rw [spelled] at moved
  rw [pair] at defn home moved
  have read : (binding #[a,b]).read (1,1) = .inside ("b.o",0) 1 0 := by kernel_rfl
  rw [read] at home moved
  refine ⟨used,?_,owner,defn,home⟩
  exact fun bad => (moved.mp bad) DriverHomePair.home.2.1

theorem duplicate :
    ClashesFor DriverGnuDomain.inv DriverGnuDomain.Clash.files args ∧
    (∀ d, (request o1).choose DriverGnuDomain.Clash.inputs ≠ .ok d) ∧
    Ideal.binding (DriverTwicePair.Model.stages false) DriverGnuDomain.Clash.files args = none ∧
    (driven (DriverTwicePair.Model.stages false)).link DriverGnuDomain.Clash.files args = none := by
  have first : PlainFile DriverGnuDomain.Clash.a :=
    check _ rfl (by cbv) (by cbv)
  refine ⟨DriverGnuDomain.Clash.clashes,refusal opts.strict
    ((request o1).assigned_none opts.script) opts.machine ?_
    (plainPair first DriverTwicePair.retained.1 DriverTwicePair.retained.2)
    DriverTwicePair.twice ?_⟩
  · rw [← show supplied o1 DriverGnuDomain.Clash.inputs = DriverGnuDomain.Clash.inputs by
      simp [supplied,opts.machine],DriverGnuDomain.Clash.chosen_is,← DriverGnuDomain.Clash.choice_is]
    rfl
  · rw [DriverTwicePair.retained.1]
    exact DriverTwicePair.Model.parsed false

#print axioms success
#print axioms passes
#print axioms positive
#print axioms duplicate
end LinkReference.Equivalence.DriverBindOrdinary.Pair
