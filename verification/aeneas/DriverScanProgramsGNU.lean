import DriverScanProgramsParsed
import DriverReadJoinGNU

/-! Read by operand position, including repeated paths. The domain
bounds the FileId conversion. The reader and successful driver selection
determine the actual inputs to bind, without an assumed parse trace. -/
open Aeneas Aeneas.Std Result ParseReturns bald_input_parse
namespace LinkReference.Equivalence.DriverScanPrograms
open DriverReadJoin DriverProductionRoot DriverProductionRoot.Bald
open DriverGnuDomain (Domain argv)
attribute [local instance high] scannerView

variable {α σ : Type} [Foreign α] [Calls α] [bald_reloc_scan_x86_64.Foreign σ]
  {r : Reader α σ} {s : Plan σ} {i : BaldStage.Inner} {disk : CoreLink.Files}
  {strip : Bool} {paths : List String}

theorem rawFiles (h : Domain disk (argv strip paths))
    {cmd x us} (batch : Batch r cmd i disk x paths us) :
    us ≠ [] ∧ us.length ≤ 64 ∧
    ∀ a ∈ us.map given, DriverGnuDomain.regular a.bytes = true := by
  obtain ⟨other,ps,e,ne,few,direct⟩ := h
  have eq : paths = ps := by
    cases strip <;> cases other <;> simp [argv] at e <;> exact e
  subst ps
  have len : us.length = paths.length := by rw [← batch.names,List.length_map]
  refine ⟨fun empty => ne (by rw [← batch.names,empty]; rfl),len.le.trans few,?_⟩
  intro a m
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
  have lt : n < paths.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨b,f,u,read,_,get,_⟩ := batch.each n lt
  obtain ⟨_,_,same,regular⟩ := (direct _ (List.getElem_mem lt)).read
  cases Option.some.inj (at_.symm.trans get)
  cases Option.some.inj (read.symm.trans same)
  exact regular

variable [Quiet α] [QuietTables α] [QuietClasses α]

theorem loaded (settings : LinkReference.Command.State → BaldStage.Settings)
    (laws : Contracts r) (decode : Function.LeftInverse s.decode r.views.symbols)
    (tail : LinkRoutes.Calls (Types i σ))
    (domain : Domain disk (argv strip paths)) (ready : DriverReadJoin.Ready disk paths)
    {q : DriverProductionRoot.Program (Types i σ)}
    (run : LinkRoutes.Stage.inputs (production (source r (DriverReadJoin.command settings)) tail)
      disk (argv strip paths) = some q) :
    let p := asBald q
    p.files.length = paths.length ∧ p.files ≠ [] ∧ p.files.length ≤ 64 ∧
    LinkRoutes.Stage.bind tail p.settings p.files = some p.binding ∧
    ∃ xs, Ordered α p s xs ∧ ∀ a ∈ xs, DriverGnuDomain.regular a.bytes = true := by
  obtain ⟨us,batch,_⟩ := gnu settings r laws i tail domain ready
  obtain ⟨x,files,bound⟩ := selected (interpreted settings domain) batch run
  obtain ⟨ne,few,raw⟩ := rawFiles domain batch
  dsimp only
  refine ⟨?_,?_,?_,?_,us.map given,ordered laws.layouts decode batch files,raw⟩
  · rw [files,List.length_map,← batch.names,List.length_map]
  · intro empty
    rw [files] at empty
    exact ne (List.map_eq_nil_iff.mp empty)
  · rw [files,List.length_map]
    exact few
  · rw [x,files]
    exact bound

#print axioms rawFiles
#print axioms loaded
end LinkReference.Equivalence.DriverScanPrograms
