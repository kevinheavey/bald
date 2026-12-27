import DriverScanProgramsJobs
import DriverReadJoinBatch

/-! Recover width and the complete feature word from the very same
keyless GNU read. ELFCLASS64 alone would not exclude a widened input.
The ordered batch also fixes the bytes for the layout comparison. -/
open Aeneas Aeneas.Std Result LinkBytes bald_input_parse
namespace LinkReference.Equivalence.DriverScanPrograms
open DriverReadJoin DriverProductionRoot DriverProductionRoot.Bald
open DriverProductionFeatures

local instance (priority := high) scannerView {τ : Type} [bald_reloc_scan_x86_64.Foreign τ] :
    SharedTypes.Foreign τ := bald_reloc_scan_x86_64.Foreign.toForeign

variable {α σ : Type} [Foreign α] [Calls α] [bald_reloc_scan_x86_64.Foreign σ]

structure Ordered (α : Type) [Foreign α] [Calls α] (p : BaldStage.Program σ)
    (s : Plan σ) (xs : List BaldStage.Given) : Prop where
  runs : List.Forall₂ (ParsedBy α s.decode) xs p.files
  wide : ∀ u ∈ p.files, u.file.elf32 = false
  data : p.files.map (fun u => BaldStage.bytesOf u.file.data) = xs.map (·.bytes)

variable {r : Reader α σ} {s : Plan σ}

theorem delivered (layouts : Layouts α) (decode : Function.LeftInverse s.decode r.views.symbols)
    {n path b f u} (eligible : Eligible path b f) (read : Delivered r n path b f u) :
    ParsedBy α s.decode ⟨path,false,b⟩ u ∧ u.file.elf32 = false ∧ BaldStage.bytesOf u.file.data = b := by
  obtain ⟨_,info,clean,sound⟩ := eligible
  obtain ⟨tables,short,d,a,rfl,_,run,_,_,stamp_,carried,_⟩ := read
  obtain ⟨a',eq,_,_,_,wide,_⟩ := DriverProductionParse.present layouts rfl rfl info
    (Bool.and_eq_true_iff.mp clean).2 (DriverProductionParse.unmarked sound) run
  cases Option.some.inj eq
  refine ⟨⟨_,_,_,_,_,_,rfl,rfl,run,carried,?_⟩,?_,tables.bytes⟩
  · rw [stamp_]
    exact decode _
  · rw [stamp_]
    exact wide

def given (u : Raw (BaldStage.Parsed σ)) : BaldStage.Given := ⟨u.path,false,u.bytes⟩

variable {cmd : Command} {i : BaldStage.Inner} {disk : CoreLink.Files}
  {paths : List String} {x : BaldStage.Settings} {us : Inputs (BaldStage.Parsed σ)}

theorem ordered (layouts : Layouts α) (decode : Function.LeftInverse s.decode r.views.symbols)
    (batch : Batch r cmd i disk x paths us) {p : BaldStage.Program σ}
    (files : p.files = us.map Raw.object) : Ordered α p s (us.map given) := by
  have each (v : Raw (BaldStage.Parsed σ)) (mem : v ∈ us) :
      ParsedBy α s.decode (given v) v.object ∧ v.object.file.elf32 = false ∧
        BaldStage.bytesOf v.object.file.data = v.bytes := by
    obtain ⟨n,here⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨b,f,u,_,good,at_,read⟩ := batch.each n (by rw [← batch.names,List.length_map]; exact lt)
    cases Option.some.inj (here.symm.trans at_)
    exact delivered layouts decode good read
  constructor
  · rw [files,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun v m => (each v m).1
  · rw [files]
    intro u mem
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
    exact (each v m).2.1
  · rw [files,List.map_map,List.map_map]
    exact List.map_congr_left fun v m => (each v m).2.2

/-- Recover the successful binding call, with the actual winners and
live traversal, from the selected direct program. -/
theorem selected {tail : LinkRoutes.Calls (Types i σ)} {args}
    {q : DriverProductionRoot.Program (Types i σ)}
    (command : cmd DriverGnuDomain.inv disk args = some (x,paths))
    (batch : Batch r cmd i disk x paths us)
    (run : LinkRoutes.Stage.inputs (production (source r cmd) tail) disk args = some q) :
    (asBald q).settings = x ∧ (asBald q).files = us.map Raw.object ∧
    LinkRoutes.Stage.bind tail x (us.map Raw.object) = some (asBald q).binding := by
  have first : (front i (source r cmd)).command disk args = some (x,paths) := command
  unfold LinkRoutes.Stage.inputs production at run
  rw [opened _ _ first,batch.run] at run
  change (do
    let files ← us.mapM (calls (front i (source r cmd)) tail).parse
    let b ← LinkRoutes.Stage.bind tail x files
    let live ← LinkRoutes.Stage.live tail x files b
    return (⟨x,files,b,live⟩ : DriverProductionRoot.Program (Types i σ))) = some q at run
  erw [materialized (front i (source r cmd)) tail us] at run
  change (do
    let b ← LinkRoutes.Stage.bind tail x (us.map Raw.object)
    let live ← LinkRoutes.Stage.live tail x (us.map Raw.object) b
    return (⟨x,us.map Raw.object,b,live⟩ : DriverProductionRoot.Program (Types i σ))) = some q at run
  simp only [Option.bind_eq_bind,Option.pure_def] at run
  obtain ⟨b,bound,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  exact ⟨rfl,rfl,bound⟩

#print axioms delivered
#print axioms ordered
#print axioms selected
end LinkReference.Equivalence.DriverScanPrograms
