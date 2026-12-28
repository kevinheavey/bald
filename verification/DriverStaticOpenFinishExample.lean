import DriverStaticOpenFinish
import DriverPositiveExample
import DriverWitness

/-! Replay the PC32 pair with the driver's byte stores. The fixture supplies
the already computed image and layout. It does not use JoinWitness.Good
or ask the reference for a file in openInputs. -/
namespace DriverStaticOpenFinish.Example
open LinkReference.Equivalence SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
open DriverWitness (between programOf)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def run : JoinWitness.Run := ⟨program,[],places,file,file,opened,{},fun _ _ => false⟩

def calls : LinkRoutes.Calls between.types :=
  { DriverWitness.calls with openInputs := fun _ _ => some (run,()) }

def meaning : Meanings (LinkRoutes.Program between.types) between.Slots
    (between.Sections × between.Addresses) where
  invocation := .driver "ld.bfd"
  on fs argv := fs = files ∧ argv = args
  knows x p kept := x = programOf run ∧ p = program.grown [] ∧ kept = fun _ => true
  slots := JoinWitness.Run.slots
  changes x := JoinWitness.Run.changes x.settings
  places t _ := JoinWitness.Run.places t

theorem ready : Ready (driven (disabled calls)) meaning files args program []
    (fun _ => true) (programOf run) run ((),()) := by
  have ref : (referenceFor (.driver "ld.bfd") files args).isSome := by rw [bfd.2.1]; rfl
  refine ⟨⟨⟨⟨rfl,rfl⟩,bfd.1,ref⟩,rfl,rfl,rfl,rfl⟩,rfl,?_,rfl⟩
  apply Slots.enough_of_lacking
  change Slots.lacking (program.grown []) {} (fun _ _ => false) (fun _ => true) = []
  rw [show program.grown [] = case.program from congrArg Case.program case_is]
  kernel_rfl

theorem written (t l) :
    (driven (disabled calls)).write (programOf run) t l = some file :=
  DriverWitness.writes (programOf run) t l

-- Read a complete little-endian field from the checked file numeral.
private theorem field (p n : Nat) :
    Relr.Elf.number file p n = whole >>> (8*p) % 256^n := by
  induction n generalizing p with
  | zero => simp [Relr.Elf.number,Relr.Store.read,Relr.value,Nat.mod_one]
  | succ n ih =>
    have step : Relr.Elf.number file p (n+1) =
        Relr.Elf.bytes file p + 256 * Relr.Elf.number file (p+1) n := by
      simp only [Relr.Elf.number,Relr.Store.read,List.range_succ_eq_map,List.map_cons,
        List.map_map,Function.comp_def,Relr.value,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
    rw [step,file_bytes,ih,Nat.mul_add,Nat.mul_one,Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow (whole >>> (8*p)) 8,Nat.pow_succ]
    have e := Nat.mod_add_div ((whole >>> (8*p)) % (256^n * 256)) 256
    rw [Nat.mod_mul_left_mod,Nat.mod_mul_left_div_self] at e
    exact e

attribute [local cbv_eval] field

evaluated rows : List LinkReference.Program := LinkReference.loads file

theorem headers : DriverOpenStatic.Headers file := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · unfold DriverOpenStatic.SectionsFit; decide_cbv
  · rw [rows_is]; decide
  · rw [rows_is,file_size]; decide
  · rw [rows_is]; decide
  · decide_cbv

theorem staticWrite : StaticWrite (disabled calls) meaning where
  extent _ _ _ _ _ x _ _ n r len := by
    obtain rfl := r.chose.knows.1
    have eq : file.size = n := Option.some.inj len
    exact eq ▸ headers.size
  headers _ _ _ _ _ x t l image old b r len applied rewritten last := by
    obtain rfl := r.chose.knows.1
    have made : (driven (disabled calls)).write (programOf run) t l = some b := by
      simp only [driven,len,Option.bind_eq_bind,Option.bind_some,applied,rewritten,last]
    have eq := Option.some.inj (made.symm.trans (written t l))
    have scan : run = t := Option.some.inj r.scanned
    subst b t
    refine ⟨headers.toFields,(places.startup.getD (0,0)).1,?_⟩
    change places.startup = _
    kernel_rfl

theorem owes : OutputOwes (disabled calls) meaning := by
  intro stage _ _ _ _ p extra kept x t l b f r made _ read
  obtain ⟨rfl,grown,_⟩ := r.chose.knows
  have scan : run = t := Option.some.inj r.scanned
  have eq := Option.some.inj (made.symm.trans (written t l))
  rw [eq,← scan] at read
  subst t
  change File.open file places.startup = .ok f at read
  have same : f = opened := Except.ok.inj (read.symm.trans (by rw [file_is]; exact opens_own))
  subst f
  change Delivers stage ⟨p.grown extra,places,opened⟩
  rw [grown,case_is]
  exact fun condition mem _ => all_right condition mem

/-- The static image contains the resolved displacement, even after finish. -/
theorem replay :
    LinkRoutes.Stage.link (disabled calls) files args = some file ∧ Shows program file ∧
    Relr.Elf.number file 16 2 = 2 ∧ Relr.Elf.number file 4099 4 = 1 ∧ ¬ Excused program := by
  obtain ⟨result,right⟩ := link staticWrite owes rfl ready (written _ _)
  exact ⟨result,right,by decide_cbv,by decide_cbv,bfd.2.2⟩

/-- The very same opened file cannot deliver layout with no section addresses. -/
theorem missingBases :
    ¬ Delivers .layout { case with places := { places with base := {} } } := by
  let bad : Case := { case with places := { places with base := {} } }
  intro delivers
  have ok := delivers ("entry point",bad.enters)
    (by exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl
  have fails : bad.enters = false := by
    have entry : bad.link.source.index[bad.options.entry.getD "_start"]? = some 0 := by
      unfold bad
      decide_cbv
    have loc : bad.place 0 = .inside 0 1 0 := by unfold bad; kernel_rfl
    simp [Case.enters,entry,loc,Case.begins,Case.home,show bad.places.base = {} from rfl]
  exact Bool.noConfusion (fails.symm.trans ok)

/-- A truncated output cannot be substituted for the opened image. -/
theorem truncated : File.open (file.extract 0 32) places.startup ≠ .ok opened := by
  intro h
  have sizes := congrArg ByteArray.size (File.open_bytes h)
  change file.size = (file.extract 0 32).size at sizes
  exact (by decide_cbv : file.size ≠ (file.extract 0 32).size) sizes

evaluated parsed : LinkObjects.ResultOf LinkFinish.Image := LinkFinish.Image.read file

theorem noDescriptor : ∃ x, LinkFinish.Image.read file = .ok x ∧ x.identity = none := by
  rw [parsed_is]
  exact ⟨_,rfl,rfl⟩

/-- Enabling a payload on this image without a build-ID descriptor fails. -/
theorem requested : DriverIdentifyCall.call (some ⟨#[1]⟩) file = none := by
  unfold DriverIdentifyCall.call
  obtain ⟨x,read,missing⟩ := noDescriptor
  simp only [read,Except.toOption,Option.bind_eq_bind,Option.bind_some,missing,Option.bind_none]

#print axioms headers
#print axioms written
#print axioms ready
#print axioms staticWrite
#print axioms owes
#print axioms requested
#print axioms replay
#print axioms missingBases
#print axioms truncated
end
end DriverStaticOpenFinish.Example
