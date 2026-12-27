import DriverProductionParse
import DriverProductionCarry
import DriverProductionMaterialize
import DriverProductionRootBald
import DriverProductionRootGNU

/-! Expand a direct GNU operand through the keyless Probe call. Its disk
bytes determine the slice. The same returned object supplies the output
tables and the rows beside them, before and after stamping its origin. -/
open Aeneas Aeneas.Std Result LinkBytes ParseReturns bald_input_parse
namespace LinkReference.Equivalence.DriverReadJoin
open DriverProductionRoot DriverProductionRoot.Bald
open Relr.Elf.Objects (readInfoAs FileInfo)
open DriverProductionCarry (Views materialize)
open DriverProductionMaterialize (direct? probe)

structure Reader (σ τ : Type) [Foreign σ] [bald_output_apply_types.Foreign τ] where
  par : bald_par.Par
  storage : bald_input_storage.LinkStorage (σ := σ)
  cache : bald_input_cache_state.CacheRecorder (σ := σ)
  views : Views σ τ
  origin : Nat → bald_output_apply_types.bald_input_origin.Origin → bald_output_apply_types.bald_input_origin.Origin

variable {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ] (r : Reader σ τ)

def options : ParseOptions (σ := σ) :=
  { lld := false, cache := r.cache, lto := .Probe, cache_key := none, prehashed_globals := none }

def input (b : ByteArray) (fits : b.size ≤ Std.Usize.max) : Slice Std.U8 :=
  .from (b.data.toList.map fun x => ⟨x.toBitVec⟩) (by simpa using fits)

theorem input_eq (d : Slice Std.U8) (fits : (bytes d.val).size ≤ Std.Usize.max) :
    input (bytes d.val) fits = d := by
  apply Slice.ext
  simp [input,bytes,List.map_map,Function.comp_def,raw]

variable [Calls σ]

/-- Outside the string and slice bounds there is no direct projection.
Errors, bitcode and a declined LTO probe also have no direct object. -/
def parse (path : String) (b : ByteArray) : Option (BaldStage.Parsed τ) :=
  if short : path.toByteArray.size ≤ Std.U32.max then
    if fits : b.size ≤ Std.Usize.max then
      direct? (probe r.par r.storage (options r) (toStr path short) (input b fits)) (materialize r.views)
    else none
  else none

abbrev Command := Invocation → CoreLink.Files → List String → Option (BaldStage.Settings × List String)

def source (cmd : Command) : DriverProductionRoot.Bald.Source τ where
  command := cmd DriverGnuDomain.inv
  parse _ _ := parse r
  origin := r.origin

/-- These conditions concern the bytes and the reference reader only. -/
def Eligible (path : String) (b : ByteArray) (f : FileInfo) : Prop :=
  path.toByteArray.size ≤ Std.U32.max ∧ readInfoAs 8 1 b = .ok f ∧
  DriverProductionParse.ordinary b f = true ∧ ¬Malformed b f

structure Contracts : Prop where
  wide : System.Platform.numBits = 64
  gnu : r.storage.parse.lld.1 = false
  layouts : Layouts σ
  relas : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf
  ids : Ids σ
  blames : Blames σ

/-- Witness the particular execution that supplied this occurrence. The
row equality is positional, including repeated rows and empty tables. -/
def Delivered (n : Nat) (path : String) (b : ByteArray) (f : FileInfo) (u : BaldStage.Parsed τ) : Prop :=
  BaldStage.Reads u b f ∧ ∃ (short : path.toByteArray.size ≤ Std.U32.max) (d : Slice Std.U8) (a : _),
    bytes d.val = b ∧ bald_input_scan.is_bitcode d = ok false ∧
    object_file r.par r.storage (toStr path short) d (options r) = ok (.Ok (some a)) ∧
    a.cache_record = none ∧ a.data = d ∧
    u = stamp r.origin n (materialize r.views a) ∧ Carried a u.file ∧ Beside a u.rows ∧
    ∀ (i : Std.Usize) x, a.sections.val[i.val]? = some x → Loaded x →
      ∃ t, bald_input_types.ObjectFile.relas_for a i = ok (.Ok t) ∧
        bald_input_relocations.RelaTables.get a.relas i = ok t ∧
        u.rows i.val = (DriverProductionCarry.entries t).map rela ∧
        ∀ k : Std.Usize, bald_output_apply_types.bald_reloc_records.Relocations.get
          (DriverProductionCarry.table t) k = ok (u.rows i.val)[k.val]?

variable [Quiet σ] [QuietTables σ] [QuietClasses σ]

theorem direct (laws : Contracts r) (n : Nat) {path b f} (good : Eligible path b f) :
    ∃ u, parse r path b = some u ∧ Delivered r n path b f (stamp r.origin n u) := by
  obtain ⟨short,read,eligible,sound⟩ := good
  obtain ⟨d,a,eq,bit,run,empty,data,agree⟩ := DriverProductionParse.direct laws.wide laws.layouts
    laws.relas laws.ids laws.blames r.par r.storage r.cache path short b laws.gnu read eligible sound
  subst b
  have validation : r.storage.lld_input_validation = ok false := by
    rw [DriverProductionParse.validation,laws.gnu]
  have fits : (bytes d.val).size ≤ Std.Usize.max := by rw [bytes_size]; exact d.property
  have call : parse r path (bytes d.val) = some (materialize r.views a) := by
    rw [parse,dite_eq_left short,dite_eq_left fits,input_eq,
      DriverProductionMaterialize.probe_result _ _ _ _ _ bit validation]
    exact DriverProductionMaterialize.direct_iff.mpr ⟨a,run,rfl⟩
  have side := DriverProductionCarry.beside laws.layouts rfl validation run read
  have carried := DriverProductionCarry.carried r.views a
  have reads := agree (materialize r.views a) carried side
  refine ⟨_,call,stampReads reads _ _,short,d,a,rfl,bit,run,empty,data,rfl,?_,side,?_⟩
  · exact ⟨carried.data,carried.sections,carried.shstrtab,carried.symbols,carried.strtab,
      carried.shndx_ext,carried.first_global⟩
  · intro i x here loaded
    obtain ⟨t,found,slot,rows,get⟩ := DriverProductionCarry.loaded_rows laws.layouts rfl validation run read here loaded
    exact ⟨t,found,slot,rows,get⟩

#print axioms input_eq
#print axioms direct
end LinkReference.Equivalence.DriverReadJoin
