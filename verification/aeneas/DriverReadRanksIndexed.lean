import DriverReadRanksBatch
import DriverReadIdentity

/-! The storage lookup is shared by all occurrences. Recover its keys
from a real run and use the raw GNU size limit for every Indexed check.
This step uses the same ObjectModel instance as DriverReadIdentity. -/
open Aeneas Aeneas.Std Result LinkBytes bald_input_parse
namespace LinkReference.Equivalence.DriverReadRanks
open DriverProductionRoot DriverProductionRoot.Bald DriverGnuDomain
open Relr.Elf.Objects (readInfoAs)
open DriverProductionCarry (materialize)
open DirectInputOrder (Index)

variable {τ ρ : Type} [bald_output_apply_types.Foreign τ] [bald_input_rank.Foreign ρ]
  {c : Context Sample.World τ} {settings : LinkReference.Command.State → BaldStage.Settings}
  {i : BaldStage.Inner} {tail : LinkRoutes.Calls (Types i τ)}
  {disk : CoreLink.Files} {paths : List String} {strip : Bool}
  {xs : Groups.InputsOf ρ} {rs : List Std.U32} {us : Inputs (BaldStage.Parsed τ)}

theorem indexed (wide : System.Platform.numBits = 64)
    {rank path b u f} (out : Written c rank path b u)
    (small : b.size < 2^32) (read : readInfoAs 8 1 b = .ok f) :
    ∃ keys, KeysOf (σ := Sample.World) c.storage keys ∧ BaldStage.Indexed (lookOf keys) u b f := by
  obtain ⟨short,d,a,_,_,_,eq,_,_,validation,run,_,_,_,_,_,_,_,_,_,proj,_⟩ := out
  subst b
  have copies : DriverReadIdentity.Copies a u := by
    rw [proj]
    obtain ⟨metas,groups,order,offsets⟩ := DriverProductionCarry.metadata c.views a
    have carried := DriverProductionCarry.carried c.views a
    exact ⟨⟨carried.data,carried.sections,carried.shstrtab,carried.symbols,carried.strtab,
      carried.shndx_ext,carried.first_global⟩,metas,groups,
      congrArg (·.val) order,congrArg (·.val) offsets⟩
  exact DriverReadIdentity.indexed wide rfl validation rfl rfl small run copies read

theorem tabled (wide : System.Platform.numBits = 64)
    (raw : Domain disk (argv strip paths)) (done : Ordered c settings i tail disk strip paths xs rs us) :
    ∃ keys, KeysOf (σ := Sample.World) c.storage keys ∧
      BaldStage.Tabled (lookOf keys) (us.map Raw.object) (us.map Raw.bytes) := by
  obtain ⟨nonempty,_,files⟩ := Groups.limit raw
  have each (j : Index paths) :
      ∃ b f u keys, us[j.val]? = some ⟨paths.get j,b,u⟩ ∧ readInfoAs 8 1 b = .ok f ∧
        KeysOf (σ := Sample.World) c.storage keys ∧ BaldStage.Indexed (lookOf keys) u b f := by
    obtain ⟨a,r,b,u,_,_,_,_,read,here,out,_⟩ := done.each j
    obtain ⟨d,small,_,atDisk,_⟩ := (files _ (List.get_mem paths j)).openFile
    cases Option.some.inj (atDisk.symm.trans read)
    obtain ⟨_,f,_,_,good,row,_⟩ := done.batch.each j.val j.isLt
    cases Option.some.inj (here.symm.trans row)
    obtain ⟨keys,hash,ids⟩ := indexed wide out (by omega) good.2.1
    exact ⟨_,_,_,keys,here,good.2.1,hash,ids⟩
  obtain ⟨_,_,_,keys,_,_,hash,_⟩ := each ⟨0,List.length_pos_iff.mpr nonempty⟩
  refine ⟨keys,hash,?_⟩
  erw [BaldStage.Tabled,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro u mem f read
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
  have bound := (List.getElem?_eq_some_iff.mp at_).1
  have h : j < paths.length := by rw [← done.batch.names,List.length_map]; exact bound
  obtain ⟨_,_,_,_,row,read',hash',ids⟩ := each ⟨j,h⟩
  cases Option.some.inj (row.symm.trans at_)
  cases Except.ok.inj (read'.symm.trans read)
  obtain ⟨_,_,a,b,d⟩ := hash
  obtain ⟨_,_,a',b',d'⟩ := hash'
  cases ParseRun.same (a.symm.trans a')
  cases ParseRun.same (b.symm.trans b')
  cases ParseRun.same (d.symm.trans d')
  exact ids

#print axioms indexed
#print axioms tabled
end LinkReference.Equivalence.DriverReadRanks
