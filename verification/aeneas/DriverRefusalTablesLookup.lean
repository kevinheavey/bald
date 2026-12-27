import DriverRefusalTablesEager
import DriverRefusalRowsBytes
import DriverReadJoin

/-! Read the eager table even for non-allocatable sections. Only caller
section one can be the targetIndex of a table in these two ELF directories. -/
open Aeneas Aeneas.Std Result bald_input_parse LinkBytes
namespace LinkReference.Equivalence.DriverRefusalTables
open DriverGnuDomain.MissingPair DriverRefusalRows DriverReadJoin
open Relr.Elf.Objects (FileInfo readInfoAs)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def destinations (k : Nat) (f : FileInfo) : Bool :=
  f.sections.toList.all fun s =>
    if s.kind == 4 || s.kind == 1073741844 || s.kind == 9 then k == 0 && s.info == 1 else true

theorem callerOnly : destinations 0 caller = true := by decide
theorem providerNone : destinations 1 LinkShared.info₂ = true := by
  have h : (readInfoAs 8 1 LinkShared.second).toOption.map (destinations 1) = some true := by kernel_rfl
  rw [LinkShared.read₂.1] at h
  exact Option.some.inj h

variable {ρ α : Type} [Foreign ρ] [Calls ρ] [SharedTypes.Foreign α]
  {u : BaldStage.Parsed α} {raw : bald_input_types.ObjectFile (σ := ρ)}
  {r : Reader ρ α} {k : Nat} {f : FileInfo} {b : ByteArray}

omit [Calls ρ] in
theorem targetIndex (read : BaldStage.Reads u b f) (carry : Carried raw u.file)
    (sole : destinations k f = true) (x) (mem : x ∈ raw.sections.val) (is : IsTable x) :
    k = 0 ∧ x.sh_info.val = 1 := by
  obtain ⟨n,atX⟩ := List.mem_iff_getElem?.mp mem
  have atU : u.file.sections.val[n]? = some (shdr x) := by
    rw [carry.sections,List.getElem?_map,atX];rfl
  obtain ⟨len,get⟩ := List.forall₂_iff_get.mp read.sections
  obtain ⟨lt,hx⟩ := List.getElem?_eq_some_iff.mp atU
  have lt' := len ▸ lt
  have same := get n lt lt'
  simp only [List.get_eq_getElem,hx] at same
  have row := List.all_eq_true.mp sole _ (List.getElem_mem lt')
  have kind : x.sh_type.val = _ := same.kind
  have info : x.sh_info.val = _ := same.info
  simp only [← kind,← info,Bool.or_eq_true,beq_iff_eq] at row
  unfold IsTable at is
  simp only [or_assoc,is,ite_true,Bool.and_eq_true,beq_iff_eq] at row
  exact row

omit [Calls ρ] in
theorem eager (read : BaldStage.Reads u b f) (carry : Carried raw u.file)
    (sole : destinations k f = true) (left : k = 0 → b = first) : Eager raw.sections := by
  intro x mem is y found
  obtain ⟨zero,one⟩ := targetIndex read carry sole x mem is
  cases left zero
  cases Except.ok.inj (read.read.symm.trans caller_read)
  rw [one] at found
  obtain ⟨s,atS,kind⟩ := textAt read
  rw [carry.sections,List.getElem?_map,found,Option.map_some] at atS
  cases Option.some.inj atS
  have flags : y.sh_flags = 6#u64 := UScalar.eq_of_val_eq kind.flags
  rw [Loaded,flags];decide

theorem emptyLookup (laws : Contracts r) {path : String}
    (good : Eligible path b f) (given : Delivered r k path b f u) (sole : destinations k f = true)
    (left : k = 0 → b = first) :
    ∃ raw, u = DriverProductionRoot.Bald.stamp r.origin k (DriverProductionCarry.materialize r.views raw) ∧
      raw.storage.lld_input_validation = ok false ∧
      ∀ i : Std.Usize, i.val < u.file.sections.val.length → (k ≠ 0 ∨ i.val ≠ 1) →
        raw.relas_for i = ok (.Ok (.Full (Array.to_slice (Std.Array.empty bald_elf_abi.Rela)))) := by
  obtain ⟨read,short,d,a,data,_,run,_,_,stamp,carry,_⟩ := given
  have valid : r.storage.lld_input_validation = ok false := by
    rw [DriverProductionParse.validation,laws.gnu]
  have disk : readInfoAs 8 1 (bytes d.val) = .ok f := by rw [data,read.read]
  obtain ⟨_,_,_,o,⟨parsed,relocs,isRelas,isLazy⟩,_⟩ := object_run laws.layouts (by rfl) run disk
  have few : a.sections.val.length < 2^32 := by
    rw [← o.repaired.length_eq,(rows_agree o.headers (LinkObjects.tables disk)).1]
    exact (LinkObjects.tables disk).2.1
  obtain ⟨q,_,sections,_,tables,_,all⟩ := reader_ok valid few (fun none_ j y at_ is => by
    have := o.seen.rows none_ j y (List.getElem?_eq_some_iff.mp at_).1 at_
    unfold IsTable at is
    omega) relocs
  have nil_ : a.lazy_relas.val = [] := by rw [isLazy]; exact eager_read valid (eager read carry sole left) relocs
  obtain ⟨_,eq,_,_,storage,_⟩ := DriverProductionParse.present laws.layouts
    rfl rfl disk (by rw [data]; exact (Bool.and_eq_true_iff.mp good.2.2.1).2)
    (by rw [data];exact DriverProductionParse.unmarked good.2.2.2) run
  cases Option.some.inj eq
  refine ⟨a,stamp,by rw [storage,valid],?_⟩
  intro i lt away
  rw [carry.sections,List.length_map] at lt
  obtain ⟨t,get⟩ := all i lt
  have empty : t = .Full (Array.to_slice (Std.Array.empty bald_elf_abi.Rela)) := by
    rcases tables i (by rw [sections];exact lt) t get with h | ⟨j,x,atX,is,info,_⟩
    · exact h.1
    rw [sections] at atX
    obtain ⟨zero,one⟩ := targetIndex read carry sole x (List.mem_of_getElem? atX) is
    omega
  rw [← isRelas,empty] at get
  simp [bald_input_types.ObjectFile.relas_for,bald_input_types.ObjectFile.lazy_relas_for,
    core.slice.Slice.is_empty,nil_,get]

#print axioms targetIndex
#print axioms eager
#print axioms emptyLookup
end LinkReference.Equivalence.DriverRefusalTables
