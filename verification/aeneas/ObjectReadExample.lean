import ScanReads
import ScanHeardWitness
import Evaluate
open Aeneas Aeneas.Std Result BaldStage bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan
/-! An object file of 320 bytes that names `__tls_get_addr`, as both sides read it. -/
namespace ObjectReadExample
open Relr.Elf
open Relr.Elf.Objects (readInfoAs)
set_option maxRecDepth 100000

def stored : List Nat := [127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,64,0,
  0,0,0,0,64,0,3,0,2,0,0,95,95,116,108,115,95,103,101,116,95,97,100,100,114,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,1,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  80,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,2,0,0,0,1,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

def data : Slice Std.U8 := .from (stored.map fun n => ⟨BitVec.ofNat 8 n⟩) (by rw [List.length_map]; exact Nat.le_trans (by decide +kernel : stored.length ≤ 1024) (by scalar_tac))

def info : Relr.Elf.Objects.FileInfo where
  sections := #[⟨0,0,0,0,0,0,0,0⟩,⟨1,2,0,80,48,2,1,24⟩,⟨2,3,0,64,16,0,0,0⟩]
  table := 1
  symbols := #[⟨[],0,0,0,0,0⟩,⟨LinkReference.TlsLower.resolver,0,16,0,0,0⟩]

open ScanHeardWitness (Toy some_)

def names : Slice Std.U8 := .from [0#u8,95#u8,95#u8,116#u8,108#u8,115#u8,95#u8,103#u8,101#u8,116#u8,95#u8,97#u8,100#u8,100#u8,114#u8,0#u8] (by simp; scalar_tac)

/-- The object as Bald's parser holds it. -/
def object : bald_input_types.ObjectFile (σ := Toy) := by
  constructor
  case data => exact data
  case sections => exact some_ [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,⟨0#u32,2#u32,0#u64,0#u64,80#u64,48#u64,2#u32,1#u32,8#u64,24#u64⟩,
    ⟨0#u32,3#u32,0#u64,0#u64,64#u64,16#u64,0#u32,0#u32,1#u64,0#u64⟩]
  case symbols => exact some_ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]
  case strtab => exact names
  case shstrtab => exact names
  case first_global => exact 1#usize
  case relas => exact ⟨some_ [],some_ [],false,Slice.new _⟩
  all_goals nothing

def parsed : Parsed Toy := ⟨object,fun _ => []⟩

deriving instance DecidableEq for Relr.Elf.Objects.Section
deriving instance DecidableEq for Relr.Elf.Objects.Symbol
deriving instance DecidableEq for Relr.Elf.Objects.FileInfo

theorem read : readInfoAs 8 1 bytes = .ok info := by
  have : (match readInfoAs 8 1 bytes with | .ok f => decide (f = info) | .error _ => false) = true := by decide +kernel
  split at this
  · rename_i f is
    rw [is,of_decide_eq_true this]
  · cases this

open Evaluate in
run_def zero : bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx object 0#usize
open Evaluate in
run_def one : bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx object 1#usize

theorem tables : ReadsTables parsed bytes info where
  read := read
  bytes := by
    have is : data.val = stored.map fun n => ⟨BitVec.ofNat 8 n⟩ := Slice.from_val _ _
    change ByteArray.mk (data.val.map fun x => x.val.toUInt8).toArray = _
    rw [is,List.map_map]
    decide +kernel
  sections := by
    refine .cons ?_ (.cons ?_ (.cons ?_ .nil)) <;> constructor <;> decide +kernel
  headers i h at_ := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by
      have : i < 3 := (List.getElem?_eq_some_iff.mp at_).choose
      omega
    have named : Relr.Elf.Objects.sectionNames bytes = 2 := by decide +kernel
    have empty (k : Nat) (lt : k < 3) (t) (is : t = (⟨2,3,0,64,16,0,0,0⟩ : Relr.Elf.Objects.Section)) (n) (h : Relr.Elf.Objects.nameAt bytes t (number bytes (number bytes 40 8 + 64*k) 4) = .ok n) : n = [] := by
      subst is
      have all : ∀ k < 3, (match Relr.Elf.Objects.nameAt bytes ⟨2,3,0,64,16,0,0,0⟩ (number bytes (number bytes 40 8 + 64*k) 4) with | .ok n => decide (n = []) | .error _ => true) = true := by decide +kernel
      have := all k lt
      rw [h] at this
      exact of_decide_eq_true this
    rcases this with rfl | rfl | rfl <;> cases at_ <;> refine ⟨?_,fun t ht _ n hn => ?_⟩
    all_goals first
      | (rintro a rfl _; decide +kernel)
      | (rw [named] at ht
         cases ht
         rw [empty _ (by decide) _ rfl _ hn]
         decide +kernel)
  symbols := by
    refine ⟨rfl,fun i x s a b => ?_⟩
    have : i = 0 ∨ i = 1 := by
      have : i < 2 := (List.getElem?_eq_some_iff.mp a).choose
      omega
    rcases this with rfl | rfl <;> cases a <;> cases b
    · exact ⟨by decide +kernel,⟨0#usize,_,rfl,zero_run,by decide +kernel⟩,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨by decide +kernel,⟨1#usize,_,rfl,one_run,by decide +kernel⟩,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  globals _ i s at_ := by
    have : i = 0 ∨ i = 1 := by
      have : i < 2 := (Array.getElem?_eq_some_iff.mp at_).choose
      omega
    rcases this with rfl | rfl <;> cases at_ <;> decide +kernel

/-- **The scan finds the name of symbol 1**, which the reference has read. -/
theorem names_resolver : Scan.Static.Resolver object 1 := Scan.Reads.resolver_read tables (n := 1) (s := ⟨LinkReference.TlsLower.resolver,0,16,0,0,0⟩) rfl rfl

#print axioms names_resolver
end ObjectReadExample
