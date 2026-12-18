import Decision
import Operands
import Control_bald_elf_abi
import Control_bald_layout_placement
import DynHeadersRust

/-! Check the selected Rust record type at each size_of call. Independently
compare the offset_of constants in the two compiled ABI tables with rustc's
target layouts and the sizes used in the allocation proof. -/
open Observe Aeneas.Control Aeneas.Control.Data
open Control_bald_elf_abi Control_bald_layout_placement Relr.Dynamic.Headers

namespace ElfRecords

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def sizes (small : Bool) (e p s y : Layout) : Bool :=
  e.size == ehdr small && p.size == phdr small && s.size == shdr small &&
  y.size == sym small

theorem smallSizes : sizes true layout_Ehdr32 layout_Phdr32 layout_Shdr32 layout_Sym32 =
    true := by decide +kernel
theorem wideSizes : sizes false layout_Ehdr layout_Phdr layout_Shdr layout_Sym =
    true := by decide +kernel

def offset (l : Layout) (key : String) : Option Arg := do
  return .int .usize (← l.fields.lookup key)

def compiled (small : Bool) (e p s y r : Layout) : Option (List Arg) := do
  let size := fun (i : Nat) => Arg.move ("_" ++ toString i) .usize
  let elf ← ["e_entry","e_phoff","e_shoff","e_flags","e_ehsize","e_phentsize",
    "e_phnum","e_shentsize","e_shnum","e_shstrndx"].mapM (offset e)
  let prog ← ["p_offset","p_vaddr","p_filesz","p_memsz"].mapM (offset p)
  let sec ← ["sh_flags","sh_addr","sh_offset","sh_size","sh_link","sh_info",
    "sh_addralign","sh_entsize"].mapM (offset s)
  let symbol ← ["st_value","st_size","st_info","st_other","st_shndx"].mapM (offset y)
  let rel ← if small then pure (size 6) else offset r "r_addend"
  return [.int .usize (if small then 4 else 8), size 1] ++ elf ++
    [size 2] ++ prog ++ [size 3] ++ sec ++ [size 4] ++ symbol ++
    [size 5, rel, size (if small then 7 else 6)]

def records (p : Program) (d : Table) (ls : List Layout)
    (fields : Option (List Arg)) : Bool :=
  fields.isSome && fieldArgs d ls.length "_0" "bald_elf_abi::layout::Layout" == fields &&
  ls.zipIdx.all fun (l,i) =>
    site p i s!"_{i+1} ← core::mem::size_of<{l.name}>()" &&
    at? d i ("_" ++ toString (i+1)) == some (.call "core::mem::size_of" [])

def table32 (e : Layout) := records fn_elf32 data_fn_elf32
  [e,layout_Phdr32,layout_Shdr32,layout_Sym32,layout_Dyn32,layout_Rel32,layout_Rela32]
  (compiled true e layout_Phdr32 layout_Shdr32 layout_Sym32 layout_Rela32)

def table64 := records fn_elf64 data_fn_elf64
  [layout_Ehdr,layout_Phdr,layout_Shdr,layout_Sym,layout_Dyn,layout_Rela]
  (compiled false layout_Ehdr layout_Phdr layout_Shdr layout_Sym layout_Rela)

def width (t : Table) (small wide : Rhs) := writes t [
  (0,"_2",.call "bald_elf_types::{bald_elf_types::Arch}::is_32bit" [.move "_3" .other]),
  (2,"_0",small),(3,"_0",wide)]

def sizeOf (n : Nat) := Rhs.use (.int .u64 n)

def widths := width data_fn_classFor
    (.construct "bald_elf_abi::layout::ElfClass" (some 0) [])
    (.construct "bald_elf_abi::layout::ElfClass" (some 1) []) &&
  width data_fn_phdr (sizeOf (phdr true))
    (.use (.read "bald_layout_placement::PHDR_SIZE" .u64)) &&
  writes data_fn_phdrBytes [(0,"_0",sizeOf (phdr false))] &&
  width data_fn_shdr (sizeOf (shdr true))
    (.use (.read "bald_layout_placement::SHDR_SIZE" .u64)) &&
  writes data_fn_shdrBytes [(0,"_0",sizeOf (shdr false))] &&
  width data_fn_sym (sizeOf (sym true)) (sizeOf (sym false))

def header (t : Table) := writes t [
  (1,"_3",.use (.read "bald_elf_abi::layout::ELF32" .other)),
  (1,"_2",.use (.copy "_3.ehdr_size" .usize)),
  (1,"_0",.cast .u64 (.move "_2" .usize)),
  (2,"_5",.use (.read "bald_elf_abi::layout::ELF64" .other)),
  (2,"_4",.use (.copy "_5.ehdr_size" .usize)),
  (2,"_0",.cast .u64 (.move "_4" .usize))]

def verify : IO Unit := do
  unless table32 layout_Ehdr32 && table64 && widths && header data_fn_headerSize &&
      site fn_ehdr 0 "elf_class(move _3)" && site fn_ehdr 1 "header_size(move _2)" do
    throw (IO.userError s!"ABI tables or widths changed {table32 layout_Ehdr32} {table64} {widths}")
  for p in [fn_classFor,fn_phdr,fn_shdr,fn_sym] do
    decisions "record class" p 1 (fun b => [(1,Observe.bit (b 0))]) (· 0)
      [(2,"_0 =",true),(3,"_0 =",false)] {} [1]
  decisions "ELF header size" fn_headerSize 1
    (fun b => [(0,arm (b 0) "Elf32" "Elf64")]) (· 0)
    [(1,"::ELF32",true),(2,"::ELF64",false)]
  rejectExchange fn_headerSize 0 "Elf32" "Elf64" [[true]]
    [(1,"::ELF32",true),(2,"::ELF64",false)] {choices := [[(0,"Elf32")]]}
  rejectChanges data_fn_headerSize header [
    (1,"_3",.use (.read "bald_elf_abi::layout::ELF64" .other))]
  let wider := {layout_Ehdr32 with size := 56}
  let moved := {layout_Ehdr32 with fields := ("e_phoff",32) :: layout_Ehdr32.fields}
  if sizes true wider layout_Phdr32 layout_Shdr32 layout_Sym32 || table32 moved then
    throw (IO.userError "missed ELF32 size or field change")

end ElfRecords

def main : IO Unit := do
  ElfRecords.verify
  IO.println "Checked the ELF32 and ELF64 layout tables against 13 rustc record layouts."
