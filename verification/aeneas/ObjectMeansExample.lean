import ObjectMeans
import ReadsCheck
import MalformedCheck
import DriverPositiveExample

/-! Two real objects for which `ObjectMeans` says something. The first is as small as such an object can be, and GNU as made the second. -/
open Aeneas Aeneas.Std
namespace BaldStage.ObjectMeansExample
open bald_output_apply_types LinkReference LinkReference.Equivalence
open Relr.Elf.Objects (readInfoAs FileInfo)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- No type of another crate matters for what an object says. -/
structure World where

instance : Foreign World := ⟨Slice U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Result.ok⟩

/-- Any hash and any choice of shards will do. -/
def look : Lookup := ⟨fun n => n.foldl (fun h c => (h*31+c) % 2^64) 0,fun n => n.length % 16⟩

macro "nothing" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact Array.repeat _ 0#u32 | exact "" | exact id | constructor!)

def raw (b : ByteArray) : List U8 := b.data.toList.map fun x => ⟨x.toBitVec⟩

theorem raw_length (b : ByteArray) : (raw b).length = b.size := by simp only [raw,List.length_map,Array.length_toList]; rfl

/-- An object of at most 1000 bytes, as Bald keeps it. All fields that no proof about reading speaks of are empty. -/
def parsed (b : ByteArray) (small : b.size ≤ 1000) (headers : List bald_elf_abi.Shdr) (symbols : List bald_elf_abi.Sym) (strings titles : List U8)
    (metas : List bald_input_facts.member.GsymMeta) (groups : List bald_input_types.ComdatGroup) (order : List bald_input_types.ComdatGroupId)
    (offsets : Array U32 17#usize) (rows : Nat → List bald_elf_abi.Rela)
    (few : headers.length ≤ 20 ∧ symbols.length ≤ 20 ∧ strings.length ≤ 200 ∧ titles.length ≤ 200 ∧ metas.length ≤ 20 ∧ groups.length ≤ 20 ∧
      order.length ≤ 20 := by decide) : Parsed World :=
  ⟨{ (by nothing : bald_input_types.ObjectFile (σ := World)) with
      data := .from (raw b) (by rw [raw_length]; scalar_tac)
      sections := .from headers (by scalar_tac), symbols := .from symbols (by scalar_tac)
      strtab := .from strings (by scalar_tac), shstrtab := .from titles (by scalar_tac)
      gsym_meta := .from metas (by scalar_tac), comdat_groups := .from groups (by scalar_tac)
      comdat_order := .from order (by scalar_tac), comdat_offsets := offsets, first_global := 1#usize },rows⟩

theorem parsed_bytes (b small headers symbols strings titles metas groups order offsets rows few) :
    bytesOf (parsed b small headers symbols strings titles metas groups order offsets rows few).file.data = b := by
  have same : (raw b).map (fun x => x.val.toUInt8) = b.data.toList := by
    simp only [raw,List.map_map]
    exact (List.map_congr_left fun x _ => by show UInt8.ofNat x.toBitVec.toNat = x; simp).trans (List.map_id _)
  simp only [bytesOf,parsed,Slice.from_val]
  rw [same]

deriving instance DecidableEq for Relr.Elf.Objects.Section, Relr.Elf.Objects.Symbol, FileInfo

theorem found {b : ByteArray} {f : FileInfo} (ok : (match readInfoAs 8 1 b with | .ok g => decide (g = f) | .error _ => false) = true) :
    readInfoAs 8 1 b = .ok f := by
  split at ok
  · rename_i h; rw [h,of_decide_eq_true ok]
  · cases ok

/-! ## A function in a COMDAT group, with a call: `.section .text.f,"axG",@progbits,f,comdat; .weak f; .hidden f; f: call g` -/

namespace Grouped
def headers : List bald_elf_abi.Shdr :=
    [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
     ⟨5#u32,17#u32,0#u64,0#u64,448#u64,12#u64,4#u32,1#u32,4#u64,4#u64⟩,
     ⟨12#u32,1#u32,518#u64,0#u64,460#u64,5#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨20#u32,4#u32,576#u64,0#u64,472#u64,24#u64,4#u32,2#u32,8#u64,24#u64⟩,
     ⟨26#u32,2#u32,0#u64,0#u64,496#u64,72#u64,5#u32,1#u32,8#u64,24#u64⟩,
     ⟨34#u32,3#u32,0#u64,0#u64,568#u64,42#u64,0#u32,0#u32,1#u64,0#u64⟩]
def symbols : List bald_elf_abi.Sym :=
    [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩, ⟨1#u32,32#u8,2#u8,2#u16,0#u64,0#u64⟩, ⟨3#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]
def strings : List U8 := [0#u8,102#u8,0#u8,103#u8,0#u8,46#u8,103#u8,114#u8,111#u8,117#u8,112#u8,0#u8,46#u8,116#u8,101#u8,120#u8,116#u8,46#u8,102#u8,0#u8,46#u8,114#u8,
  101#u8,108#u8,97#u8,0#u8,46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8,0#u8,46#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8,0#u8]
def titles : List U8 := [0#u8,102#u8,0#u8,103#u8,0#u8,46#u8,103#u8,114#u8,111#u8,117#u8,112#u8,0#u8,46#u8,116#u8,101#u8,120#u8,116#u8,46#u8,102#u8,0#u8,46#u8,114#u8,
  101#u8,108#u8,97#u8,0#u8,46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8,0#u8,46#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8,0#u8]
def metas : List bald_input_facts.member.GsymMeta := [⟨1#u32,0#u32,1#u64,102#u64⟩,⟨1#u32,0#u32,1#u64,103#u64⟩]
/-- The tables of the file. -/
def info : FileInfo where
  sections := #[⟨0,0,0,0,0,0,0,0⟩,⟨1,17,0,448,12,4,1,4⟩,⟨2,1,518,460,5,0,0,0⟩,⟨3,4,576,472,24,4,2,24⟩,⟨4,2,0,496,72,5,1,24⟩,⟨5,3,0,568,42,0,0,0⟩]
  table := 4
  symbols := #[⟨[],0,0,0,0,0⟩,⟨[102],2,32,2,0,0⟩,⟨[103],0,16,0,0,0⟩]
def rows : Nat → List bald_elf_abi.Rela
  | 2 => [⟨1#u64,8589934596#u64,⟨BitVec.ofInt 64 (-4)⟩⟩]
  | _ => []
def file : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,64,0,
  0,0,0,0,64,0,6,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,1,0,0,0,0,0,0,12,0,0,0,0,0,0,
  0,4,0,0,0,1,0,0,0,4,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,12,0,0,0,1,0,0,0,6,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,204,1,0,0,0,0,0,
  0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,4,0,0,0,64,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  216,1,0,0,0,0,0,0,24,0,0,0,0,0,0,0,4,0,0,0,2,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,26,0,0,0,2,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,240,1,0,0,0,0,0,0,72,0,0,0,0,0,0,0,5,0,0,0,1,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,34,0,0,0,3,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,2,0,0,0,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,1,0,0,0,2,0,0,0,3,0,0,0,232,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,4,0,0,0,2,0,0,0,252,255,255,255,255,255,255,255,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,32,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,16,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,0,103,0,46,103,114,111,117,112,0,46,116,101,120,116,46,102,0,46,114,101,108,97,
  0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0]⟩

def groups : List bald_input_types.ComdatGroup := [⟨102#u64,.from [2#u32,3#u32] (by scalar_tac),1#u32,1#u8,true⟩]
def offsets : Array U32 17#usize := Array.make 17#usize [0#u32,0#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32,1#u32]

theorem info_read : readInfoAs 8 1 file = .ok info := found (by decide +kernel)
theorem small : file.size ≤ 1000 := by decide +kernel

/-- What Bald's parser makes of it. -/
def view : Parsed World := parsed file small headers symbols strings titles metas groups [0#u32] offsets rows

/-- The kernel cannot compute where a hash table keeps an entry, so take the tables from the list. -/
theorem listed (f : Relr.Elf.Objects.FileInfo) (i : Nat) :
    (SystemLink.relocTables f).getD i #[] = (f.sections.toList.filter fun t => t.relocations && t.info == i).toArray :=
  Array.ext' (Short.tables_same i)

def kept (b : ByteArray) : Bool := (SystemLink.ObjectFile.read "g.o" b).toOption.any (fun o => o.machine == .x86 && o.comdats.length == 1 &&
    (o.sections[2]?.any fun c => c.alloc && c.relocs == #[⟨1,4,2,-4,none,none⟩]))

theorem read : kept file = true := by
  conv =>
    enter [1, 0]
    delta kept SystemLink.ObjectFile.read SystemLink.ObjectFile.decode SystemLink.readSection
    simp only [listed]
  decide +kernel

/-- **Both read the same function, call and group.** -/
theorem grouped_means : ∃ o, SystemLink.ObjectFile.read "g.o" file = .ok o ∧ SameObject look view o ∧ o.comdats.length = 1 := by
  have h := read
  unfold kept at h
  cases e : SystemLink.ObjectFile.read "g.o" file with
  | error _ => rw [e] at h; cases h
  | ok o =>
    rw [e] at h
    simp only [Except.toOption,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨o,rfl,object_means (ReadsCheck.reads info_read (parsed_bytes ..) (by decide +kernel)) (ReadsCheck.indexed (fun _ => Nat.mod_lt _ (by decide)) (by decide +kernel))
      (MalformedCheck.clean_sound (by decide +kernel)) e h.1.1,h.1.2⟩

#print axioms grouped_means
end Grouped

/-! ## The first object of a whole link -/

namespace Chosen
open DriverPositiveExample DriverPositiveExample.PC

def headers : List bald_elf_abi.Shdr :=
    [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
     ⟨32#u32,1#u32,6#u64,0#u64,64#u64,8#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨27#u32,4#u32,64#u64,0#u64,168#u64,24#u64,5#u32,1#u32,8#u64,24#u64⟩,
     ⟨38#u32,1#u32,3#u64,0#u64,72#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨44#u32,8#u32,3#u64,0#u64,73#u64,0#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨1#u32,2#u32,0#u64,0#u64,80#u64,72#u64,6#u32,1#u32,8#u64,24#u64⟩,
     ⟨9#u32,3#u32,0#u64,0#u64,152#u64,10#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨17#u32,3#u32,0#u64,0#u64,192#u64,49#u64,0#u32,0#u32,1#u64,0#u64⟩]
def symbols : List bald_elf_abi.Sym :=
    [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩, ⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩, ⟨8#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]
def strings : List U8 := [0#u8,95#u8,115#u8,116#u8,97#u8,114#u8,116#u8,0#u8,102#u8,0#u8]
def titles : List U8 := [0#u8,46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8,0#u8,46#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8,0#u8,46#u8,115#u8,104#u8,115#u8,116#u8,
  114#u8,116#u8,97#u8,98#u8,0#u8,46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,116#u8,101#u8,120#u8,116#u8,0#u8,46#u8,100#u8,97#u8,116#u8,97#u8,0#u8,46#u8,98#u8,115#u8,115#u8,
  0#u8]
def metas : List bald_input_facts.member.GsymMeta := [⟨6#u32,0#u32,6#u64,2829526883#u64⟩,⟨1#u32,0#u32,1#u64,102#u64⟩]
/-- The tables of the file. -/
def info : FileInfo where
  sections := #[⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,64,8,0,0,0⟩,⟨2,4,64,168,24,5,1,24⟩,⟨3,1,3,72,1,0,0,0⟩,⟨4,8,3,73,0,0,0,0⟩,⟨5,2,0,80,72,6,1,24⟩,⟨6,3,0,152,10,0,0,0⟩,⟨7,3,0,192,49,
    0,0,0⟩]
  table := 5
  symbols := #[⟨[],0,0,0,0,0⟩,⟨[95, 115, 116, 97, 114, 116],1,16,0,0,0⟩,⟨[102],0,16,0,0,0⟩]
def rows : Nat → List bald_elf_abi.Rela
  | 1 => [⟨3#u64,8589934594#u64,⟨BitVec.ofInt 64 (-4)⟩⟩]
  | _ => []

theorem info_read : readInfoAs 8 1 first = .ok info := found (by decide +kernel)

/-- What Bald's parser makes of it. -/
def view : Parsed World := parsed first (by decide +kernel) headers symbols strings titles metas [] [] (Array.repeat _ 0#u32) rows

/-- **What Bald reads in an object that the command selects is what the claim reads there.** -/
theorem chosen_means : ∃ file ∈ program.link.source.files, ∃ raw f, Selected file raw f ∧ SameObject look view raw := by
  have files : program.link.source.files.toList.map (·.bytes) = [one,LinkShared.Run.two] := selected
  obtain ⟨file,mem,data⟩ : ∃ file ∈ program.link.source.files, file.bytes = first := by
    have : one ∈ program.link.source.files.toList.map (·.bytes) := by rw [files]; exact List.mem_cons_self
    obtain ⟨file,mem,eq⟩ := List.mem_map.mp this
    exact ⟨file,Array.mem_toList_iff.mp mem,eq.trans one_is⟩
  refine ⟨file,mem,selected_means asked unexcused mem (by rw [data]; decide +kernel) ?_⟩
  rw [data]
  intro g again
  cases Except.ok.inj (info_read.symm.trans again)
  exact ⟨ReadsCheck.reads info_read (parsed_bytes ..) (by decide +kernel),ReadsCheck.indexed (fun _ => Nat.mod_lt _ (by decide)) (by decide +kernel)⟩

#print axioms chosen_means
end Chosen
end BaldStage.ObjectMeansExample
