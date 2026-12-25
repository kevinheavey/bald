import BaldStages
import ReadsCheck
import LinkShared

/-! Bald's view of the two objects of `LinkShared`, and that it is the one of the reference. -/
open Aeneas Aeneas.Std Result
namespace SharedObjects
open bald_output_apply_types BaldStage LinkShared
set_option maxRecDepth 100000

instance : Foreign Unit := ⟨Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,ok⟩

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact Array.repeat _ 0#u32 | exact "" | exact id | constructor!)

def slice (xs : List Std.U8) (few : xs.length ≤ 1000) : Slice Std.U8 := .from xs (by scalar_tac)
def raw (b : ByteArray) : List Std.U8 := b.data.toList.map fun x => ⟨x.toBitVec⟩

theorem sizes : first.size = 568 ∧ second.size = 536 := by decide +kernel
theorem raw_length (b : ByteArray) : (raw b).length = b.size := by simp only [raw,List.length_map,Array.length_toList]; rfl

/-- An object without relocations. -/
def object (b : ByteArray) (small : b.size ≤ 1000) (secs : List bald_elf_abi.Shdr) (names : List Std.U8) (syms : List bald_elf_abi.Sym)
    (few : secs.length ≤ 6 ∧ names.length ≤ 50 ∧ syms.length ≤ 3 := by decide) : Parsed Unit :=
  ⟨{ (by blank : bald_input_types.ObjectFile (σ := Unit)) with
      data := slice (raw b) (raw_length b ▸ small)
      sections := .from secs (by scalar_tac)
      strtab := slice names (by omega), shstrtab := slice names (by omega)
      symbols := .from syms (by scalar_tac), first_global := 1#usize },fun _ => []⟩

def null : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩

def headers_one : List bald_elf_abi.Shdr :=
    [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
     ⟨10#u32,1#u32,6#u64,0#u64,520#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨16#u32,1#u32,3#u64,0#u64,521#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨22#u32,8#u32,3#u64,0#u64,522#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨27#u32,2#u32,0#u64,0#u64,448#u64,72#u64,5#u32,1#u32,8#u64,24#u64⟩,
     ⟨35#u32,3#u32,0#u64,0#u64,522#u64,43#u64,0#u32,0#u32,1#u64,0#u64⟩]
def names_one : List Std.U8 := [0#u8,95#u8,115#u8,116#u8,97#u8,114#u8,116#u8,0#u8,99#u8,0#u8,46#u8,116#u8,101#u8,120#u8,116#u8,0#u8,46#u8,100#u8,97#u8,116#u8,97#u8,0#u8,46#u8,98#u8,115#u8,115#u8,0#u8,46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8,0#u8,46#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8,0#u8]
def symbols_one : List bald_elf_abi.Sym := [null,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩,⟨8#u32,17#u8,0#u8,65522#u16,8#u64,8#u64⟩]
/-- `first`, as Bald reads it. -/
def one : Parsed Unit := object LinkShared.first (by rw [sizes.1]; decide) headers_one names_one symbols_one

def headers_two : List bald_elf_abi.Shdr :=
    [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
     ⟨3#u32,1#u32,6#u64,0#u64,496#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨9#u32,1#u32,3#u64,0#u64,497#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨15#u32,8#u32,3#u64,0#u64,498#u64,0#u64,0#u32,0#u32,1#u64,0#u64⟩,
     ⟨20#u32,2#u32,0#u64,0#u64,448#u64,48#u64,5#u32,1#u32,8#u64,24#u64⟩,
     ⟨28#u32,3#u32,0#u64,0#u64,498#u64,36#u64,0#u32,0#u32,1#u64,0#u64⟩]
def names_two : List Std.U8 := [0#u8,102#u8,0#u8,46#u8,116#u8,101#u8,120#u8,116#u8,0#u8,46#u8,100#u8,97#u8,116#u8,97#u8,0#u8,46#u8,98#u8,115#u8,115#u8,0#u8,46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8,0#u8,46#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8,0#u8]
def symbols_two : List bald_elf_abi.Sym := [null,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩]
/-- `second`, as Bald reads it. -/
def two : Parsed Unit := object LinkShared.second (by rw [sizes.2]; decide) headers_two names_two symbols_two

/-- What the command `-static -o out a.o b.o` asks for. -/
def settings : Settings := ⟨LinkReserved.ascii "_start",[],[],false,false,{},[]⟩

theorem bytes_same (b : ByteArray) (small : b.size ≤ 1000) (secs names syms) (few : secs.length ≤ 6 ∧ names.length ≤ 50 ∧ syms.length ≤ 3) :
    bytesOf (object b small secs names syms few).file.data = b := by
  have same : (raw b).map (fun x => x.val.toUInt8) = b.data.toList := by
    simp only [raw,List.map_map]
    exact (List.map_congr_left fun x _ => by show UInt8.ofNat x.toBitVec.toNat = x; simp).trans (List.map_id _)
  simp only [BaldStage.bytesOf,object,slice,Slice.from_val]
  rw [same]

private theorem read_ {b : ByteArray} {u : Parsed Unit} (h : (Relr.Elf.Objects.readInfoAs 8 1 b).toOption.map (ReadsCheck.agree u b) = some true)
    (same : bytesOf u.file.data = b) (none_ : ∀ i, u.rows i = []) : ∀ f, Relr.Elf.Objects.readInfoAs 8 1 b = .ok f → Reads u b f := fun f read => by
  rw [read] at h
  exact ReadsCheck.reads read same none_ (Option.some.inj h)

/-- **Both linkers read the same in the objects.** -/
theorem both_read : SameReading [one,two] [LinkShared.first,LinkShared.second] :=
  .cons (read_ (by decide +kernel) (bytes_same ..) fun _ => rfl) (.cons (read_ (by decide +kernel) (bytes_same ..) fun _ => rfl) .nil)

#print axioms both_read
end SharedObjects
