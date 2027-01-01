import DriverPcHostsSerial
import LayoutBinOrder

/-! Input fields of bin_impl, 381–397. Connect the two real ELF64
section tables to the translated ObjectFile.section_geometry and
Deletions.total callees. Only the fields read by these calls matter. -/
open Aeneas Aeneas.Std Result bald_layout_bin_order
open bald_elf_abi (Shdr)
open bald_input_types (ObjectFile InputSectionId)
open bald_layout_placement (Deletions)
open LinkReference.Equivalence.DriverPositiveExample
open Relr.Elf (number bytes)
namespace DriverPcHosts.Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def field32 (b : ByteArray) (i : Nat) : Std.U32 := ⟨BitVec.ofNat 32 (number b i 4)⟩
def field64 (b : ByteArray) (i : Nat) : Std.U64 := ⟨BitVec.ofNat 64 (number b i 8)⟩
def header (b : ByteArray) (i : Nat) : Shdr :=
  let p := number b 40 8 + number b 58 2 * i
  ⟨field32 b p,field32 b (p+4),field64 b (p+8),field64 b (p+16),field64 b (p+24),
   field64 b (p+32),field32 b (p+40),field32 b (p+44),field64 b (p+48),field64 b (p+56)⟩

def raw (b : ByteArray) := (List.range (number b 60 2)).map (header b)

/-- Check completeness and source order independently of PC.program.
This checks SHF_ALLOC on every raw header, including the relocation gap.
The classifier's separate treatment of non-alloc inputs is outside this check. -/
def allocIndices (b : ByteArray) :=
  (List.range (number b 60 2)).filter fun i => ((header b i).sh_flags.val &&& 2) != 0

theorem allocated :
    allocIndices PC.first = left.map (·.1.val) ∧ allocIndices LinkShared.second = right.map (·.1.val) ∧
    bytes PC.first (header PC.first 3).sh_offset.val = 5 ∧
    bytes LinkShared.second (header LinkShared.second 2).sh_offset.val = 6 := by
  decide +kernel

def Reads (b : ByteArray) (n : Std.Usize) (x : StoreInput.Item) :=
  let h := header b n.val
  let tab := header b (number b 62 2)
  let len := (OutputNames.bytes x.called).length + 1
  n.val < number b 60 2 ∧ h.sh_name.val + len ≤ tab.sh_size.val ∧
  tab.sh_offset.val + tab.sh_size.val ≤ b.size ∧
  (List.range len).map (fun j => bytes b (tab.sh_offset.val + h.sh_name.val + j)) =
    OutputNames.bytes x.called ++ [0] ∧
  h.sh_type = x.kind ∧ h.sh_flags = x.flags ∧ h.sh_entsize = x.entsize ∧
  h.sh_size = x.room ∧ h.sh_addralign = 1#u64 ∧ x.align = 1#u64

def ReadsAll (b : ByteArray) (es : List SerialRows.Step) : Prop :=
  ∀ e ∈ es, (e.2.map fun z => Reads b e.1 z.1).getD False

theorem headers : ReadsAll PC.first left ∧ ReadsAll LinkShared.second right := by
  simp only [ReadsAll,left,right,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,Option.map_some,Option.getD_some,Reads]
  decide +kernel

section
variable {σ : Type} [Foreign σ]

theorem geometry {b : ByteArray} {n : Std.Usize} {x : StoreInput.Item} (read : Reads b n x)
    (obj : ObjectFile (σ := σ)) (secs : obj.sections.val = raw b) (plain : obj.decompressed = none) :
    obj.section_geometry n = ok (x.room,x.align) ∧
    ∃ h, obj.sections.val[n.val]? = some h ∧ h.sh_type = x.kind ∧ h.sh_flags = x.flags ∧
      h.sh_entsize = x.entsize := by
  obtain ⟨lt,_,_,_,ty,fl,es,size,al,one⟩ := read
  have pos : obj.sections.val[n.val]? = some (header b n.val) := by
    rw [secs,raw,List.getElem?_map,List.getElem?_range lt]; rfl
  refine ⟨?_,_,pos,ty,fl,es⟩
  unfold ObjectFile.section_geometry
  simp only [plain,LoopRun.peek pos,lift,bind_ok,size,al,one]
  rfl

theorem advance (del : Deletions) (empty : del.map = ⟨[]⟩) (id : InputSectionId) (x : StoreInput.Item) :
    del.total id = ok 0#u64 ∧ x.room - 0#u64 = ok x.room ∧
    Std.U64.wrapping_sub x.room 0#u64 = x.room := by
  obtain ⟨z,sub,wrap,v⟩ := Straight.minus64 x.room 0#u64 (Nat.zero_le _)
  have e : z = x.room := UScalar.eq_of_val_eq (by simpa using v)
  refine ⟨?_,by rw [sub,e],by rw [wrap,e]⟩
  unfold Deletions.total
  rw [empty]
  simp [std.collections.hash.map.HashMap.is_empty]
end

/-- Witness for the projection only. All other object fields and
foreign operations are irrelevant to geometry on plain inputs. -/
scoped instance model : Foreign Unit :=
  ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,
   fun _ _ _ _ => ok 0#u64,fun _ _ => ok none⟩

def view (b : ByteArray) (cap : (raw b).length ≤ Std.Usize.max) : ObjectFile (σ := Unit) where
  «name» := toStr ""
  cache_record := none
  data := Slice.new _
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ()
  name_flags := ()
  section_features := ()
  common_storage := none
  has_deplibs := false
  attributes_section := none
  sections := .from (raw b) cap
  shstrtab := Slice.new _
  symbols := Slice.new _
  strtab := Slice.new _
  shndx_ext := Slice.new _
  first_global := 0#usize
  local_frames := none
  relas := ()
  lazy_relas := Slice.new _
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := Slice.new _
  comdat_order := Slice.new _
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := Slice.new _
  gsym_meta := Slice.new _
  sec_name_lens := Slice.new _
  sec_class := Slice.new _
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := Slice.new _
  version_codes := Slice.new _
  place_hints := Slice.new _
  decompressed := none

theorem actual (b : ByteArray) (es : List SerialRows.Step)
    (pair : (b = PC.first ∧ es = left) ∨ (b = LinkShared.second ∧ es = right)) :
    ∃ obj : ObjectFile (σ := Unit), obj.sections.val = raw b ∧ obj.decompressed = none ∧
      ∀ n x i o, (n,some (x,i,o)) ∈ es → obj.section_geometry n = ok (x.room,x.align) := by
  have read : ReadsAll b es := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact headers.1
    · exact headers.2
  have cap : (raw b).length ≤ Std.Usize.max := by
    rw [raw,List.length_map,List.length_range]
    rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [counts.1]; scalar_tac
    · rw [counts.2.1]; scalar_tac
  have secs : (view b cap).sections.val = raw b := Slice.from_val _ _
  exact ⟨view b cap,secs,rfl,fun n x i o m =>
    (geometry (x := x) (n := n) (read _ m) _ secs rfl).1⟩

#print axioms allocated
#print axioms headers
#print axioms geometry
#print axioms advance
#print axioms actual
end DriverPcHosts.Geometry
