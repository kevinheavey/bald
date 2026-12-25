import ScanHeard
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
/-! A file that meets all conditions of `file_scanned` together. Its code has one general-dynamic access to the variable `x`:
`data16 lea x@tlsgd(%rip),%rdi` and `data16 data16 rex.W call __tls_get_addr@PLT`. Neither relocation is an ordinary one that
could stand alone, so this also is an example for `Heard`. -/
namespace ScanHeardWitness
open Scan.Static Scan.Forms bald_reloc_scan_loop bald_reloc_records bald_layout_placement
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

inductive Toy | mk

instance : Foreign Toy where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 := Std.U32

def some_ {T : Type} (l : List T) (h : l.length ≤ 16 := by decide) : Slice T := Slice.from l (by scalar_tac)

def code : Slice Std.U8 := some_ [0x66#u8,0x48#u8,0x8d#u8,0x3d#u8,0#u8,0#u8,0#u8,0#u8,0x66#u8,0x66#u8,0x48#u8,0xe8#u8,0#u8,0#u8,0#u8,0#u8]
def variable_ : Slice Std.U8 := some_ [120#u8]
def resolver_ : Slice Std.U8 := some_ [95#u8,95#u8,116#u8,108#u8,115#u8,95#u8,103#u8,101#u8,116#u8,95#u8,97#u8,100#u8,100#u8,114#u8]

/-- R_X86_64_TLSGD against symbol 1, and R_X86_64_PLT32 against symbol 2 -/
def first : bald_elf_abi.Rela := ⟨4#u64,4294967315#u64,(-4)#i64⟩
def second : bald_elf_abi.Rela := ⟨12#u64,8589934596#u64,(-4)#i64⟩
def table : Slice bald_elf_abi.Rela := some_ [first,second]
def rows (i : Nat) : Relocations := if i = 1 then .Full table else .Full (Slice.new _)

instance : Calls Toy where
  function0 := fun _ _ => fail .panic
  function1 := fun _ _ _ => fail .panic
  function2 := fun _ _ => fail .panic
  function3 := fun _ _ => fail .panic
  function4 := fun _ _ => fail .panic
  function5 := fun _ _ _ => fail .panic
  function6 := fun _ _ => fail .panic
  function7 := fun _ => fail .panic
  function8 := fun _ => fail .panic
  function9 := fun _ _ _ _ _ => fail .panic
  function10 := fun _ _ _ _ _ => fail .panic
  function11 := fun _ _ => fail .panic
  function12 := fun _ _ _ _ _ _ _ _ => fail .panic
  function13 := fun _ _ => ok (.Ok code)
  function14 := fun _ _ _ => fail .panic
  function15 := fail .panic
  function16 := fail .panic
  function17 := fail .panic
  function18 := fail .panic
  function19 := fun _ _ e => ok (.Err e)
  function20 := fun _ => ok "type"
  function21 := fun _ => ok ()
  function22 := fun e _ => ok e
  function23 := fun _ n => ok (if n = 1#u32 then variable_ else if n = 2#u32 then resolver_ else Slice.new _)
  function24 := fun _ => fail .panic
  function25 := fun _ => fail .panic
  function26 := fun _ i => ok (rows i.val)
  function27 := fun _ _ => fail .panic
  function28 := fun _ => ok ⟨0#usize,3#usize⟩
  -- The code goes to the first output section, and nothing else is copied.
  function29 := fun _ i => ok (some (if i = 1#usize then 4294967295#u32 else 0#u32))
  function30 := fun _ _ => ok false
  function31 := fun _ _ _ _ _ => ok ()
  function32 := fun _ _ _ _ => ok ()
  function33 := fun _ _ => fail .panic
  function34 := fun _ _ => ok ()
  function35 := fun _ _ _ _ => fail .panic
  function36 := fun _ => fail .panic
  function37 := fun _ _ _ _ _ _ _ _ => fail .panic
  function38 := fun _ _ _ _ _ _ => fail .panic
  function39 := fun _ _ => ok ()
  function40 := fun _ _ => ok (.Err ())
  function41 := fun _ _ => ok ()
  function42 := fun _ => ok (.Ok ())

/-- An empty value of a field that no case reads. -/
macro "nothing" : tactic => `(tactic| first
  | exact false
  | exact Slice.new _
  | exact alloc.vec.Vec.new _
  | exact none
  | exact 0#u32
  | exact 0#usize
  | exact 0#u64
  | exact 0#u8
  | exact ()
  | exact ⟨[]⟩
  | exact default)

deriving instance Inhabited for bald_resolve_types.ProvideActivation
deriving instance Inhabited for bald_resolve_types.LostCopy

def header (kind : Std.U32) (flags size : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,kind,flags,0#u64,0#u64,size,0#u32,0#u32,0#u64,0#u64⟩

def object : bald_input_types.ObjectFile (σ := Toy) := by
  constructor
  case symbols => exact some_ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,22#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨2#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]
  case sections => exact some_ [header 0#u32 0#u64 0#u64,header 1#u32 6#u64 16#u64,header 4#u32 0#u64 48#u64]
  all_goals nothing

def names : bald_resolve_types.Resolution (σ := Toy) := by
  constructor
  case shards => exact ⟨alloc.vec.Vec.new _,none⟩
  all_goals nothing

def common : bald_reloc_scan.ScanCommonInputs (σ := Toy) := by
  constructor
  case resolution => exact names
  case preemptible => exact .Dense (Slice.new _)
  case section_flags => exact some_ [6#u64]
  all_goals nothing

def file : FileCx (σ := Toy) := by
  constructor
  case common => exact common
  case obj => exact object
  all_goals nothing

def demands_ : demands.Demands := by constructor <;> nothing

/-! ## The same file as the reference sees it -/

def word (n v : Nat) : List UInt8 := (List.range n).map fun i => (v / 256^i % 256).toUInt8
def row_ (offset kind sym : Nat) : List UInt8 := word 8 offset ++ word 4 kind ++ word 4 sym ++ word 8 (2^64-4)
/-- The code, and its two relocations behind it -/
def held : ByteArray := ⟨((code.val.map fun x => x.val.toUInt8) ++ row_ 4 19 1 ++ row_ 12 4 2).toArray⟩

def info : Relr.Elf.Objects.FileInfo where
  sections := #[⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,0,16,0,0,0⟩,⟨2,4,0,16,48,0,1,24⟩]
  table := 0
  symbols := #[⟨[],0,0,0,0,0⟩,⟨[120],0,22,0,0,0⟩,⟨LinkReference.TlsLower.resolver,0,16,0,0,0⟩]

def text (i : Nat) : X86Section := if i = 1 then ⟨code,true,false⟩ else ⟨Array.to_slice (Std.Array.empty Std.U8),false,false⟩

def options : bald_reloc_scan.X86ScanOptions := by constructor <;> nothing

theorem shows : Shows ⟨held,info,⟨1,1,6,0,16,0,0,0⟩⟩ (nats code) where
  size := rfl
  read p n fits := by
    have fits : p + n ≤ 16 := fits
    have all : ∀ p < 17, ∀ n < 17, p + n ≤ 16 → (⟨held,info,⟨1,1,6,0,16,0,0,0⟩⟩ : LinkReference.TlsLower.View).read p n = ((nats code).drop p).take n := by decide +kernel
    exact all p (by omega) n (by omega) fits

theorem read_rows : LinkReference.Edited.rowsFor held info ⟨1,1,6,0,16,0,0,0⟩ = some [row first,row second] := by decide +kernel

theorem relas (i : Std.Usize) : bald_input_types.ObjectFile.relas_for object i = ok (.Ok (rows i.val)) := by
  have none_ : core.slice.Slice.is_empty object.lazy_relas = ok true := rfl
  have table_ : bald_input_relocations.RelaTables.get object.relas i = ok (rows i.val) := rfl
  unfold bald_input_types.ObjectFile.relas_for bald_input_types.ObjectFile.lazy_relas_for
  simp only [none_,table_,ite_true,bind_ok]

theorem got {l : Slice bald_elf_abi.Rela} {k : Std.Usize} {r} (h : Relocations.get (.Full l) k = ok (some r)) : l.val[k.val]? = some r := by
  by_cases lt : k.val < l.val.length
  · have is : l.val[k.val]? = some l.val[k.val] := List.getElem?_eq_getElem lt
    have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) l k = ok (some l.val[k.val]) := by rw [← is]; rfl
    simp only [Relocations.get,found,bind_ok,core.option.Option.copied] at h
    rw [is]; simpa using h
  · rw [past (.Full l) k lt] at h
    simp at h

theorem bare (x : X86 (σ := Toy)) (i : Std.Usize) (none_ : rows i.val = .Full (Slice.new _)) (same : text i.val = ⟨Array.to_slice (Std.Array.empty Std.U8),false,false⟩) :
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x file i (rows i.val) = ok (.Ok (text i.val)) := by
  rw [none_,same]
  unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
  have empty : Relocations.is_empty (.Full (Slice.new _)) = ok true := by
    unfold Relocations.is_empty
    have : Relocations.len (.Full (Slice.new _)) = ok 0#usize := rfl
    simp only [this,bind_ok,decide_true]
  simp only [empty,lift,bind_ok,ite_true]

theorem read_code (x : X86 (σ := Toy)) : X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x file 1#usize (.Full table) = ok (.Ok ⟨code,true,false⟩) := by
  have full : Relocations.is_empty (.Full table) = ok false := by
    unfold Relocations.is_empty
    have : Relocations.len (.Full table) = ok 2#usize := rfl
    simp only [this,bind_ok]; rfl
  have held_ : bald_input_types.ObjectFile.section_bytes file.obj 1#usize = ok (.Ok code) := rfl
  have head : Slice.index_usize file.obj.sections 1#usize = ok (header 1#u32 6#u64 16#u64) := rfl
  have runs : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by simp only [bald_elf_types.SHF_EXECINSTR]; rw [Straight.shl _ _ (by decide)]; rfl
  have writes : bald_elf_types.SHF_WRITE = ok 1#u64 := by simp only [bald_elf_types.SHF_WRITE]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
  simp only [full,held_,head,runs,writes,lift,bind_ok,Bool.false_eq_true,ite_false,core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem holds {x : X86 (σ := Toy)} : Held x file rows text held info where
  sections i lt := by
    have cases_ : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by
      have lt : i.val < 3 := lt
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h
      · exact .inl (UScalar.eq_of_val_eq h)
      · exact .inr (.inl (UScalar.eq_of_val_eq h))
      · exact .inr (.inr (UScalar.eq_of_val_eq h))
    have room (n : Nat) (few : n ≤ 16) : n + 32 ≤ Std.Usize.max := by scalar_tac
    rcases cases_ with rfl | rfl | rfl
    · refine ⟨_,_,rfl,rfl,rfl,rfl,rfl,relas _,bare x _ rfl rfl,room _ (by decide),by decide,fun no => absurd rfl no,fun rs is => ?_⟩
      obtain rfl : [] = rs := Option.some.inj ((by decide +kernel : _ = _).trans is)
      exact ⟨rfl,fun k r get => by have := got get; cases this⟩
    · refine ⟨_,_,rfl,rfl,rfl,rfl,rfl,relas _,read_code x,room _ (by decide),by decide,fun _ => shows,fun rs is => ?_⟩
      obtain rfl := Option.some.inj (is.symm.trans read_rows)
      refine ⟨rfl,fun k r get => ?_⟩
      have at_ : table.val[k.val]? = some r := got get
      change ([first,second].map row)[k.val]? = _
      rw [List.getElem?_map,show ([first,second] : List _)[k.val]? = some r from at_]; rfl
    · refine ⟨_,_,rfl,rfl,rfl,rfl,rfl,relas _,bare x _ rfl rfl,room _ (by decide),by decide,fun no => absurd rfl no,fun rs is => ?_⟩
      obtain rfl : [] = rs := Option.some.inj ((by decide +kernel : _ = _).trans is)
      exact ⟨rfl,fun k r get => by have := got get; cases this⟩
  symbols n s at_ := by
    have : n = 0 ∨ n = 1 ∨ n = 2 := by
      have : n < 3 := (Array.getElem?_eq_some_iff.mp at_).choose
      omega
    rcases this with rfl | rfl | rfl <;> cases at_
    · exact ⟨_,_,rfl,fun no => absurd no (by decide),fun _ => rfl,rfl,rfl⟩
    · exact ⟨_,_,rfl,fun _ => by decide,fun _ => rfl,rfl,rfl⟩
    · exact ⟨_,_,rfl,fun no => absurd no (by decide),fun _ => rfl,rfl,rfl⟩

theorem served : LinkReference.Edited.Served (· ∈ plain) held info ⟨1,1,6,0,16,0,0,0⟩ := by
  refine ⟨_,read_rows,?_,fun r mr => ?_⟩
  · obtain ⟨c,is⟩ : ∃ c, LinkReference.TlsLower.pair none ⟨held,info,⟨1,1,6,0,16,0,0,0⟩⟩ ⟨0,row first⟩ ⟨0,row second⟩ = some c :=
      Option.isSome_iff_exists.mp (by decide +kernel)
    exact .pair is .nil
  · rcases List.mem_cons.mp mr with rfl | mr
    · exact ⟨by decide +kernel,fun _ => by decide +kernel,fun no => absurd no (by decide +kernel)⟩
    · obtain rfl := List.mem_singleton.mp mr
      exact ⟨by decide +kernel,fun _ => by decide +kernel,fun no => absurd no (by decide +kernel)⟩

theorem counts : LinkReference.Edited.Counts held info ⟨1,1,6,0,16,0,0,0⟩ := ⟨by decide +kernel,by decide,by decide,fun no => absurd no.1 (by decide)⟩

/-- **The conditions of `file_scanned` can hold together**, for a file whose relocations are a thread-local access and its call. -/
theorem example_scans : ∃ (x : X86 (σ := Toy)) (d : demands.Demands), scan_sections (target (σ := Toy)) x file 0#u32 ⟨0#usize,3#usize⟩ demands_ = ok (.Ok (),x,d) := by
  have room (n : Nat) (few : n ≤ 16) : n ≤ Std.Usize.max := by scalar_tac
  obtain ⟨t,made,_⟩ := Scan.Classes.static_class false false
  have closed : Closed file := by
    refine ⟨⟨rfl,rfl,?_,?_⟩,?_,?_,rfl⟩ <;> intro _ no <;> cases no
  suffices h : ∃ d, scan_sections (target (σ := Toy)) ⟨0#u32,options,t⟩ file (0#u32 : Std.U32) ⟨0#usize,3#usize⟩ demands_ = ok (.Ok (),⟨0#u32,options,t⟩,d) ∧ d.got = demands_.got from
    h.elim fun d run => ⟨_,d,run.1⟩
  refine file_scanned (σ := Toy) ⟨0#u32,options,t⟩ rfl false false made file closed rfl rfl rfl holds (good := (· ∈ plain)) (fun _ h => h)
    (fun s ms c => ?_) 0#u32 0#usize 3#usize ⟨0#usize,3#usize⟩ rfl ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (fun i lt => ?_) demands_ (room _ (by decide +kernel)) (room _ (by decide +kernel))
  · have : s = ⟨0,0,0,0,0,0,0,0⟩ ∨ s = ⟨1,1,6,0,16,0,0,0⟩ ∨ s = ⟨2,4,0,16,48,0,1,24⟩ := by simpa [info] using ms
    rcases this with rfl | rfl | rfl
    · exact absurd c.filled (by decide)
    · exact served
    · exact absurd c.patched (by decide +kernel)
  · have three : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by
      have lt : i.val < 3 := lt
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h
      · exact .inl (UScalar.eq_of_val_eq h)
      · exact .inr (.inl (UScalar.eq_of_val_eq h))
      · exact .inr (.inr (UScalar.eq_of_val_eq h))
    rcases three with rfl | rfl | rfl
    · exact ⟨⟨0#u32,rfl,fun no => absurd no (by decide),fun no => absurd rfl no⟩,fun _ _ _ => .inr rfl,fun _ _ => .inr rfl⟩
    · refine ⟨⟨4294967295#u32,rfl,fun no => absurd no (by decide),fun _ _ _ => ⟨0#usize,6#u64,?_,rfl⟩⟩,fun s at_ _ => .inl ?_,fun s at_ => .inl ?_⟩
      · have found : PlacementTarget.output_section (4294967295#u32 : Std.U32) = ok (some 0#u32) := by
          unfold PlacementTarget.output_section
          simp only [PlacementTarget.MERGE,show (4294967295#u32 : Std.U32) > 2#u32 by decide,ite_true,lift,bind_ok,bald_layout_merge_types.OutputSectionId.from_u32]
          rfl
        have yes : massert (core.option.Option.is_some (some (0#u32 : Std.U32))) = ok () := Straight.holds _ rfl
        unfold PlacementTarget.output_index
        simp only [found,yes,lift,bind_ok]
        congr 1
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq,show (~~~(4294967295#u32 : Std.U32)) = 0#u32 by decide]
        exact Nat.zero_mod _
      · cases at_; exact counts
      · cases at_; decide
    · exact ⟨⟨0#u32,rfl,fun no => absurd no (by decide),fun no => absurd rfl no⟩,fun _ _ _ => .inr rfl,fun _ _ => .inr rfl⟩

#print axioms example_scans
end ScanHeardWitness
