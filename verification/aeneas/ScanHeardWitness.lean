import ScanHeard
import ForeignFields
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
/-! A file that meets all conditions of `file_scanned` together. Its code has one general-dynamic access to the variable `x`:
`data16 lea x@tlsgd(%rip),%rdi` and `data16 data16 rex.W call __tls_get_addr@PLT`. Neither relocation is an ordinary one that
could stand alone, so this also is an example for `Heard`. -/
namespace ScanHeardWitness
open Scan.Static Scan.Forms bald_reloc_scan_loop bald_reloc_records bald_layout_placement
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

inductive Toy | mk

instance : Foreign Toy := { SharedTypes.units Toy with
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Std.U32 }

def some_ {T : Type} (l : List T) (h : l.length ≤ 16 := by decide) : Slice T := Slice.from l (by scalar_tac)

def code : Slice Std.U8 := some_ [0x66#u8,0x48#u8,0x8d#u8,0x3d#u8,0#u8,0#u8,0#u8,0#u8,0x66#u8,0x66#u8,0x48#u8,0xe8#u8,0#u8,0#u8,0#u8,0#u8]
/-- The names `x` and `__tls_get_addr` -/
def strings : Slice Std.U8 := Slice.from [0#u8,120#u8,0#u8,95#u8,95#u8,116#u8,108#u8,115#u8,95#u8,103#u8,101#u8,116#u8,95#u8,97#u8,100#u8,100#u8,114#u8] (by simp; scalar_tac)

/-- R_X86_64_TLSGD against symbol 1, and R_X86_64_PLT32 against symbol 2 -/
def first : bald_elf_abi.Rela := ⟨4#u64,4294967315#u64,(-4)#i64⟩
def second : bald_elf_abi.Rela := ⟨12#u64,8589934596#u64,(-4)#i64⟩
def table : Slice bald_elf_abi.Rela := some_ [first,second]
def rows (i : Nat) : Relocations := if i = 1 then .Full table else .Full (Slice.new _)

instance : Calls Toy := by
  constructor
  foreign_fn anyhow.Error.Insts.AnyhowContextExtStdError.ext_context => fun _ e _ => ok e
  foreign_fn core.result.Result.Insts.AnyhowContext.with_context => fun _ _ _ r _ => ok (match r with | .Ok x => .Ok x | .Err _ => .Err ())
  foreign_fn bald_elf_error_policy.report => fun _ _ e => ok (.Err e)
  foreign_fn bald_elf_x86_64.rtype_name => fun _ => ok "type"
  foreign_fn bald_error.implementation.message => fun _ => ok ()
  foreign_fn bald_error.implementation.anyhow_context_message => fun e _ => ok e
  foreign_fn bald_layout_placement.ScanTargets.indices => fun _ => ok ⟨0#usize,3#usize⟩
  foreign_fn bald_layout_placement.ScanTargets.get => fun _ i => ok (some (if i = 1#usize then 4294967295#u32 else 0#u32))
  foreign_fn bald_layout_types.GlobalSet.contains => fun _ _ => ok false
  foreign_fn bald_reloc_scan.pic_error => fun _ _ _ _ _ => ok ()
  foreign_fn bald_reloc_scan.absolute_pc_error => fun _ _ _ _ => ok ()
  foreign_fn bald_reloc_scan.x86_errors.unsupported_relocation => fun _ _ => ok ()
  foreign_fn bald_reloc_scan_x86_64_imports.direct_binding_error => fun _ _ => ok ()
  foreign_fn bald_reloc_scan_x86_64_imports.refuse_direct => fun _ _ => ok (.Err ())
  foreign_fn bald_reloc_scan_x86_64_imports.unsupported_imported_tls => fun _ _ => ok ()
  foreign_fn fixed_target => fun _ => ok (.Ok ())
  all_goals intros; exact fail .panic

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
deriving instance Inhabited for bald_input_origin.Origin

def header (kind : Std.U32) (flags size : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,kind,flags,0#u64,0#u64,size,0#u32,0#u32,0#u64,0#u64⟩

def object : bald_input_types.ObjectFile (σ := Toy) := by
  constructor
  case symbols => exact some_ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,22#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨3#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]
  case sections => exact some_ [header 0#u32 0#u64 0#u64,header 1#u32 6#u64 16#u64,header 4#u32 0#u64 48#u64]
  case data => exact code
  case strtab => exact strings
  case relas => exact ⟨some_ [0#u32,1#u32],some_ [.Full table],false,Slice.new _⟩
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

theorem no_table (i : Std.Usize) (h : object.relas.slots.val[i.val]? = some 0#u32 ∨ object.relas.slots.val[i.val]? = none) (other : i.val ≠ 1) :
    bald_input_relocations.RelaTables.get object.relas i = ok (rows i.val) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) object.relas.slots i = ok object.relas.slots.val[i.val]? := rfl
  unfold bald_input_relocations.RelaTables.get rows
  rw [get]
  have pick (o : Option Std.U32) : core.option.Option.copied core.marker.CopyU32 o = ok o := rfl
  rcases h with h | h <;>
    simp only [h,bind_ok,lift,ite_eq_right other,pick,core.option.Option.unwrap_or,↓reduceIte] <;> rfl

theorem one_table : bald_input_relocations.RelaTables.get object.relas 1#usize = ok (rows 1) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) object.relas.slots 1#usize = ok (some 1#u32) := rfl
  have wide : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by simp)
  obtain ⟨less,wraps⟩ : (1#usize - 1#usize : Result Std.Usize) = ok 0#usize ∧ Std.Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
    obtain ⟨z,run,wraps,is⟩ := Straight.minusSize 1#usize 1#usize (Nat.le_refl _)
    rw [run,wraps,show z = 0#usize from UScalar.eq_of_val_eq (by rw [is]; rfl)]
    exact ⟨rfl,rfl⟩
  unfold bald_input_relocations.RelaTables.get
  rw [get]
  have pick : core.option.Option.copied core.marker.CopyU32 (some 1#u32) = ok (some 1#u32) := rfl
  have fits : (1#usize : Std.Usize) ≤ object.relas.tables.len := by
    rw [UScalar.le_equiv,Slice.len_val]
    exact Nat.le_refl 1
  have nz : (1#u32 : Std.U32) ≠ 0#u32 := by decide
  simp only [bind_ok,lift,pick,core.option.Option.unwrap_or,ite_eq_right nz,wide,ite_eq_left fits,less,wraps]
  rfl

theorem section_code : bald_input_types.ObjectFile.section_bytes object 1#usize = ok (.Ok code) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr) object.sections 1#usize = ok (some (header 1#u32 6#u64 16#u64)) := rfl
  have raw : object.decompressed = none := rfl
  have start : (UScalar.cast .Usize 0#u64 : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have width : (UScalar.cast .Usize 16#u64 : Std.Usize).val = 16 := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h,UScalarTy.numBits])
  obtain ⟨e,sum,wraps,is⟩ : ∃ e : Std.Usize, 0#usize + (UScalar.cast .Usize 16#u64 : Std.Usize) = ok e ∧
      Std.Usize.wrapping_add 0#usize (UScalar.cast .Usize 16#u64) = e ∧ e.val = 16 := by
    obtain ⟨z,run,wraps,is⟩ := Straight.plusSize 0#usize (UScalar.cast .Usize 16#u64) (by rw [width]; scalar_tac)
    exact ⟨z,run,wraps,by rw [is,width]; rfl⟩
  obtain ⟨t,run,same⟩ := cut code 0#usize e (by rw [is]; decide) (by rw [is]; decide)
  have : t = code := by
    have : nats t = nats code := by rw [same,is]; rfl
    exact Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) this)
  unfold bald_input_types.ObjectFile.section_bytes bald_input_types.stored
  simp only [raw,get,bind_ok,header,lift,start,sum,wraps]
  rw [show object.data = code from rfl,run,this]
  split
  · rename_i no; exact absurd no (by decide)
  · rename_i no; exact absurd no (by decide)
  · simp only [bind_ok,Bool.false_eq_true,ite_false]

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

theorem relas (i : Std.Usize) (table_ : bald_input_relocations.RelaTables.get object.relas i = ok (rows i.val)) : bald_input_types.ObjectFile.relas_for object i = ok (.Ok (rows i.val)) := by
  have none_ : core.slice.Slice.is_empty object.lazy_relas = ok true := rfl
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
  have held_ : bald_input_types.ObjectFile.section_bytes file.obj 1#usize = ok (.Ok code) := section_code
  have head : Slice.index_usize file.obj.sections 1#usize = ok (header 1#u32 6#u64 16#u64) := rfl
  have runs : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by simp only [bald_elf_types.SHF_EXECINSTR]; rw [Straight.shl _ _ (by decide)]; rfl
  have writes : bald_elf_types.SHF_WRITE = ok 1#u64 := by simp only [bald_elf_types.SHF_WRITE]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
  simp only [full,held_,head,runs,writes,lift,bind_ok,Bool.false_eq_true,ite_false,core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem spelled (y : bald_elf_abi.Sym) (l : List Nat) (is : ((nats strings).drop y.st_name.val).takeWhile (· != 0) = l) :
    bald_input_types.ObjectFile.sym_name object y = ok (name_exact strings y.st_name).choose ∧ nats (name_exact strings y.st_name).choose = l :=
  ⟨(name_exact strings y.st_name).choose_spec.1,(name_exact strings y.st_name).choose_spec.2.trans is⟩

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
    · exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,room _ (by decide),by decide,fun no => absurd rfl no⟩
    · refine ⟨_,_,rfl,rfl,rfl,rfl,rfl,room _ (by decide),by decide,fun _ => ⟨relas _ one_table,read_code x,fun _ _ _ => shows,fun _ rs is => ?_⟩⟩
      obtain rfl := Option.some.inj (is.symm.trans read_rows)
      refine ⟨rfl,fun k r get => ?_⟩
      have at_ : table.val[k.val]? = some r := got get
      change ([first,second].map row)[k.val]? = _
      rw [List.getElem?_map,show ([first,second] : List _)[k.val]? = some r from at_]; rfl
    · exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,room _ (by decide),by decide,fun no => absurd rfl no⟩
  symbols n s at_ := by
    have : n = 0 ∨ n = 1 ∨ n = 2 := by
      have : n < 3 := (Array.getElem?_eq_some_iff.mp at_).choose
      omega
    rcases this with rfl | rfl | rfl <;> cases at_
    · exact ⟨_,_,rfl,fun no => absurd no (by decide),fun _ => rfl,spelled _ _ (by decide +kernel)⟩
    · exact ⟨_,_,rfl,fun _ => by decide,fun _ => rfl,spelled _ _ (by decide +kernel)⟩
    · exact ⟨_,_,rfl,fun no => absurd no (by decide),fun _ => rfl,spelled _ _ (by decide +kernel)⟩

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

/-- A section definition for the TLS variable and the deferred resolver.
The two symbols in the code have distinct nonlocal IDs. -/
def resolved (d : bald_resolve_types.Definition) : bald_resolve_types.Global (σ := Toy) := by
  constructor
  case «def» => exact d
  all_goals nothing

def globals : Slice bald_input_types.GlobalId := some_ [0#u32,1#u32]
def flags : Slice Std.U8 := some_ [6#u8,0#u8]

def populated : FileCx (σ := Toy) := { file with
  obj := { object with first_global := 1#usize }
  globals := globals
  global_flags := flags
  common := { common with
    global_flags := flags
    resolution := { names with
      file_globals := alloc.vec.Vec.from [globals,some_ [0#u32]] (by simp; scalar_tac)
      globals := alloc.vec.Vec.from [resolved (.Section ⟨1#u32,1#u32⟩),resolved .DeferredUndef] (by simp; scalar_tac) } } }

theorem pair_ids :
    FileCx.global populated 1#usize = ok (some 0#u32) ∧
    FileCx.global populated 2#usize = ok (some 1#u32) := by
  have get (i : Std.Usize) (le : 1 ≤ i.val) :
      FileCx.global populated i = ok globals.val[i.val-1]? := by
    unfold FileCx.global
    rw [show populated.obj.first_global = 1#usize from rfl]
    simp only [lift,bind_ok,bind_tc_ok]
    have h := Usize.checked_sub_bv_spec i 1#usize
    cases e : Usize.checked_sub i 1#usize with
    | none => rw [e] at h; scalar_tac
    | some v =>
      rw [e] at h
      have eq : v.val = i.val - 1 := by scalar_tac
      have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId)
          populated.globals v = ok globals.val[v.val]? := rfl
      simp only [core.option.Try.branch,read,bind_ok,bind_tc_ok,eq,core.option.Option.copied]
  exact ⟨get 1#usize (by decide),get 2#usize (by decide)⟩

theorem populated_closed : Closed populated := by
  refine closed_of_flags rfl rfl rfl ?_ (.cons (.inr rfl) (.cons rfl .nil))
  intro id mem
  change id ∈ [0#u32,1#u32] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> exact ⟨_,rfl⟩

theorem populated_held {x : X86 (σ := Toy)} : Held x populated rows text held info := by
  have h := holds (x := x)
  refine ⟨fun i lt => ?_,h.symbols⟩
  obtain ⟨a,b,header_,at_,index,fl,size,room,small,more⟩ := h.sections i lt
  refine ⟨a,b,header_,at_,index,fl,size,room,small,fun load => ?_⟩
  obtain ⟨read,section_,shows_,same⟩ := more load
  exact ⟨read,section_,shows_,same⟩

/-- Any slice of the three sections scans with the same class table. -/
theorem ranges_with (cx : FileCx (σ := Toy)) (closed : Closed cx)
    (pic : cx.common.pic = false) (still : cx.has_ifuncs = false) (once : cx.common.all_errors = false)
    (outputs : cx.common.section_flags.val.length = 1) (held_ : ∀ {x : X86 (σ := Toy)}, Held x cx rows text held info) : ∃ x : X86 (σ := Toy), x.placements = 0#u32 ∧
    ∀ a b : Std.Usize, a.val ≤ b.val → b.val ≤ 3 →
      ∃ d, scan_sections (target (σ := Toy)) x cx 0#u32 ⟨a,b⟩ demands_ = ok (.Ok (),x,d) ∧ d.got = demands_.got := by
  have room (n : Nat) (few : n ≤ 16) : n ≤ Std.Usize.max := by scalar_tac
  obtain ⟨t,made,_⟩ := Scan.Classes.static_class false false
  refine ⟨⟨0#u32,options,t⟩,rfl,?_⟩
  intro a b ab le
  have fits : total rows b.val ≤ Std.Usize.max :=
    Nat.le_trans (total_mono rows le) (room _ (by decide +kernel))
  refine file_scanned (σ := Toy) ⟨0#u32,options,t⟩ rfl false false made cx closed pic still once held_ (good := (· ∈ plain)) (fun _ h => h)
    (fun s ms c => ?_) 0#u32 a b ⟨0#usize,3#usize⟩ rfl ⟨ab,le⟩ ⟨le,by decide⟩ (fun i lt => ?_) demands_
    (by change 0 + total rows b.val ≤ _; rwa [Nat.zero_add]) (by change 0 + total rows b.val ≤ _; rwa [Nat.zero_add])
  · have : s = ⟨0,0,0,0,0,0,0,0⟩ ∨ s = ⟨1,1,6,0,16,0,0,0⟩ ∨ s = ⟨2,4,0,16,48,0,1,24⟩ := by simpa [info] using ms
    rcases this with rfl | rfl | rfl
    · exact absurd c.filled (by decide)
    · exact served
    · exact absurd c.patched (by decide +kernel)
  · have three : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by
      have lt : i.val < 3 := lt.trans_le le
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h
      · exact .inl (UScalar.eq_of_val_eq h)
      · exact .inr (.inl (UScalar.eq_of_val_eq h))
      · exact .inr (.inr (UScalar.eq_of_val_eq h))
    rcases three with rfl | rfl | rfl
    · apply sent_of_route
      · exact ⟨0#u32,rfl,.inl rfl⟩
      · exact fun _ _ nz => absurd rfl nz
    · apply sent_of_route
      · exact ⟨4294967295#u32,rfl,.inr (.inr ⟨by decide,by rw [outputs]; decide⟩)⟩
      · intro s at_ _
        cases at_
        exact ⟨by decide,counts.filled,by decide,by decide,by decide,counts.stays,by decide,by decide +kernel,
          fun h => absurd h (by decide)⟩
    · apply sent_of_route
      · exact ⟨0#u32,rfl,.inl rfl⟩
      · exact fun _ _ nz => absurd rfl nz

theorem example_ranges : ∃ x : X86 (σ := Toy), x.placements = 0#u32 ∧
    ∀ a b : Std.Usize, a.val ≤ b.val → b.val ≤ 3 →
      ∃ d, scan_sections (target (σ := Toy)) x file 0#u32 ⟨a,b⟩ demands_ = ok (.Ok (),x,d) ∧ d.got = demands_.got :=
  ranges_with file (closed_of_flags rfl rfl rfl (fun _ no => by cases no) .nil) rfl rfl rfl rfl holds

/-- **The conditions of `file_scanned` can hold together**, for a file whose relocations are a thread-local access and its call. -/
theorem example_scans : ∃ (x : X86 (σ := Toy)) (d : demands.Demands), scan_sections (target (σ := Toy)) x file 0#u32 ⟨0#usize,3#usize⟩ demands_ = ok (.Ok (),x,d) := by
  obtain ⟨x,_,each⟩ := example_ranges
  obtain ⟨d,run,_⟩ := each 0#usize 3#usize (by decide) (by decide)
  exact ⟨x,d,run⟩

/-- Two occurrences of the TLS object. Both actual calls must succeed,
including the paired TLSGD and PLT32 relocations in each occurrence. -/
theorem example_batch : ∃ (j : Job Toy) (results : List (List demands.Demands)),
    j.cx = file ∧ j.parts = [⟨0#usize,3#usize⟩] ∧ batch (fun _ => j) 2 = some results ∧
    List.Forall₂ (fun _ outs => j.Done outs) (List.range 2) results := by
  obtain ⟨x,places,each⟩ := example_ranges
  let j : Job Toy := ⟨x,file,3#usize,2,demands_⟩
  have done : ∃ outs, j.collect = some outs ∧ j.Done outs := by
    apply Job.collected
    intro a b ab le
    change ∃ d, scan_sections (target (σ := Toy)) x file x.placements ⟨a,b⟩ demands_ = ok (.Ok (),x,d) ∧ d.got = demands_.got
    rw [places]
    exact each a b ab le
  obtain ⟨results,run,all⟩ := batch_done (fun _ => j) 2 (fun _ _ => done)
  exact ⟨j,results,rfl,rfl,run,all⟩

/-- The two real global IDs of the relocation pair are in range, with a
nonzero static flag for the TLS variable. -/
theorem populated_scan : ∃ (j : Job Toy) (outs : List demands.Demands), j.cx = populated ∧ j.weight 1 = 16 ∧
    j.collect = some outs ∧ j.Done outs ∧ outs.length = 1 := by
  obtain ⟨x,places,each⟩ := ranges_with populated populated_closed rfl rfl rfl rfl populated_held
  let j : Job Toy := ⟨x,populated,3#usize,2,demands_⟩
  have done : ∃ outs, j.collect = some outs ∧ j.Done outs := by
    apply Job.collected
    intro a b ab le
    change ∃ d, scan_sections (target (σ := Toy)) x populated x.placements ⟨a,b⟩ demands_ = ok (.Ok (),x,d) ∧ d.got = demands_.got
    rw [places]
    exact each a b ab le
  obtain ⟨outs,run,all⟩ := done
  exact ⟨j,outs,rfl,rfl,run,all,all.length_eq.symm⟩

#print axioms pair_ids
#print axioms populated_closed
#print axioms populated_scan

/-- Two full parts followed by a short tail. A single worker instead scans
the same section indices in one call. -/
theorem split_example :
    ranges (2^23) 2 (fun i => if i < 2 then 2^22 else 1) 3#usize =
      [⟨0#usize,1#usize⟩,⟨1#usize,2#usize⟩,⟨2#usize,3#usize⟩] ∧
    ranges (2^23) 1 (fun _ => 2^22) 3#usize = [⟨0#usize,3#usize⟩] := by
  constructor <;> rfl

#print axioms example_ranges
#print axioms example_batch
#print axioms split_example
#print axioms example_scans
end ScanHeardWitness
