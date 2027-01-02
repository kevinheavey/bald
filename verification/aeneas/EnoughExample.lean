import ScanEnough
import ScanHeardWitness
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
/-! Two links that meet all assumptions of `link_enough` together. Each has one file with one section. The library calls `f`, loads the address of `v` from the GOT and has a word with it,
and the loader binds both names. The program computes the address of an IFUNC of its own and calls it. -/
namespace EnoughExample
open ScanHeardWitness (Toy header names common demands_ got)
open Scan.Forms Scan.Static Scan.Loop Imports Scan.Slots bald_reloc_scan_loop bald_reloc_records bald_layout_placement
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
open SystemLink (X86.rule Key Atom Contribution)
open SystemLink.Stages (SlotTables)
open SystemLink.Stages.Slots (source bound absent indirect program)
open SystemLink.Meaning (Selection)
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

def few {T : Type} (l : List T) (h : l.length ≤ 64 := by first | decide | simp) : Slice T := Slice.from l (by scalar_tac)

/-! ## A file with one section -/
section

/-- An object with the section 1, which has this content, these flags and these relocations. -/
def object (code : Slice Std.U8) (kind size : Std.U64) (table : Slice bald_elf_abi.Rela) (symbols : Slice bald_elf_abi.Sym) (first : Std.Usize) : bald_input_types.ObjectFile (σ := Toy) := by
  constructor
  case symbols => exact symbols
  case first_global => exact first
  case sections => exact few [header 0#u32 0#u64 0#u64,header 1#u32 kind size]
  case data => exact code
  case relas => exact ⟨few [0#u32,1#u32],few [.Full table],false,Slice.new _⟩
  case e_machine => exact 62#u16
  all_goals nothing

variable {code : Slice Std.U8} {kind size : Std.U64} {table : Slice bald_elf_abi.Rela} {symbols : Slice bald_elf_abi.Sym} {first : Std.Usize}

theorem table_is : bald_input_types.ObjectFile.relas_for (object code kind size table symbols first) 1#usize = ok (.Ok (.Full table)) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) (few [0#u32,1#u32]) 1#usize = ok (some 1#u32) := rfl
  have wide : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by simp)
  obtain ⟨less,wraps⟩ : (1#usize - 1#usize : Result Std.Usize) = ok 0#usize ∧ Std.Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
    obtain ⟨z,run,wraps,is⟩ := Straight.minusSize 1#usize 1#usize (Nat.le_refl _)
    rw [run,wraps,show z = 0#usize from UScalar.eq_of_val_eq (by rw [is]; rfl)]
    exact ⟨rfl,rfl⟩
  have here : bald_input_relocations.RelaTables.get (object code kind size table symbols first).relas 1#usize = ok (.Full table) := by
    unfold bald_input_relocations.RelaTables.get object
    rw [get]
    have pick : core.option.Option.copied core.marker.CopyU32 (some 1#u32) = ok (some 1#u32) := rfl
    have fits : (1#usize : Std.Usize) ≤ (few [Relocations.Full table]).len := by
      rw [UScalar.le_equiv,Slice.len_val]
      exact Nat.le_refl 1
    have nz : (1#u32 : Std.U32) ≠ 0#u32 := by decide
    simp only [bind_ok,lift,pick,core.option.Option.unwrap_or,ite_eq_right nz,wide,ite_eq_left fits,less,wraps]
    rfl
  have none_ : core.slice.Slice.is_empty (object code kind size table symbols first).lazy_relas = ok true := rfl
  unfold bald_input_types.ObjectFile.relas_for bald_input_types.ObjectFile.lazy_relas_for
  simp only [none_,here,ite_true,bind_ok]

theorem bytes_are (long : code.val.length = size.val) : bald_input_types.ObjectFile.section_bytes (object code kind size table symbols first) 1#usize = ok (.Ok code) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr) (object code kind size table symbols first).sections 1#usize = ok (some (header 1#u32 kind size)) := rfl
  have raw : (object code kind size table symbols first).decompressed = none := rfl
  have start : (UScalar.cast .Usize 0#u64 : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have width : (UScalar.cast .Usize size : Std.Usize).val = size.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := code.property; rw [← long]; scalar_tac)
  have most := code.property
  obtain ⟨e,sum,wraps,is⟩ : ∃ e : Std.Usize, 0#usize + (UScalar.cast .Usize size : Std.Usize) = ok e ∧
      Std.Usize.wrapping_add 0#usize (UScalar.cast .Usize size) = e ∧ e.val = size.val := by
    obtain ⟨z,run,wraps,is⟩ := Straight.plusSize 0#usize (UScalar.cast .Usize size) (by rw [width]; scalar_tac)
    exact ⟨z,run,wraps,by rw [is,width]; simp⟩
  obtain ⟨t,run,same⟩   := Scan.Forms.cut code 0#usize e (by rw [is]; simp) (by rw [is,long])
  have : t = code := by
    have : nats t = nats code := by rw [same,is,← long]; simp [nats]
    exact Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) this)
  unfold bald_input_types.ObjectFile.section_bytes bald_input_types.stored
  simp only [raw,get,bind_ok,header,lift,start,sum,wraps]
  rw [show (object code kind size table symbols first).data = code from rfl,run,this]
  split
  · rename_i no; exact absurd no (by decide)
  · rename_i no; exact absurd no (by decide)
  · simp only [bind_ok,Bool.false_eq_true,ite_false]

/-- The file in a link: a library, or a program at fixed addresses. -/
def file (obj : bald_input_types.ObjectFile (σ := Toy)) (kind : Std.U64) (library ifuncs : Bool) (globals : Slice bald_input_types.GlobalId) (flags : Slice Std.U8)
    (table : alloc.vec.Vec (bald_resolve_types.Global (σ := Toy))) : FileCx (σ := Toy) := by
  constructor
  case common => exact { common with
    section_flags := few [kind], pic := library, shared := library, has_ifuncs := ifuncs, global_flags := flags, resolution := { names with globals := table } }
  case obj => exact obj
  case globals => exact globals
  case global_flags => exact flags
  case shared => exact library
  case has_ifuncs => exact ifuncs
  case file => exact 0#u32


variable {library ifuncs : Bool} {globals : Slice bald_input_types.GlobalId} {flags : Slice Std.U8} {names_ : alloc.vec.Vec (bald_resolve_types.Global (σ := Toy))}

/-- The section as the scan reads it. -/
def text (code : Slice Std.U8) (kind : Std.U64) : X86Section := ⟨code,kind &&& 4#u64 != 0#u64,kind &&& 1#u64 != 0#u64⟩

theorem text_is (x : X86 (σ := Toy)) (long : code.val.length = size.val) (some_ : table.val ≠ []) :
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x (file (object code kind size table symbols first) kind library ifuncs globals flags names_) 1#usize (.Full table) = ok (.Ok (text code kind)) := by
  have full : Relocations.is_empty (.Full table) = ok false := by
    obtain ⟨n,run,is⟩ := Scan.Static.len_exact (.Full table)
    unfold Relocations.is_empty
    simp only [run,bind_ok]
    have : n ≠ 0#usize := fun e => some_ (List.length_eq_zero_iff.mp (by rw [e] at is; exact is.symm))
    simp [this]
  have held_ : bald_input_types.ObjectFile.section_bytes (file (object code kind size table symbols first) kind library ifuncs globals flags names_).obj 1#usize = ok (.Ok code) := bytes_are long
  have head : Slice.index_usize (file (object code kind size table symbols first) kind library ifuncs globals flags names_).obj.sections 1#usize = ok (header 1#u32 kind size) := rfl
  have runs : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by simp only [bald_elf_types.SHF_EXECINSTR]; rw [Straight.shl _ _ (by decide)]; rfl
  have writes : bald_elf_types.SHF_WRITE = ok 1#u64 := by simp only [bald_elf_types.SHF_WRITE]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
  simp only [full,held_,head,runs,writes,lift,bind_ok,Bool.false_eq_true,ite_false,core.result.Result.Insts.CoreOpsTry.branch]
  unfold text
  change (if (kind &&& 1#u64 != 0#u64) = true then _ else _) = _
  split
  · rename_i w; rw [w]; rfl
  · rename_i w; rw [show (kind &&& 1#u64 != 0#u64) = false from Bool.eq_false_iff.mpr w]; rfl

/-- The section goes into the only output section, so `Part` is about its loop. -/
theorem part_of (x : X86 (σ := Toy)) (long : code.val.length = size.val) (some_ : table.val ≠ []) (loads : kind &&& 2#u64 ≠ 0#u64) (nonzero : size ≠ 0#u64)
    {uses : Nat → List (Id × ImportKind)} {new : Nat → List GotEntry} {left : Nat → Bool} {named stub : Nat → List GotTarget}
    (loop : ∀ a k, Honest a → Room a (count (.Full table) + k) → ∃ b, scan_relocations ifuncs (target (σ := Toy)) x
      (file (object code kind size table symbols first) kind library ifuncs globals flags names_) 1#usize (.Full table) true (text code kind) a = ok (.Ok (),x,text code kind,b) ∧
        Grows (whole (.Full table) uses) (whole (.Full table) new) (whole (.Full table) (fields 1 left)) (whole (.Full table) named) (whole (.Full table) stub) k a b) :
    Part x (file (object code kind size table symbols first) kind library ifuncs globals flags names_) 0#u32 (.Full table) (text code kind) 1#usize 4294967295#u32 (header 1#u32 kind size) uses new left named stub where
  get := rfl
  header := rfl
  frames e := absurd e (by decide)
  output _ _ _ := by
    have found : PlacementTarget.output_section 4294967295#u32 = ok (some 0#u32) := by
      unfold PlacementTarget.output_section
      simp only [PlacementTarget.MERGE,show (4294967295#u32 : Std.U32) > 2#u32 by decide,ite_true,lift,bind_ok,bald_layout_merge_types.OutputSectionId.from_u32]
      rfl
    refine ⟨0#usize,kind,?_,rfl,fun h => absurd ?_ loads⟩
    · unfold PlacementTarget.output_index
      have yes : massert (core.option.Option.is_some (some (0#u32))) = ok () := Straight.holds _ rfl
      simp only [found,yes,lift,bind_ok]
      exact congrArg ok (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; exact Nat.zero_mod _))
    · have : kind &&& kind = kind := UScalar.eq_of_val_eq (by simp)
      change kind &&& kind &&& 2#u64 = 0#u64 at h
      rwa [this] at h
  dropped h := by rcases h with h | h <;> exact absurd h (by decide)
  relocations := table_is
  bytes := text_is x long some_
  filled := .inl nonzero
  loop _ := loop


end

/-! ## The library -/

namespace Library

def code : Slice Std.U8 := few [0xE8#u8,0#u8,0#u8,0#u8,0#u8,0x48#u8,0x8B#u8,5#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
/-- R_X86_64_PLT32 against `f`, and R_X86_64_GOTPCREL and R_X86_64_64 against `v` -/
def table : Slice bald_elf_abi.Rela := few [⟨1#u64,4294967300#u64,(-4)#i64⟩,⟨8#u64,8589934601#u64,(-4)#i64⟩,⟨12#u64,8589934593#u64,0#i64⟩]
def symbols : Slice bald_elf_abi.Sym := few [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨3#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]

def cx : FileCx (σ := Toy) := file (object code 7#u64 20#u64 table symbols 1#usize) 7#u64 true false (few [0#u32,1#u32]) (few [1#u8,1#u8])
  (.from [ScanHeardWitness.resolved .DeferredUndef,ScanHeardWitness.resolved .DeferredUndef] (by simp; scalar_tac))

def uses (i : Nat) : List (Id × ImportKind) := if i = 0 then [(0#u32,.PltCall)] else if i = 1 then [(1#u32,slotUse 9)] else if i = 2 then [(1#u32,.AbsRef)] else []
def new (i : Nat) : List GotEntry := if i = 1 then [slotOf 1#u32 9] else []

theorem names_f {r : bald_elf_abi.Rela} (h : (row r).symbol = 1) : Names cx r 0#u32 := by
  intro si e
  rw [global_exact,e,h]; rfl
theorem names_v {r : bald_elf_abi.Rela} (h : (row r).symbol = 2) : Names cx r 1#u32 := by
  intro si e
  rw [global_exact,e,h]; rfl
theorem shared_f : Shared cx 0#u32 := ⟨1#u8,rfl,by decide,by decide,by decide⟩
theorem shared_v : Shared cx 1#u32 := ⟨1#u8,rfl,by decide,by decide,by decide⟩

theorem rows (x : X86 (σ := Toy)) : LibraryRows x cx (text code 7#u64) (.Full table) (header 1#u32 7#u64 20#u64) uses new (fun i => decide (i = 2)) (fun _ => []) (fun _ => []) := by
  intro i r get
  have at_ : table.val[i.val]? = some r := got get
  have three : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
    have : i.val < 3 := (List.getElem?_eq_some_iff.mp at_).choose
    omega
  refine ⟨false,?_,.inl ?_,rfl,rfl⟩
  · rcases three with h | h | h <;> rw [h] at at_ ⊢ <;> cases at_ <;> decide +kernel
  · rcases three with h | h | h <;> rw [h] at at_ ⊢ <;> cases at_
    · exact .address (names_f (by decide +kernel)) shared_f (by decide +kernel)
    · exact .slot (names_v (by decide +kernel)) shared_v (by decide +kernel) (by decide +kernel) (fun no => absurd (by decide +kernel) no)
    · exact .address (names_v (by decide +kernel)) shared_v (by decide +kernel)


theorem dso : Dso cx where
  known g m := by
    change g ∈ [0#u32,1#u32] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> decide
  named g m := by
    change g ∈ [0#u32,1#u32] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> decide
  shared := rfl
  pic := rfl
  machine := rfl
  direct := rfl

/-- The options, with the table of classes for a library. -/
noncomputable def x : X86 (σ := Toy) := ⟨0#u32,ScanHeardWitness.options,(Scan.Classes.every_table false true true false).choose⟩

noncomputable def run : Run Toy where
  x := x
  cx := cx
  places := 0#u32
  sections := ⟨1#usize,2#usize⟩
  start := demands_
  rows _ := .Full table
  text _ := text code 7#u64
  uses _ := uses
  new _ := new
  left _ i := decide (i = 2)
  named _ _ := []
  stub _ _ := []

theorem one {i : Std.Usize} (low : 1 ≤ i.val) (high : i.val < 2) : i = 1#usize := UScalar.eq_of_val_eq (by simp; omega)

theorem ready : run.Ready where
  once := rfl
  all := ⟨⟨0#usize,3#usize⟩,rfl,by decide,by decide⟩
  parts i low high := by
    obtain rfl := one low high
    refine ⟨_,_,part_of x (by decide) (by decide) (by decide) (by decide) fun a k honest room => ?_⟩
    exact library_section x rfl rfl false (Scan.Classes.every_table false true true false).choose_spec.1 cx (fun _ h => by cases h) dso rfl 1#usize (text code 7#u64) (.Full table)
      (header 1#u32 7#u64 20#u64) rfl (by decide) ⟨by decide,by decide⟩ uses new (fun i => decide (i = 2)) (fun _ => []) (fun _ => []) (rows x) a honest k room
  honest := fun _ h => by cases h
  room := by
    change Room demands_ 6
    constructor <;> (simp only [demands_,noted,called,stubs]; simp; scalar_tac)


/-! The same link as the reference sees it -/

def section_ : Contribution := ⟨1,".text",1,7,1,20,0,0,⟨#[0xE8,0,0,0,0,0x48,0x8B,5,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
  #[⟨1,4,1,-4,none,none⟩,⟨8,9,2,-4,none,none⟩,⟨12,1,2,0,none,none⟩]⟩
def input : SystemLink.ObjectFile := { (default : SystemLink.ObjectFile) with
  machine := .x86
  sections := #[default,section_]
  symbols := #[default,⟨"f",1,0,0,.undefined,0,0,0⟩,⟨"v",1,0,0,.undefined,0,0,0⟩] }
def p : Selection where
  options := {kind := .shared}
  atoms := #[⟨0,section_⟩]
  link := ⟨{files := #[input], globals := #[{«name» := "f"},{«name» := "v"}], names := #[#[none,some 0,some 1]], dropped := #[{}]},#[2]⟩

/-- A PLT entry for `f`, a word of the GOT for `v`, and the word of the section. -/
def tables : SlotTables := { words := [(.address,1)], calls := [0], filled := [((0,1),12)] }
def key : GotTarget → Key
  | .Global g => g.val
  | .Local _ s => 2 + s.val
def field (id : bald_input_types.SectionRelocationId) : SystemLink.Meaning.Section × Nat := ((0,1),[1,8,12].getD id.relocation.val 0)

theorem filed (b : Demands) (ends : run.Ends b) : Filed tables p key field (fun _ => False) b := by
  have h := ready.notes ends
  constructor
  · intro g m
    rcases (h.uses _).mp m with m | m
    · cases m
    · change _ ∈ [((0#u32 : Id),ImportKind.PltCall),(1#u32,.Got),(1#u32,.AbsRef)] at m
      simp only [List.mem_cons,Prod.mk.injEq,reduceCtorEq,and_true,and_false,List.not_mem_nil,or_false] at m
      subst m
      exact .inl (by decide)
  · intro g m
    rcases (h.uses _).mp m with m | m
    · cases m
    · change _ ∈ [((0#u32 : Id),ImportKind.PltCall),(1#u32,.Got),(1#u32,.AbsRef)] at m
      simp at m
  · intro e m q is
    rw [h.got] at m
    change e ∈ [GotEntry.Addr (.Global 1#u32)] at m
    obtain rfl := List.mem_singleton.mp m
    cases is
    decide
  · intro y m
    rw [h.ifuncs] at m
    cases m
  · intro id m
    rw [h.words] at m
    change id ∈ [ident 1 2] at m
    obtain rfl := List.mem_singleton.mp m
    exact .inl (by decide)

theorem names_only {r : bald_elf_abi.Rela} {g h : Id} (is : Names cx r g) (names : Names cx r h) : h = g := by
  obtain ⟨u,_,vu⟩ := symbol r
  obtain ⟨si,vi⟩ : ∃ si : Std.Usize, si.val = (row r).symbol := ⟨Std.Usize.ofNat (row r).symbol (by have := u.hBounds; scalar_tac),by simp⟩
  have := (is si vi).symm.trans (names si vi)
  simpa using this.symm

theorem same (r : bald_elf_abi.Rela) (n : Nat) (lt : n < 3) (at_ : table.val[n]? = some r) : Same p ⟨0,section_⟩ n (text code 7#u64) r := by
  have three : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  refine ⟨?_,?_,?_,fun i => ?_,rfl⟩
  · rcases three with rfl | rfl | rfl <;> cases at_ <;> decide +kernel
  · rcases three with rfl | rfl | rfl <;> cases at_ <;> decide +kernel
  · rcases three with rfl | rfl | rfl <;> cases at_ <;> decide +kernel
  · by_cases small : i < 20
    · have all : ∀ i < 20, Relr.Elf.bytes (source p ⟨0,section_⟩).data i = (nats (text code 7#u64).bytes)[i]?.getD 0 := by decide +kernel
      exact all i small
    · rw [List.getElem?_eq_none (by change 20 ≤ i; omega)]
      change Relr.Elf.bytes section_.data i = 0
      unfold Relr.Elf.bytes
      rw [dite_eq_right (by change ¬i < 20; omega)]

theorem seen (r : bald_elf_abi.Rela) (n : Nat) (lt : n < 3) (at_ : table.val[n]? = some r) : Agreed p ⟨0,section_⟩ n key (text code 7#u64) cx r := by
  have three : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  have on : bound p (p.link.key 0 (source p ⟨0,section_⟩).relocs[n]!.symbol) = true := by rcases three with rfl | rfl | rfl <;> decide +kernel
  have off : indirect p (p.link.key 0 (source p ⟨0,section_⟩).relocs[n]!.symbol) = false := by rcases three with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨g,names,flag,is⟩ : ∃ g, Names cx r g ∧ (few [1#u8,1#u8]).val[g.val]? = some 1#u8 ∧ key (.Global g) = p.link.key 0 (source p ⟨0,section_⟩).relocs[n]!.symbol := by
    rcases three with rfl | rfl | rfl <;> cases at_
    · exact ⟨0#u32,names_f (by decide +kernel),rfl,by decide +kernel⟩
    · exact ⟨1#u32,names_v (by decide +kernel),rfl,by decide +kernel⟩
    · exact ⟨1#u32,names_v (by decide +kernel),rfl,by decide +kernel⟩
  have own (h : Id) (n' : Names cx r h) : h = g := names_only names n'
  have others (f : Std.U8) (at_ : cx.global_flags.val[g.val]? = some f) : f = 1#u8 := by
    have at_ : (few [1#u8,1#u8]).val[g.val]? = some f := at_
    rw [flag] at at_; exact (Option.some.inj at_).symm
  have here : globalAt cx (row r).symbol = some g := by
    obtain ⟨u,_,vu⟩ := symbol r
    obtain ⟨si,vi⟩ : ∃ si : Std.Usize, si.val = (row r).symbol := ⟨Std.Usize.ofNat (row r).symbol (by have := u.hBounds; scalar_tac),by simp⟩
    have := names si vi
    rw [global_exact,vi] at this
    simpa using this
  refine ⟨same r n lt at_,⟨rfl,fun home => ?_,fun _ _ _ => on,fun h n' m => ?_,fun i => ?_⟩,fun ex => ?_,fun t target => ?_,rfl⟩
  · obtain ⟨u,_,vu⟩ := symbol r
    obtain ⟨si,vi⟩ : ∃ si : Std.Usize, si.val = (row r).symbol := ⟨Std.Usize.ofNat (row r).symbol (by have := u.hBounds; scalar_tac),by simp⟩
    exact absurd (home si g vi (names si vi) 1#u8 flag) (by decide)
  · obtain ⟨f,at_,_,_,_,weak⟩ := m
    rw [own h n'] at at_
    rw [others f at_] at weak
    exact absurd (by decide) weak
  · exact absurd (i.symm.trans off) (by decide)
  · exfalso
    have none_ : ifuncAt cx r = none := by
      have flag' : cx.global_flags.val[g.val]? = some 1#u8 := flag
      simp only [ifuncAt,here,flag',Option.getD_some]
      rfl
    rw [none_] at ex; cases ex
  · rcases target with ⟨h,n',rfl⟩ | ⟨none_,_⟩
    · rw [own h n']; exact is
    · obtain ⟨u,_,vu⟩ := symbol r
      obtain ⟨si,vi⟩ : ∃ si : Std.Usize, si.val = (row r).symbol := ⟨Std.Usize.ofNat (row r).symbol (by have := u.hBounds; scalar_tac),by simp⟩
      have := (names si vi).symm.trans (none_ si vi)
      simp at this

/-- The object has no names, so none is `__tls_get_addr`. -/
theorem no_resolver (n : Nat) : ¬Scan.Static.Resolver cx.obj n := by
  rintro ⟨s,_,b,name_,is⟩
  obtain ⟨c,run,empty⟩ := Scan.Static.name_exact (Slice.new Std.U8) s.st_name
  have : b = c := by have := name_.symm.trans run; simpa using this
  rw [this,empty] at is
  have none_ : nats (Slice.new Std.U8) = [] := rfl
  rw [none_,List.drop_nil,List.takeWhile_nil] at is
  exact absurd is (by decide)

theorem get_row (i : Std.Usize) (r : bald_elf_abi.Rela) (at_ : table.val[i.val]? = some r) : Relocations.get (.Full table) i = ok (some r) := by
  have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) table i = ok (some r) := by rw [← at_]; rfl
  simp only [Relocations.get,found,bind_ok,core.option.Option.copied]

def place (n : Nat) : Std.Usize := if n = 0 then 0#usize else if n = 1 then 1#usize else 2#usize

theorem matched : Matched tables p (fun _ _ => false) ⟨0,section_⟩ key field (fun _ => False) cx 1 (text code 7#u64) (.Full table) (header 1#u32 7#u64 20#u64) new place := by
  have cases_ {n : Nat} (lt : n < (source p ⟨0,section_⟩).relocs.size) : n = 0 ∨ n = 1 ∨ n = 2 := by
    have lt : n < 3 := lt
    omega
  constructor
  · intro n lt
    obtain ⟨r,at_⟩ : ∃ r, table.val[n]? = some r := ⟨_,List.getElem?_eq_getElem (l := table.val) lt⟩
    refine ⟨r,?_,?_,seen r n lt at_,fun some_ => ?_,fun size => ?_,fun h => (no_resolver _ h).elim,fun h => h.elim⟩
    · rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> exact get_row _ _ rfl
    · rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> decide +kernel
    · exfalso
      have h := seen r n lt at_
      have none_ : ifuncAt cx r = none := by
        cases e : ifuncAt cx r with
        | none => rfl
        | some x =>
          have kind := h.kind (by rw [e]; rfl)
          exfalso
          rcases cases_ lt with rfl | rfl | rfl <;> exact absurd kind (by decide +kernel)
      unfold ifuncsOf at some_
      rw [none_] at some_
      split at some_ <;> exact some_ rfl
    · exfalso
      rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> exact absurd size (by decide +kernel)
  · intro n lt i r e _ _
    rcases cases_ lt with rfl | rfl | rfl
    · exact absurd e (by simp [place])
    · exact ⟨0,rfl,UScalar.eq_of_val_eq (by simp [place] at e ⊢; omega)⟩
    · exact ⟨1,rfl,UScalar.eq_of_val_eq (by simp [place] at e ⊢; omega)⟩
  · intro n lt
    rcases cases_ lt with rfl | rfl | rfl <;> decide +kernel
  · intro n lt q is none_
    exfalso
    rcases cases_ lt with rfl | rfl | rfl
    · cases is
    · cases is
      exact none_ _ (List.mem_singleton.mpr rfl) rfl
    · cases is

theorem distant : Distant tables p ⟨0,section_⟩ x cx (.Full table) place where
  pic := rfl
  fixed := rfl
  near n lt _ := by
    have three : n = 0 ∨ n = 1 ∨ n = 2 := by
      have lt : n < 3 := lt
      omega
    rcases three with rfl | rfl | rfl <;> decide +kernel
  binds n lt r _ g names own _ := by
    have three : n = 0 ∨ n = 1 ∨ n = 2 := by
      have lt : n < 3 := lt
      omega
    rcases three with rfl | rfl | rfl <;> decide +kernel

/-- **Bald's slots are enough for the library.** -/
theorem library_enough : (∃ b, run.Ends b) ∧ SystemLink.Stages.Slots.Enough p (tables.slots p) (fun _ _ => false) (fun _ => true) := by
  obtain ⟨ends,all⟩ := link_enough (fun _ : Unit => run) (fun _ => ready) (fun _ => ()) (fun _ => true)
  refine ⟨ends (),all tables p key (fun _ => field) (fun _ _ => False) (fun _ _ => false) (fun _ => filed) fun a m _ => ⟨1,by decide,by decide,_,place,?_,.inr ⟨rfl,rows x,?_⟩⟩⟩
  · obtain rfl : a = ⟨0,section_⟩ := by change a ∈ (#[⟨0,section_⟩] : Array Atom) at m; simpa using m
    exact matched
  · obtain rfl : a = ⟨0,section_⟩ := by change a ∈ (#[⟨0,section_⟩] : Array Atom) at m; simpa using m
    exact distant

#print axioms library_enough
end Library

/-! ## The program -/

namespace Executable

def code : Slice Std.U8 := few [0x48#u8,0x8D#u8,5#u8,0#u8,0#u8,0#u8,0#u8,0xE8#u8,0#u8,0#u8,0#u8,0#u8,0xC3#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
/-- R_X86_64_PC32 and R_X86_64_PLT32 against the IFUNC `f`, and R_X86_64_64 against the variable `d` -/
def table : Slice bald_elf_abi.Rela := few [⟨3#u64,4294967298#u64,(-4)#i64⟩,⟨8#u64,4294967300#u64,(-4)#i64⟩,⟨16#u64,8589934593#u64,0#i64⟩]
def symbols : Slice bald_elf_abi.Sym := few [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,10#u8,0#u8,1#u16,12#u64,1#u64⟩,⟨3#u32,1#u8,0#u8,1#u16,16#u64,8#u64⟩]

def cx : FileCx (σ := Toy) := file (object code 7#u64 24#u64 table symbols 3#usize) 7#u64 false true (few []) (few []) (alloc.vec.Vec.new _)

def f : GotTarget := .Local 0#u32 1#u32
def named (i : Nat) : List GotTarget := if i < 2 then [f] else []

theorem no_global {g : Id} {r : bald_elf_abi.Rela} (names : Names cx r g) : False := by
  obtain ⟨u,_,vu⟩ := symbol r
  obtain ⟨si,vi⟩ : ∃ si : Std.Usize, si.val = (row r).symbol := ⟨Std.Usize.ofNat (row r).symbol (by have := u.hBounds; scalar_tac),by simp⟩
  have := names si vi
  rw [global_exact] at this
  unfold globalAt at this
  split at this
  · have none_ : cx.globals.val = [] := rfl
    rw [none_] at this
    simp at this
  · simp at this

theorem home (n : Nat) : Home cx n := by
  intro si g _ is
  rw [global_exact] at is
  unfold globalAt at is
  split at is
  · have none_ : cx.globals.val = [] := rfl
    rw [none_] at is
    simp at is
  · simp at is

theorem three {i : Std.Usize} {r} (get : Relocations.get (.Full table) i = ok (some r)) : table.val[i.val]? = some r ∧ (i.val = 0 ∨ i.val = 1 ∨ i.val = 2) := by
  have at_ : table.val[i.val]? = some r := got get
  have : i.val < 3 := (List.getElem?_eq_some_iff.mp at_).choose
  exact ⟨at_,by omega⟩

theorem asked (i : Std.Usize) (r) (get : Relocations.get (.Full table) i = ok (some r)) : (row r).offset ≤ 24 ∧ (row r).code ∈ plain ∧ (row r).code ∉ alone ∧
    decide (i.val = 2) = decide ((row r).code = 1) ∧ named i.val = ifuncsOf cx r ∧ named i.val = stubsOf cx (header 1#u32 7#u64 24#u64) r := by
  obtain ⟨at_,h | h | h⟩ := three get <;> rw [h] at at_ ⊢ <;> cases at_ <;>
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by rfl,by rfl⟩

theorem rows : ProgramRows false cx (text code 7#u64) (.Full table) (header 1#u32 7#u64 24#u64) (fun _ => []) (fun _ => []) (fun _ => 0#usize) (fun i => decide (i = 2)) named named where
  asked i r get _ := by
    obtain ⟨_,plain_,other,left,a,b⟩ := asked i r get
    exact ⟨by simp,.inl ⟨left,.own (home _) (fun no => absurd no other) (.inl plain_)⟩,a,b⟩
  quiet i h := by cases h

/-- The options, with the table of classes for a program at fixed addresses. -/
noncomputable def x : X86 (σ := Toy) := ⟨0#u32,ScanHeardWitness.options,(Scan.Classes.every_table false false true false).choose⟩

noncomputable def run : Run Toy where
  x := x
  cx := cx
  places := 0#u32
  sections := ⟨1#usize,2#usize⟩
  start := demands_
  rows _ := .Full table
  text _ := text code 7#u64
  uses _ _ := []
  new _ _ := []
  left _ i := decide (i = 2)
  named _ := named
  stub _ := named

theorem ready : run.Ready where
  once := rfl
  all := ⟨⟨0#usize,3#usize⟩,rfl,by decide,by decide⟩
  parts i low high := by
    obtain rfl := Library.one low high
    refine ⟨_,_,part_of x (by decide) (by decide) (by decide) (by decide) fun a k honest room => ?_⟩
    refine program_section x rfl rfl rfl false (Scan.Classes.every_table false false true false).choose_spec.1 cx (fun h => by cases h) ⟨rfl,rfl,fun g m => (by cases m),fun g m => (by cases m)⟩
      rfl rfl 1#usize (text code 7#u64) (.Full table) (header 1#u32 7#u64 24#u64) rfl (by decide) ⟨by decide,by decide⟩ ?_ (fun _ => []) (fun _ => []) (fun _ => 0#usize)
      (fun i => decide (i = 2)) named named (fun i r get _ => ?_) (fun _ h => by cases h) a honest k room
    · change 24 + 32 ≤ Std.Usize.max; scalar_tac
    obtain ⟨inside,plain_,other,left,a,b⟩ := asked i r get
    exact ⟨inside,(fun h => by cases h),(fun h => by cases h),.inl ⟨left,.own (home _) (fun no => absurd no other) (.inl plain_)⟩,a,b⟩
  honest := fun _ h => by cases h
  room := by
    change Room demands_ 6
    constructor <;> (simp only [demands_,noted,called,stubs]; simp; scalar_tac)

/-! The same link as the reference sees it -/

def section_ : Contribution := ⟨1,".text",1,7,1,24,0,0,⟨#[0x48,0x8D,5,0,0,0,0,0xE8,0,0,0,0,0xC3,0,0,0,0,0,0,0,0,0,0,0]⟩,
  #[⟨3,2,1,-4,none,none⟩,⟨8,4,1,-4,none,none⟩,⟨16,1,2,0,none,none⟩]⟩
def input : SystemLink.ObjectFile := { (default : SystemLink.ObjectFile) with
  machine := .x86
  sections := #[default,section_]
  symbols := #[default,⟨"f",0,10,0,.inside 1,12,1,0⟩,⟨"d",0,1,0,.inside 1,16,8,0⟩] }
def p : Selection where
  options := {}
  atoms := #[⟨0,section_⟩]
  link := ⟨{files := #[input], names := #[#[none,none,none]], dropped := #[{}]},#[0]⟩

/-- A PLT entry for the IFUNC, which is its address too. -/
def tables : SlotTables := { ifuncs := .ofLists [(1,0)] [1] fun _ => true }
def key : GotTarget → Key
  | .Global _ => 0
  | .Local _ s => s.val
def field (id : bald_input_types.SectionRelocationId) : SystemLink.Meaning.Section × Nat := ((0,1),[3,8,16].getD id.relocation.val 0)
/-- The address of `d` is known when linking. -/
def constant (id : bald_input_types.SectionRelocationId) : Prop := id.relocation.val = 2

theorem filed (b : Demands) (ends : run.Ends b) : Filed tables p key field constant b := by
  have h := ready.notes ends
  constructor
  · intro g m
    rcases (h.uses _).mp m with m | m <;> cases m
  · intro g m
    rcases (h.uses _).mp m with m | m <;> cases m
  · intro e m q is
    rw [h.got] at m
    cases m
  · intro y m
    rw [h.ifuncs] at m
    have m : y ∈ [f,f] := m
    obtain rfl : y = f := by simpa using m
    exact SystemLink.Stages.Ifunc.Table.allocated (i := 0) rfl (by decide) rfl fun _ => rfl
  · intro id m
    rw [h.words] at m
    change id ∈ [ident 1 2] at m
    obtain rfl := List.mem_singleton.mp m
    exact .inr (show (ident 1 2).relocation.val = 2 by decide)

theorem get_row (i : Std.Usize) (r : bald_elf_abi.Rela) (at_ : table.val[i.val]? = some r) : Relocations.get (.Full table) i = ok (some r) := by
  have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) table i = ok (some r) := by rw [← at_]; rfl
  simp only [Relocations.get,found,bind_ok,core.option.Option.copied]

def place (n : Nat) : Std.Usize := if n = 0 then 0#usize else if n = 1 then 1#usize else 2#usize

theorem cases_ {n : Nat} (lt : n < (source p ⟨0,section_⟩).relocs.size) : n = 0 ∨ n = 1 ∨ n = 2 := by
  have lt : n < 3 := lt
  omega

theorem same (r : bald_elf_abi.Rela) (n : Nat) (lt : n < (source p ⟨0,section_⟩).relocs.size) (at_ : table.val[n]? = some r) : Same p ⟨0,section_⟩ n (text code 7#u64) r := by
  refine ⟨?_,?_,?_,fun i => ?_,rfl⟩
  · rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> decide +kernel
  · rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> decide +kernel
  · rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> decide +kernel
  · by_cases small : i < 24
    · have all : ∀ i < 24, Relr.Elf.bytes (source p ⟨0,section_⟩).data i = (nats (text code 7#u64).bytes)[i]?.getD 0 := by decide +kernel
      exact all i small
    · rw [List.getElem?_eq_none (by change 24 ≤ i; omega)]
      change Relr.Elf.bytes section_.data i = 0
      unfold Relr.Elf.bytes
      rw [dite_eq_right (by change ¬i < 24; omega)]

theorem seen (r : bald_elf_abi.Rela) (n : Nat) (lt : n < (source p ⟨0,section_⟩).relocs.size) (at_ : table.val[n]? = some r) : Agreed p ⟨0,section_⟩ n key (text code 7#u64) cx r := by
  have off : bound p (p.link.key 0 (source p ⟨0,section_⟩).relocs[n]!.symbol) = false := by rcases cases_ lt with rfl | rfl | rfl <;> decide +kernel
  refine ⟨same r n lt at_,⟨rfl,fun _ => off,fun _ n' _ => (no_global n').elim,fun _ n' _ => (no_global n').elim,fun i => ⟨rfl,?_⟩⟩,fun some_ => ?_,fun t target => ?_,rfl⟩
  · rcases cases_ lt with rfl | rfl | rfl
    · cases at_; rfl
    · cases at_; rfl
    · exact absurd i (by decide +kernel)
  · rcases cases_ lt with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · cases at_; cases some_
  · rcases target with ⟨_,n',_⟩ | ⟨_,u,vu,rfl⟩
    · exact (no_global n').elim
    · change u.val = _
      rw [vu]
      rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> decide +kernel

theorem matched : Matched tables p (fun _ _ => false) ⟨0,section_⟩ key field constant cx 1 (text code 7#u64) (.Full table) (header 1#u32 7#u64 24#u64) (fun _ => []) place := by
  constructor
  · intro n lt
    obtain ⟨r,at_⟩ : ∃ r, table.val[n]? = some r := ⟨_,List.getElem?_eq_getElem (l := table.val) lt⟩
    refine ⟨r,?_,?_,seen r n lt at_,fun _ => ?_,fun size => ?_,fun h => ?_,fun h => ?_⟩
    · rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> exact get_row _ _ rfl
    · rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> decide +kernel
    · rcases cases_ lt with rfl | rfl | rfl <;> decide +kernel
    · exfalso
      rcases cases_ lt with rfl | rfl | rfl <;> cases at_ <;> exact absurd size (by decide +kernel)
    · exfalso
      obtain ⟨s,_,b,name_,is⟩ := h
      obtain ⟨c,run,empty⟩ := Scan.Static.name_exact (Slice.new Std.U8) s.st_name
      have : b = c := by have := name_.symm.trans run; simpa using this
      have none_ : nats (Slice.new Std.U8) = [] := rfl
      rw [this,empty,none_,List.drop_nil,List.takeWhile_nil] at is
      exact absurd is (by decide)
    · rcases cases_ lt with rfl | rfl | rfl
      · exact absurd (show (ident 1 0).relocation.val = 2 from h) (by decide)
      · exact absurd (show (ident 1 1).relocation.val = 2 from h) (by decide)
      · cases at_
        refine ⟨by decide +kernel,?_⟩
        unfold Settled
        rw [ite_eq_right (by decide +kernel),ite_eq_right (by decide +kernel)]
        decide +kernel
  · intro n lt i r e _ _
    rcases cases_ lt with rfl | rfl | rfl
    · exact absurd e (by simp [place])
    · exact ⟨0,rfl,UScalar.eq_of_val_eq (by simp [place] at e ⊢; omega)⟩
    · exact ⟨1,rfl,UScalar.eq_of_val_eq (by simp [place] at e ⊢; omega)⟩
  · intro n lt
    rcases cases_ lt with rfl | rfl | rfl <;> decide +kernel
  · intro n lt q is _
    exfalso
    rcases cases_ lt with rfl | rfl | rfl <;> cases is

/-- **Bald's slots are enough for the program.** -/
theorem program_enough : (∃ b, run.Ends b) ∧ SystemLink.Stages.Slots.Enough p (tables.slots p) (fun _ _ => false) (fun _ => true) := by
  obtain ⟨ends,all⟩ := link_enough (fun _ : Unit => run) (fun _ => ready) (fun _ => ()) (fun _ => true)
  refine ⟨ends (),all tables p key (fun _ => field) (fun _ => constant) (fun _ _ => false) (fun _ => filed) fun a m _ => ⟨1,by decide,by decide,_,place,?_,.inl ⟨rfl,_,rows⟩⟩⟩
  obtain rfl : a = ⟨0,section_⟩ := by change a ∈ (#[⟨0,section_⟩] : Array Atom) at m; simpa using m
  exact matched

#print axioms program_enough
end Executable

end EnoughExample
