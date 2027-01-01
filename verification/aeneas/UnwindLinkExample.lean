import MachoLinkExampleParts
import UnwindSuits
import RunForward

/-! Bald's side of the small link in `MachoLinkExample`: two objects with three functions, of which one needs `__eh_frame` and one has a
personality function from a library and an exception table. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open bald_macho_types (RelocationInfo Nlist64)
open bald_macho_input (MachoObject MachoSection)
open bald_macho_core (OutSec Placement)
open MachoLink (Function ObjectFile Section Pieces)
open MachoLink.Bald (Held Parts Pointers Object Sits)
open MachoLink.Small
open UnwindHeld UnwindObject UnwindWhole UnwindFields UnwindSuits
set_option linter.unusedSimpArgs false
open UnwindPerson (Keyed)
open PartialLoop (bound)
namespace UnwindLinkExample
set_option maxRecDepth 100000

/-- A short list as a slice, and as a vector. -/
def slice {α : Type} (l : List α) (h : l.length ≤ 1000 := by decide +kernel) : Slice α := .from l (Nat.le_trans h (by have := Std.Usize.bounds_eq; scalar_tac))
def vec {α : Type} (l : List α) (h : l.length ≤ 1000 := by decide +kernel) : alloc.vec.Vec α := ⟨slice l h⟩
@[simp] theorem slice_val {α : Type} (l : List α) (h) : (slice l h).val = l := Slice.from_val _ _
@[simp] theorem vec_val {α : Type} (l : List α) (h) : (vec l h).val = l := Slice.from_val _ _

theorem here {α : Type} [Inhabited α] {l : List α} {k : Nat} (h : k < l.length) : l[k]? = some l[k]! := by rw [getElem!_pos l k h]; exact List.getElem?_eq_getElem h
theorem here_ {α : Type} [Inhabited α] {l : Array α} {k : Nat} (h : k < l.size) : l[k]? = some l[k]! := by rw [getElem!_pos l k h]; exact Array.getElem?_eq_getElem h
def reloc (offset : Std.I32) (info : Std.U32) : RelocationInfo := ⟨offset,info⟩
def sect (segname sectname : Str) (addr size : Std.U64) (offset flags align : Std.U32) (index : Std.U32) (relocs : List RelocationInfo) (h : relocs.length ≤ 1000 := by decide +kernel) : MachoSection :=
  { segname, sectname, addr, size, offset, align_pow2 := align, alignment_offset := 0#u64, flags, input_section := index, relocs := vec relocs h, extras := none }
def symbol (type sect : Std.U8) (value : Std.U64) : Nlist64 := ⟨0#u32,type,sect,0#u16,value⟩
/-- An object of Bald. Nothing here looks at the other fields. -/
def object (called : String) (data : List Std.U8) (sections : List MachoSection) (symbols : List Nlist64) (home : List Std.U32) (hd : data.length ≤ 1000 := by decide +kernel)
    (hs : sections.length ≤ 1000 := by decide +kernel) (hy : symbols.length ≤ 1000 := by decide +kernel) (hh : home.length ≤ 1000 := by decide +kernel) : MachoObject :=
  { copy_hashes := none, «name» := called, data := slice data hd, cputype := 16777223#i32, cpusubtype := 3#i32, flags := 0x2000#u32, layout_order := 0#u32, platform := 1#u8,
    minimum_os := 0xd0000#u32, has_weak_definitions := false, lto_generated := false, lto_mtime := 0#u32, lto_weak_losers := none, outranked := false, sections := vec sections hs, symbols := vec symbols hy,
    references := (), has_indirect_symbols := false, sym_name_lens := slice [], sym_name_starts := slice [], sym_name_hashes := slice [], linker_options := vec [],
    optimization_hints := vec [], data_in_code := (0#u32,0#u32), sym_sect := vec home hh, strtab_off := 0#usize, strtab_len := 0#usize }

/-- The contents of the sections, one after another. -/
def mainData : List Std.U8 := [85#u8,72#u8,137#u8,229#u8,232#u8,0#u8,0#u8,0#u8,0#u8,232#u8,0#u8,0#u8,0#u8,0#u8,93#u8,195#u8,80#u8,88#u8,195#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,4#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,82#u8,0#u8,1#u8,120#u8,16#u8,1#u8,16#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8,36#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,136#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,65#u8,14#u8,16#u8,134#u8,2#u8,67#u8,13#u8,6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,68#u8,0#u8,0#u8,0#u8,112#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,3#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,65#u8,14#u8,16#u8,46#u8,0#u8,0#u8,0#u8]
def main0 : MachoSection := sect (toStr "__TEXT") (toStr "__text") 0#u64 19#u64 0#u32 2147484672#u32 0#u32 0#u32 [reloc 10#i32 754974722#u32,reloc 5#i32 754974723#u32]
def main1 : MachoSection := sect (toStr "__LD") (toStr "__compact_unwind") 24#u64 64#u64 19#u32 33554432#u32 3#u32 1#u32 [reloc 32#i32 100663297#u32,reloc 0#i32 100663297#u32]
def main2 : MachoSection := sect (toStr "__TEXT") (toStr "__eh_frame") 88#u64 96#u64 83#u32 1744830475#u32 3#u32 2#u32 []
def mainObject : MachoObject := object "main.o" mainData [main0,main1,main2] [symbol 15#u8 1#u8 0#u64,symbol 15#u8 1#u8 16#u64,symbol 1#u8 0#u8 0#u64,symbol 1#u8 0#u8 0#u64] [0#u32,0#u32,0#u32,0#u32]

/-- The contents of the sections, one after another. -/
def workData : List Std.U8 := [85#u8,72#u8,137#u8,229#u8,93#u8,195#u8,255#u8,255#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,65#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,8#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,80#u8,76#u8,82#u8,0#u8,1#u8,120#u8,16#u8,7#u8,155#u8,4#u8,0#u8,0#u8,0#u8,16#u8,16#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8,44#u8,0#u8,0#u8,0#u8,36#u8,0#u8,0#u8,0#u8,168#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,8#u8,159#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,65#u8,14#u8,16#u8,134#u8,2#u8,67#u8,13#u8,6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def work0 : MachoSection := sect (toStr "__TEXT") (toStr "__text") 0#u64 6#u64 0#u32 2147484672#u32 0#u32 0#u32 []
def work1 : MachoSection := sect (toStr "__TEXT") (toStr "__gcc_except_tab") 8#u64 4#u64 6#u32 0#u32 2#u32 1#u32 []
def work2 : MachoSection := sect (toStr "__LD") (toStr "__compact_unwind") 16#u64 32#u64 10#u32 33554432#u32 3#u32 2#u32 [reloc 24#i32 100663298#u32,reloc 16#i32 234881025#u32,reloc 0#i32 100663297#u32]
def work3 : MachoSection := sect (toStr "__TEXT") (toStr "__eh_frame") 48#u64 80#u64 42#u32 1744830475#u32 3#u32 3#u32 [reloc 19#i32 1291845633#u32]
def workObject : MachoObject := object "work.o" workData [work0,work1,work2,work3] [symbol 15#u8 1#u8 0#u64,symbol 1#u8 0#u8 0#u64] [0#u32,0#u32]

def out (seg called : String) (flags : Std.U32) (align : Std.U32) (size addr : Std.U64) (offset : Std.U32) (parts : List (bald_macho_ids.AtomId × Std.U64)) (h : parts.length ≤ 1000 := by decide +kernel) : OutSec :=
  { segname := seg, sectname := called, flags, align_pow2 := align, extent := ⟨size,0#u64⟩, addr, offset, zerofill := false, reserved1 := 0#u32, reserved2 := 0#u32, parts := vec parts h }
def out0 : OutSec := out "__TEXT" "__text" 2147484672#u32 0#u32 25#u64 4294968488#u64 1192#u32 [(⟨0#u32,0#u32⟩,0#u64),(⟨1#u32,0#u32⟩,19#u64)]
def out1 : OutSec := out "__TEXT" "__stubs" 2147484680#u32 2#u32 6#u64 4294968516#u64 1220#u32 []
def out2 : OutSec := out "__TEXT" "__eh_frame" 1744830475#u32 3#u32 176#u64 4294968528#u64 1232#u32 [(⟨0#u32,2#u32⟩,0#u64),(⟨1#u32,3#u32⟩,96#u64)]
def out3 : OutSec := out "__TEXT" "__gcc_except_tab" 0#u32 2#u32 4#u64 4294968704#u64 1408#u32 [(⟨1#u32,1#u32⟩,0#u64)]
def out4 : OutSec := out "__TEXT" "__unwind_info" 0#u32 2#u32 116#u64 4294968708#u64 1412#u32 []
def out5 : OutSec := out "__DATA_CONST" "__got" 6#u32 3#u32 16#u64 4294971392#u64 4096#u32 []
def outs : Slice OutSec := slice [out0,out1,out2,out3,out4,out5]
/-- Where each section went. Those for unwinding are not copied. -/
def places : bald_macho_core.MachoPlacements :=
  ⟨⟨slice [0#usize,3#usize,7#usize],vec [some ⟨0#u32,0#u64⟩,none,some ⟨2#u32,0#u64⟩,some ⟨0#u32,19#u64⟩,some ⟨3#u32,0#u64⟩,none,some ⟨2#u32,96#u64⟩]⟩⟩
/-- Names have numbers. The library's personality function is 4. -/
def names : bald_macho_names.ObjectNames := fun s => if UScalar.val s.object = 0 then s.symbol else if UScalar.val s.symbol = 0 then 3#u32 else 4#u32
def imports : bald_macho_core.Imports :=
  { stub := fun n => if n = 2#u32 then some 4294968516#u64 else none, thumb_tails := fun _ => none, interwork := ⟨[]⟩, weak_stub := fun _ => none, objc_stub := fun _ => none,
    got := fun n => if n = 2#u32 then some 4294971392#u64 else if n = 4#u32 then some 4294971400#u64 else none, names := (), tlv := fun _ => none, local_got := fun _ => none,
    local_got_symbol := ⟨[]⟩, tlv_symbol := ⟨[]⟩ }
def inputs : UnwindInfoInputs :=
  { arch := .X86_64, unwind_sec := 4#u32, out_secs := outs, placements := places, objects := slice [mainObject,workObject], imports, object_names := names,
    personality_indices := ⟨[(.Name 4#u32,0#u32)]⟩, globals := fun n => if n = 0#u32 then some (.Section 0#u32 0#u32 0#u64) else if n = 1#u32 then some (.Section 0#u32 0#u32 16#u64) else if n = 3#u32 then some (.Section 1#u32 0#u32 0#u64) else none,
    fde_offsets := slice [⟨4294968488#u64,24#u32,16#u64⟩,⟨4294968504#u64,64#u32,3#u64⟩,⟨4294968507#u64,128#u32,6#u64⟩], base := 4294967296#u64, folds := some fun _ => false, compressed := true,
    room := .Placed (slice [true,true,true,true,true,true]) ⟨[]⟩ }

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp
theorem size_same {x : Std.U64} (small : x.val ≤ Std.Usize.max) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt ?_
  change _ < 2^System.Platform.numBits
  have : Std.Usize.max = 2^System.Platform.numBits-1 := by simp [Std.Usize.max,Std.Usize.numBits]
  have := Nat.two_pow_pos System.Platform.numBits
  omega
theorem bytes_ok {m : MachoObject} {s : bald_macho_input.MachoSection} (extras : s.extras = none) (some_ : s.size ≠ 0#u64) (plain : bald_macho_input.MachoSection.is_zerofill s = ok false)
    (fits : s.offset.val+s.size.val ≤ m.data.val.length) {l : List Std.U8} (h : l.length ≤ Std.Usize.max) (is : m.data.val.slice s.offset.val (s.offset.val+s.size.val) = l) : MachoObject.section_bytes m s = ok (Slice.from l h) := by
  have top := m.data.property
  have first : (UScalar.cast .Usize s.offset : Std.Usize).val = s.offset.val := wide _
  have second : (UScalar.cast .Usize s.size : Std.Usize).val = s.size.val := size_same (by omega)
  obtain ⟨z,add,wrap,z_⟩ := Straight.plusSize (UScalar.cast .Usize s.offset) (UScalar.cast .Usize s.size) (by rw [first,second]; omega)
  have back : UScalar.cast .U64 (UScalar.cast .Usize s.size : Std.Usize) = s.size := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,second]; exact Nat.mod_eq_of_lt (by have := s.size.hBounds; simpa using this))
  unfold MachoObject.section_bytes bald_macho_input.MachoSection.rewritten
  rw [extras,plain]
  simp only [core.option.Option.as_ref,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,Bool.false_eq_true,ite_false,lift,some_,back,massert,add,wrap,
    decide_true,Bool.or_true,ite_true,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left ⟨by show _ ≤ z.val; rw [z_]; omega,by show z.val ≤ _; rw [z_,first,second]; exact fits⟩]
  refine congrArg ok ((Slice.eq_iff ..).mpr ?_)
  rw [Slice.from_val,Slice.from_val,first,z_,first,second]; exact is
theorem bytes_run {m : MachoObject} {s : MachoSection} (extras : s.extras = none) (some_ : s.size ≠ 0#u64) (plain : bald_macho_input.MachoSection.is_zerofill s = ok false)
    (fits : s.offset.val+s.size.val ≤ m.data.val.length) : ∀ d, MachoObject.section_bytes m s = ok d → d.val = m.data.val.slice s.offset.val (s.offset.val+s.size.val) := by
  intro d run
  rw [bytes_ok extras some_ plain fits (l := m.data.val.slice s.offset.val (s.offset.val+s.size.val)) (by have := m.data.property; simp [List.slice]; omega) rfl] at run
  cases ParFold.same run
  exact Slice.from_val _ _

/-- Two lists side by side. -/
theorem means_of {m : MachoObject} {x : Parts} (count : x.held.sections.length = m.sections.val.length)
    (sections : ∀ k < m.sections.val.length, ∃ s p, m.sections.val[k]? = some s ∧ x.held.sections[k]? = some p ∧ p.address = s.addr.val ∧ p.size = s.size.val ∧ s.extras = none ∧ s.size ≠ 0#u64 ∧
      bald_macho_input.MachoSection.is_zerofill s = ok false ∧ s.offset.val+s.size.val ≤ m.data.val.length ∧ p.data = LinkBytes.bytes (m.data.val.slice s.offset.val (s.offset.val+s.size.val)))
    (records : x.held.records = m.sections.val.map fun s => s.relocs.val.map recordOf)
    (rows : x.held.rows.map (fun r => (r.type,r.value)) = m.symbols.val.map fun y => (y.n_type.val,y.n_value.val))
    (home : x.home = m.sym_sect.val.map UScalar.val) (low : ∀ s ∈ m.sections.val, ∀ r ∈ s.relocs.val, 0 ≤ r.r_address.val) : UnwindHeld.Means m x where
  sections k := by
    by_cases lt : k < m.sections.val.length
    · obtain ⟨s,p,hs,hp,address,size,extras,some_,plain,fits,data⟩ := sections k lt
      rw [hs,hp]
      refine ⟨rfl,fun s' p' h h' => ?_⟩
      cases h; cases h'
      exact ⟨address,size,fun d run => by rw [data,bytes_run extras some_ plain fits d run]⟩
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      exact ⟨rfl,fun _ _ h => by cases h⟩
  records k := by rw [records,List.getElem?_map]
  rows k := by
    have at_ := congrArg (·[k]?) rows
    simp only [List.getElem?_map] at at_
    cases a : x.held.rows[k]? <;> cases b : m.symbols.val[k]? <;> rw [a,b] at at_ <;> simp at at_ ⊢
    exact at_
  home := home
  low := low
theorem mainMeans : UnwindHeld.Means mainObject mainParts := by
  refine means_of (by simp [mainObject,object]; decide +kernel) ?_ ?_ ?_ ?_ ?_
  · intro k h
    have h : k < 3 := by simpa [mainObject,object] using h
    match k, h with
    | 0, _ => exact ⟨main0,mainHeld.sections[0]!,by simp [mainObject,object],here (by decide +kernel),by decide +kernel,by decide +kernel,rfl,by decide +kernel,by forward [main0,sect,bald_macho_types.SECTION_TYPE],by simp [mainObject,object]; decide +kernel,by simp only [mainObject,object,slice_val]; decide +kernel⟩
    | 1, _ => exact ⟨main1,mainHeld.sections[1]!,by simp [mainObject,object],here (by decide +kernel),by decide +kernel,by decide +kernel,rfl,by decide +kernel,by forward [main1,sect,bald_macho_types.SECTION_TYPE],by simp [mainObject,object]; decide +kernel,by simp only [mainObject,object,slice_val]; decide +kernel⟩
    | 2, _ => exact ⟨main2,mainHeld.sections[2]!,by simp [mainObject,object],here (by decide +kernel),by decide +kernel,by decide +kernel,rfl,by decide +kernel,by forward [main2,sect,bald_macho_types.SECTION_TYPE],by simp [mainObject,object]; decide +kernel,by simp only [mainObject,object,slice_val]; decide +kernel⟩
  · simp only [mainObject,object,vec_val]; decide +kernel
  · simp only [mainObject,object,vec_val]; decide +kernel
  · simp only [mainObject,object,vec_val]; decide +kernel
  · simp only [mainObject,object,vec_val]; decide +kernel
theorem workMeans : UnwindHeld.Means workObject workParts := by
  refine means_of (by simp [workObject,object]; decide +kernel) ?_ ?_ ?_ ?_ ?_
  · intro k h
    have h : k < 4 := by simpa [workObject,object] using h
    match k, h with
    | 0, _ => exact ⟨work0,workHeld.sections[0]!,by simp [workObject,object],here (by decide +kernel),by decide +kernel,by decide +kernel,rfl,by decide +kernel,by forward [work0,sect,bald_macho_types.SECTION_TYPE],by simp [workObject,object]; decide +kernel,by simp only [workObject,object,slice_val]; decide +kernel⟩
    | 1, _ => exact ⟨work1,workHeld.sections[1]!,by simp [workObject,object],here (by decide +kernel),by decide +kernel,by decide +kernel,rfl,by decide +kernel,by forward [work1,sect,bald_macho_types.SECTION_TYPE],by simp [workObject,object]; decide +kernel,by simp only [workObject,object,slice_val]; decide +kernel⟩
    | 2, _ => exact ⟨work2,workHeld.sections[2]!,by simp [workObject,object],here (by decide +kernel),by decide +kernel,by decide +kernel,rfl,by decide +kernel,by forward [work2,sect,bald_macho_types.SECTION_TYPE],by simp [workObject,object]; decide +kernel,by simp only [workObject,object,slice_val]; decide +kernel⟩
    | 3, _ => exact ⟨work3,workHeld.sections[3]!,by simp [workObject,object],here (by decide +kernel),by decide +kernel,by decide +kernel,rfl,by decide +kernel,by forward [work3,sect,bald_macho_types.SECTION_TYPE],by simp [workObject,object]; decide +kernel,by simp only [workObject,object,slice_val]; decide +kernel⟩
  · simp only [workObject,object,vec_val]; decide +kernel
  · simp only [workObject,object,vec_val]; decide +kernel
  · simp only [workObject,object,vec_val]; decide +kernel
  · simp only [workObject,object,vec_val]; decide +kernel

def mainPlaces : List (Option Placement) := [some ⟨0#u32,0#u64⟩,none,some ⟨2#u32,0#u64⟩]
def workPlaces : List (Option Placement) := [some ⟨0#u32,19#u64⟩,some ⟨3#u32,0#u64⟩,none,some ⟨2#u32,96#u64⟩]
theorem mainRow : bald_ragged_table.RaggedTable.get places.entries 0#usize = ok (some (slice mainPlaces)) := by forward [places,slice,vec,mainPlaces,workPlaces]
theorem workRow : bald_ragged_table.RaggedTable.get places.entries 1#usize = ok (some (slice workPlaces)) := by forward [places,slice,vec,mainPlaces,workPlaces]

/-- What `MachoPlacements.get` finds in a row. -/
theorem get_run {o k : Std.U32} {i : Std.Usize} (same : i.val = o.val) {l : Slice (Option Placement)} (row : bald_ragged_table.RaggedTable.get places.entries i = ok (some l)) :
    bald_macho_core.MachoPlacements.get places ⟨o,k⟩ = ok (l.val[k.val]?.join) := by
  have : (UScalar.cast .Usize o : Std.Usize) = i := UScalar.eq_of_val_eq (by rw [wide,same])
  unfold bald_macho_core.MachoPlacements.get
  simp only [bald_macho_ids.AtomId.impl.object,bald_macho_ids.ObjectId.index,bald_macho_ids.AtomId.impl.section,bald_macho_ids.InputSectionId.index,lift,bind_ok,this,row,
    core.option.Try.branch,core.slice.Slice.get,Slice.getElem?_Usize_eq,wide]
  cases l.val[k.val]? with
  | none => simp [core.option.Option.copied,core.option.OptionOption.flatten]
  | some o => cases o <;> simp [core.option.Option.copied,core.option.OptionOption.flatten,core.option.Option.Insts.CoreMarkerCopy,bald_macho_core.Placement.Insts.CoreMarkerCopy]

theorem went_is {o : Std.U32} {i : Std.Usize} (same : i.val = o.val) {l : Slice (Option Placement)} (row : bald_ragged_table.RaggedTable.get places.entries i = ok (some l)) {n w : Nat}
    (h : went outs places o n w) : ∃ p s, l.val[n]? = some (some p) ∧ outs.val[UScalar.val p.out_sec]? = some s ∧ w = (s.addr.val+p.offset.val)%2^64 := by
  obtain ⟨k,rfl,p,s,run,hs,rfl⟩ := h
  rw [get_run same row] at run
  have run := ParFold.same run
  refine ⟨p,s,?_,hs,rfl⟩
  cases e : l.val[UScalar.val k]? with
  | none => rw [e] at run; cases run
  | some q => rw [e] at run; exact congrArg some run
theorem goes_to {o : Std.U32} {i : Std.Usize} (same : i.val = o.val) {l : Slice (Option Placement)} (row : bald_ragged_table.RaggedTable.get places.entries i = ok (some l)) (n : Std.U32) {p : Placement} {s : OutSec}
    (at_ : l.val[n.val]? = some (some p)) (hs : outs.val[UScalar.val p.out_sec]? = some s) : went outs places o n.val ((s.addr.val+p.offset.val)%2^64) :=
  ⟨n,rfl,p,s,by rw [get_run same row,at_]; rfl,hs,rfl⟩

theorem main_compact {n : Nat} {sec : MachoSection} (at_ : mainObject.sections.val[n]? = some sec) : IsCompact sec ↔ n = 1 ∧ sec = main1 := by
  simp only [mainObject,object,vec_val] at at_
  unfold IsCompact
  match n with
  | 0 => cases at_; simp only [Nat.zero_ne_one,false_and,iff_false]; forward [main0,sect]; decide +kernel
  | 1 => cases at_; simp only [true_and,iff_true]; forward [main1,sect]
  | 2 => cases at_; simp only [show ¬ 2 = 1 by decide,false_and,iff_false]; forward [main2,sect]; decide +kernel
  | _+3 => cases at_
theorem work_compact {n : Nat} {sec : MachoSection} (at_ : workObject.sections.val[n]? = some sec) : IsCompact sec ↔ n = 2 ∧ sec = work2 := by
  simp only [workObject,object,vec_val] at at_
  unfold IsCompact
  match n with
  | 0 => cases at_; simp only [show ¬ 0 = 2 by decide,false_and,iff_false]; forward [work0,sect]; decide +kernel
  | 1 => cases at_; simp only [show ¬ 1 = 2 by decide,false_and,iff_false]; forward [work1,sect]; decide +kernel
  | 2 => cases at_; simp only [true_and,iff_true]; forward [work2,sect]
  | 3 => cases at_; simp only [show ¬ 3 = 2 by decide,false_and,iff_false]; forward [work3,sect]; decide +kernel
  | _+4 => cases at_

/-- What does not depend on where things are. -/
theorem sits_of {file : Nat} {x : Parts} {held : Held} {home : List Nat} {w : Nat → Nat → Prop} {wanted : Nat → Prop} (is : x = whole held home)
    (room : ∀ n a, w n a → ∀ q, held.sections[n]? = some q → a+q.size < 2^64)
    (put : ∀ m c p, pieces.all[m]? = some p → p.file = some file → found.at m = some c → ∃ q a, held.sections[p.section_]? = some q ∧ w p.section_ a ∧ (∀ a', w p.section_ a' → a' = a) ∧ c = a+(p.address-q.address)) :
    Sits pieces found.at file x w wanted := by
  subst is
  constructor
  · intro k n a b u m c q ps p hps mem hq hw hp file_ sect _ _ _ there
    obtain ⟨_,_,rfl⟩ := whole_at hps
    simp only [List.mem_singleton,Prod.mk.injEq] at mem
    obtain ⟨-,-,rfl⟩ := mem
    obtain ⟨q',a',hq',_,lone,rfl⟩ := put m c p hp file_ there
    rw [sect] at hq' lone
    have hq : held.sections[n]? = some q := hq
    rw [hq'] at hq; cases hq
    rw [lone u hw]
  · intro k n a b m c q ps p _ hps mem hq hp file_ sect _ _ _ there
    obtain ⟨_,_,rfl⟩ := whole_at hps
    simp only [List.mem_singleton,Prod.mk.injEq] at mem
    obtain ⟨-,-,rfl⟩ := mem
    obtain ⟨_,a',_,hw,_⟩ := put m c p hp file_ there
    rw [sect] at hw; exact ⟨a',hw⟩
  · intro n u q hq hw; exact room n u hw q hq
theorem mainLone {id : Std.U32} (zero : id.val = 0) : ∀ n w, went outs places id n w → n = 0 ∧ w = 4294968488 ∨ n = 2 ∧ w = 4294968528 := by
  intro n w h
  obtain ⟨p,s,hp,hs,rfl⟩ := went_is (i := 0#usize) (by simp [zero]) mainRow h
  simp only [slice_val,mainPlaces] at hp
  match n with
  | 0 => cases hp; simp only [outs,slice_val] at hs; cases hs; exact .inl ⟨rfl,by decide +kernel⟩
  | 1 => cases hp
  | 2 => cases hp; simp only [outs,slice_val] at hs; cases hs; exact .inr ⟨rfl,by decide +kernel⟩
  | _+3 => cases hp
theorem mainSits {id : Std.U32} (zero : id.val = 0) {wanted : Nat → Prop} : Sits pieces found.at 0 mainParts (went inputs.out_secs inputs.placements id) wanted := by
  have lone := mainLone zero
  have size : ∀ (n : Nat) q, mainHeld.sections[n]? = some q → [(0,19),(24,64),(88,96)][n]? = some (q.address,q.size) := fun n q h => by rw [← mainRooms,List.getElem?_map,h]; rfl
  refine sits_of rfl (fun n a h q hq => ?_) fun m c p hp file there => ?_
  · have := size n q hq
    rcases lone n a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at this <;> omega
  · obtain ⟨sect,spot⟩ := mainPut hp file there
    have zero_ := goes_to (o := id) (i := 0#usize) (by simp [zero]) mainRow 0#u32 (p := ⟨0#u32,0#u64⟩) (s := out0) (by simp [mainPlaces]) (by simp [outs])
    have there_ : mainHeld.sections[0]? = some mainHeld.sections[0]! := here (by decide +kernel)
    have := size 0 _ there_
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Prod.mk.injEq] at this
    rw [sect]
    refine ⟨_,4294968488,there_,zero_,fun a' h => by rcases lone _ _ h with ⟨_,rfl⟩ | ⟨h,_⟩ <;> [rfl; cases h],?_⟩
    omega
theorem workLone {id : Std.U32} (one : id.val = 1) : ∀ n w, went outs places id n w → n = 0 ∧ w = 4294968507 ∨ n = 1 ∧ w = 4294968704 ∨ n = 3 ∧ w = 4294968624 := by
  intro n w h
  obtain ⟨p,s,hp,hs,rfl⟩ := went_is (i := 1#usize) (by simp [one]) workRow h
  simp only [slice_val,workPlaces] at hp
  match n with
  | 0 => cases hp; simp only [outs,slice_val] at hs; cases hs; exact .inl ⟨rfl,by decide +kernel⟩
  | 1 => cases hp; simp only [outs,slice_val] at hs; cases hs; exact .inr (.inl ⟨rfl,by decide +kernel⟩)
  | 2 => cases hp
  | 3 => cases hp; simp only [outs,slice_val] at hs; cases hs; exact .inr (.inr ⟨rfl,by decide +kernel⟩)
  | _+4 => cases hp
theorem workSits {id : Std.U32} (one : id.val = 1) {wanted : Nat → Prop} : Sits pieces found.at 1 workParts (went inputs.out_secs inputs.placements id) wanted := by
  have lone := workLone one
  have size : ∀ (n : Nat) q, workHeld.sections[n]? = some q → [(0,6),(8,4),(16,32),(48,80)][n]? = some (q.address,q.size) := fun n q h => by rw [← workRooms,List.getElem?_map,h]; rfl
  refine sits_of rfl (fun n a h q hq => ?_) fun m c p hp file there => ?_
  · have := size n q hq
    rcases lone n a h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at this <;> omega
  · rcases workPut hp file there with ⟨sect,address,rfl⟩ | ⟨sect,address,rfl⟩
    · have at_ := goes_to (o := id) (i := 1#usize) (by simp [one]) workRow 0#u32 (p := ⟨0#u32,19#u64⟩) (s := out0) (by simp [workPlaces]) (by simp [outs])
      have there_ : workHeld.sections[0]? = some workHeld.sections[0]! := here (by decide +kernel)
      have := size 0 _ there_
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Prod.mk.injEq] at this
      rw [sect]
      refine ⟨_,4294968507,there_,at_,fun a' h => by rcases lone _ _ h with ⟨_,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> [rfl; cases h; cases h],?_⟩
      omega
    · have at_ := goes_to (o := id) (i := 1#usize) (by simp [one]) workRow 1#u32 (p := ⟨3#u32,0#u64⟩) (s := out3) (by simp [workPlaces]) (by simp [outs])
      have there_ : workHeld.sections[1]? = some workHeld.sections[1]! := here (by decide +kernel)
      have := size 1 _ there_
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Prod.mk.injEq] at this
      rw [sect]
      refine ⟨_,4294968704,there_,at_,fun a' h => by rcases lone _ _ h with ⟨h,_⟩ | ⟨_,rfl⟩ | ⟨h,_⟩ <;> [cases h; rfl; cases h],?_⟩
      omega

/-- Neither object has records of other shapes. -/
theorem ones {m : MachoObject} {held : Held} {home : List Nat} {f : ObjectFile} {k0 : Nat} {sec0 : MachoSection} {p0 : Section}
    (compact : ∀ {n : Nat} {sec : MachoSection}, m.sections.val[n]? = some sec → (IsCompact sec ↔ n = k0 ∧ sec = sec0))
    (sec_at : m.sections.val[k0]? = some sec0) (out_at : f.sections[k0]? = some p0) (unwind : MachoLink.isUnwind p0 = true)
    (alone : ∀ k p, f.sections[k]? = some p → MachoLink.isUnwind p = true → k = k0) (held_at : ∃ q, held.sections[k0]? = some q ∧ q.size = p0.size) :
    (∀ (n : Nat) sec, m.sections.val[n]? = some sec → IsCompact sec → ∃ (k : Nat) (p : Section), f.sections[k]? = some p ∧ MachoLink.isUnwind p = true ∧ (whole held home).pieces[k]? = some [(0,p.size,n)]) ∧
    ∀ (k : Nat) (p : Section), f.sections[k]? = some p → MachoLink.isUnwind p = true → ∃ (n : Nat) (sec : MachoSection), m.sections.val[n]? = some sec ∧ IsCompact sec ∧ (whole held home).pieces[k]? = some [(0,p.size,n)] := by
  obtain ⟨q,hq,size⟩ := held_at
  have piece : (whole held home).pieces[k0]? = some [(0,p0.size,k0)] := by simp [whole,hq,size]
  refine ⟨fun n sec at_ is => ?_,fun k p hp is => ?_⟩
  · obtain ⟨rfl,rfl⟩ := (compact at_).mp is
    exact ⟨n,p0,out_at,unwind,piece⟩
  · obtain rfl := alone k p hp is
    rw [out_at] at hp; cases hp
    exact ⟨k,sec0,sec_at,(compact sec_at).mpr ⟨rfl,rfl⟩,piece⟩

/-- The compact section of the file is the one that Bald looks at. -/
theorem unwound {m : MachoObject} {held : Held} {home : List Nat} {f : ObjectFile} {k0 : Nat} {sec0 : MachoSection}
    (compact : ∀ {n : Nat} {sec : MachoSection}, m.sections.val[n]? = some sec → (IsCompact sec ↔ n = k0 ∧ sec = sec0)) (unwind : MachoLink.isUnwind f.sections[k0]! = true)
    {n k : Nat} {sec : MachoSection} {p : Section} (at_ : m.sections.val[n]? = some sec) (is : IsCompact sec) (hp : f.sections[k]? = some p) (piece : (whole held home).pieces[k]? = some [(0,p.size,n)]) : MachoLink.isUnwind p = true := by
  obtain ⟨rfl,-⟩ := (compact at_).mp is
  obtain ⟨_,_,e⟩ := whole_at piece
  simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and] at e
  obtain ⟨-,rfl⟩ := e
  rw [getElem!_def,hp] at unwind; exact unwind

theorem alone_in {f : ObjectFile} {k0 : Nat} (h : (f.sections.toList.map MachoLink.isUnwind) = (List.range f.sections.size).map (· == k0)) (k : Nat) (p : Section) (at_ : f.sections[k]? = some p) (is : MachoLink.isUnwind p = true) : k = k0 := by
  have := congrArg (·[k]?) h
  have lt := (Array.getElem?_eq_some_iff.mp at_).1
  simp only [List.getElem?_map,Array.getElem?_toList,at_,Option.map_some,List.getElem?_range lt,is,Option.some.injEq] at this
  exact eq_of_beq this.symm

variable {σ : Type} [Foreign σ]
theorem mainKnown : Known σ link x found inputs 0#usize mainObject 0 mainOut mainHeld (fun _ _ => False) mainParts where
  object := mainStands
  means := mainMeans
  one := (ones main_compact (by simp [mainObject,object]) (p0 := mainCompact) (here_ (by decide +kernel)) (by decide +kernel) (alone_in (by decide +kernel)) ⟨_,here (by decide +kernel),by decide +kernel⟩).1
  back := (ones main_compact (by simp [mainObject,object]) (p0 := mainCompact) (here_ (by decide +kernel)) (by decide +kernel) (alone_in (by decide +kernel)) ⟨_,here (by decide +kernel),by decide +kernel⟩).2
  pointers sec mem is := by
    obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨-,rfl⟩ := (main_compact at_).mp is
    constructor <;> simp only [main1,sect,vec_val] <;> decide +kernel
  bare n k sec p at_ is _ _ r mr ext := by
    obtain ⟨-,rfl⟩ := (main_compact at_).mp is
    have none_ : ∀ r ∈ main1.relocs.val.map recordOf, r.external = false := by simp only [main1,sect,vec_val]; decide +kernel
    rw [none_ r mr] at ext; cases ext
  tidy q hq is := by rw [mainOnly q hq is]; exact mainTidy
  once := mainOnce
  agree := mainAgree
  sits id zero := mainSits (by simpa using zero)
  kept self n k sec p r i s v j off t at_ is hp piece _ _ _ _ points found_ _ _ := by
    have unwind := unwound main_compact (k0 := 1) (by decide +kernel) at_ is hp piece
    obtain rfl := mainOnly p (Array.mem_of_getElem? hp) unwind
    exact stays_run mainStays points found_
  cells self n k sec r j p y g _ _ at_ is hp piece _ hr _ hy := by
    have unwind := unwound main_compact (k0 := 1) (by decide +kernel) at_ is hp piece
    obtain rfl := mainOnly p (Array.mem_of_getElem? hp) unwind
    obtain ⟨-,rfl⟩ := (main_compact at_).mp is
    have both := mainNoPerson
    simp only [Prod.mk.injEq] at both
    have hr : r < 2 := hr
    match r, hr with
    | 0, _ => rw [show 32*0+16 = 16 from rfl,both.1] at hy; cases hy
    | 1, _ => rw [show 32*1+16 = 48 from rfl,both.2] at hy; cases hy
theorem workKnown : Known σ link x found inputs 1#usize workObject 1 workOut workHeld (fun _ _ => False) workParts where
  object := workStands
  means := workMeans
  one := (ones work_compact (by simp [workObject,object]) (p0 := workCompact) (here_ (by decide +kernel)) (by decide +kernel) (alone_in (by decide +kernel)) ⟨_,here (by decide +kernel),by decide +kernel⟩).1
  back := (ones work_compact (by simp [workObject,object]) (p0 := workCompact) (here_ (by decide +kernel)) (by decide +kernel) (alone_in (by decide +kernel)) ⟨_,here (by decide +kernel),by decide +kernel⟩).2
  pointers sec mem is := by
    obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨-,rfl⟩ := (work_compact at_).mp is
    constructor <;> simp only [work2,sect,vec_val] <;> decide +kernel
  bare n k sec p at_ is hp piece r mr ext := by
    have unwind := unwound work_compact (k0 := 2) (by decide +kernel) at_ is hp piece
    obtain rfl := workOnly p (Array.mem_of_getElem? hp) unwind
    obtain ⟨-,rfl⟩ := (work_compact at_).mp is
    have only_ : ∀ r ∈ work2.relocs.val.map recordOf, r.external = true → r.offset = 16 := by simp only [work2,sect,vec_val]; decide +kernel
    rw [only_ r mr ext]; decide +kernel
  tidy q hq is := by rw [workOnly q hq is]; exact workTidy
  once := workOnce
  agree := workAgree
  sits id one := workSits (by simpa using one)
  kept self n k sec p r i s v j off t at_ is hp piece _ _ _ _ points found_ _ _ := by
    have unwind := unwound work_compact (k0 := 2) (by decide +kernel) at_ is hp piece
    obtain rfl := workOnly p (Array.mem_of_getElem? hp) unwind
    exact stays_run workStays points found_
  cells self n k sec r j p y g _ _ at_ is hp piece own hr _ hy to_ key keyed := by
    have unwind := unwound work_compact (k0 := 2) (by decide +kernel) at_ is hp piece
    obtain rfl := workOnly p (Array.mem_of_getElem? hp) unwind
    obtain ⟨-,rfl⟩ := (work_compact at_).mp is
    have hr : r < 1 := hr
    obtain rfl : r = 0 := by omega
    rw [show 32*0+16 = 16 from rfl,workPerson] at hy
    cases hy
    cases to_
    obtain ⟨m,r,s,y,hm,⟨i',i_,rel⟩,names_,hy,rfl⟩ := keyed
    have few : inputs.objects.val.length < 2^32 := by simp [inputs]
    have obj : inputs.objects.val[(1#usize : Std.Usize).val]? = some workObject := by simp [inputs]
    have index := own_index own few obj
    rw [IsFor.objects (self := self) own,index,obj] at hm; cases hm
    have deref : work2.relocs.deref.val = work2.relocs.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
    obtain ⟨mr,ha⟩ := (relocation_iff (IsFor.relocations (self := self) own) (by rw [deref]; simp only [work2,sect,vec_val]; decide +kernel) (by rw [i_]; decide) r).mp rel
    rw [deref] at mr
    have is_ : ∀ r ∈ work2.relocs.val, r.r_address.val = 16 → external r ∧ number r = 1 := by simp only [work2,sect,vec_val]; decide +kernel
    obtain ⟨ext,num⟩ := is_ r mr (by rw [ha,i_]; rfl)
    unfold UnwindPerson.Names at names_
    rw [ite_eq_left ext,num] at names_
    rw [names_] at hy
    have y_ : y = symbol 1#u8 0#u8 0#u64 := by simpa [workObject,object] using hy.symm
    have named : inputs.object_names ⟨self.object_index,s⟩ = 4#u32 := by
      show (if UScalar.val self.object_index = 0 then _ else if UScalar.val s = 0 then _ else _) = _
      rw [index,names_]; rfl
    rw [y_,ite_eq_left (by decide),named]
    refine ⟨0#u32,4294971400#u64,?_,.head _,rfl,?_⟩
    · forward [inputs]
    · rw [show link.job.resolved.referent 1 _ = _ from named_person]; exact person_cell

theorem not_folded {self : CuResolver} {i : Std.Usize} : CuResolver.is_folded self inputs.folds i ≠ ok true := by
  intro run
  unfold CuResolver.is_folded at run
  simp only [inputs,bald_macho_folds.Folds.is_empty,bind_ok,Bool.false_eq_true,ite_false,bald_macho_folds.Folds.contains_key] at run
  obtain ⟨a,_,run⟩ := bound run
  cases a with
  | none => cases ParFold.same run
  | some a => obtain ⟨_,_,run⟩ := bound run; cases ParFold.same run

theorem given : Linked σ link x found inputs where
  pieces := made
  few := by simp [inputs]
  arch := rfl
  files o m at_ sec _ _ _ := by
    simp only [inputs,slice_val] at at_
    match e : o.val with
    | 0 => rw [e] at at_; cases at_; rw [show o = 0#usize from UScalar.eq_of_val_eq e]; exact ⟨_,_,_,_,_,mainKnown⟩
    | 1 => rw [e] at at_; cases at_; rw [show o = 1#usize from UScalar.eq_of_val_eq e]; exact ⟨_,_,_,_,_,workKnown⟩
    | _+2 => rw [e] at at_; cases at_
  all file f there q _ _ _ := by
    match file with
    | 0 => rw [show link.job.resolved.files[0]? = _ from mainThere] at there; cases there; exact ⟨0#usize,mainObject,_,_,_,by simp [inputs],mainKnown⟩
    | 1 => rw [show link.job.resolved.files[1]? = _ from workThere] at there; cases there; exact ⟨1#usize,workObject,_,_,_,by simp [inputs],workKnown⟩
    | n+2 =>
      have : link.job.resolved.files.size = 2 := by decide +kernel
      rw [Array.getElem?_eq_none (by omega)] at there; cases there
  tidy file f there q mq is := by
    match file with
    | 0 => rw [show link.job.resolved.files[0]? = _ from mainThere] at there; cases there; exact ⟨by decide +kernel,by rw [mainOnly q mq is]; exact mainTidy⟩
    | 1 => rw [show link.job.resolved.files[1]? = _ from workThere] at there; cases there; exact ⟨by decide +kernel,by rw [workOnly q mq is]; exact workTidy⟩
    | n+2 =>
      have : link.job.resolved.files.size = 2 := by decide +kernel
      rw [Array.getElem?_eq_none (by omega)] at there; cases there
  above i c h := by
    show 4294967296 ≤ c
    rw [at_] at h; split at h <;> cases h <;> decide
  merged o r self i f start _ _ _ yes := (not_folded yes).elim
#print axioms given

/-- **What Bald's compact records say of the small link.** -/
theorem small_suits : UnwindFits.Suits σ link x found inputs := by
  have places_ : ∀ f ∈ link.pieces.functions, ∀ a ∈ found.spot (f.piece,f.offset), (a,f.length) ∈ [(4294968488,16),(4294968504,3),(4294968507,6)] := by
    intro f mf a ha
    have : (f.piece,f.offset,f.length) ∈ [(0,0,16),(1,0,3),(5,0,6)] := by rw [← functions]; exact List.mem_map.mpr ⟨f,Array.mem_toList_iff.mpr mf,rfl⟩
    obtain ⟨c,hc,rfl⟩ := spot_iff.mp (Option.mem_def.mp ha)
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at this
    rcases this with ⟨p,o,n⟩ | ⟨p,o,n⟩ | ⟨p,o,n⟩ <;> rw [p,at_] at hc <;> cases hc <;> simp [o,n]
  have same : ∀ f ∈ link.pieces.functions, ∀ g ∈ link.pieces.functions, f.length = g.length → f = g := by
    have : (link.pieces.functions.toList.map (·.length)).Nodup := by decide +kernel
    intro f mf g mg e
    exact List.inj_on_of_nodup_map this (Array.mem_toList_iff.mpr mf) (Array.mem_toList_iff.mpr mg) e
  refine suits given rfl (by simp [inputs]) (by simp [inputs]) ?_ ?_
  · intro f mf _ a ha g mg _ b hb
    have p := places_ f mf a ha
    have q := places_ g mg b hb
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at p q
    rcases p with ⟨rfl,n⟩ | ⟨rfl,n⟩ | ⟨rfl,n⟩ <;> rcases q with ⟨rfl,k⟩ | ⟨rfl,k⟩ | ⟨rfl,k⟩ <;> first
      | (right; omega)
      | (left; refine ⟨rfl,?_⟩; rw [same f mf g mg (n.trans k.symm)]; exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl,by cases g.personality <;> simp⟩⟩)
  · intro atom w m s u hm hs went_ ends f mf _ start hstart
    have p := places_ f mf start hstart
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at p
    simp only [inputs,slice_val] at hm
    match e : UScalar.val atom.object with
    | 0 =>
      rw [e] at hm; cases hm
      obtain ⟨k,rfl,here'⟩ : ∃ k, UScalar.val atom.section = k ∧ went outs places atom.object k w := ⟨_,rfl,_,rfl,went_⟩
      rcases mainLone e _ _ here' with ⟨zero,rfl⟩ | ⟨two,rfl⟩
      · have : atom = ⟨0#u32,0#u32⟩ := by cases atom; simp only [bald_macho_ids.AtomId.mk.injEq]; exact ⟨UScalar.eq_of_val_eq e,UScalar.eq_of_val_eq zero⟩
        subst this
        have run : UnwindInfoInputs.room_end inputs ⟨0#u32,0#u32⟩ = ok (some 4294968507#u64) := by
          have there : bald_macho_core.MachoPlacements.get inputs.placements ⟨0#u32,0#u32⟩ = ok (some ⟨0#u32,0#u64⟩) := (get_run (i := 0#usize) (by simp) mainRow).trans (by simp [mainPlaces])
          unfold UnwindInfoInputs.room_end
          rw [show inputs.room = .Placed (slice [true,true,true,true,true,true]) ⟨[]⟩ from rfl]
          simp only [there]
          forward [inputs,outs,out0,out]
        rw [run] at ends
        cases Option.some.inj (ParFold.same ends)
        simp only [mainObject,object,vec_val] at hs
        cases hs
        show start < 4294968488+19 ∨ 4294968507 ≤ start
        omega
      · left; omega
    | 1 =>
      rw [e] at hm; cases hm
      obtain ⟨k,rfl,here'⟩ : ∃ k, UScalar.val atom.section = k ∧ went outs places atom.object k w := ⟨_,rfl,_,rfl,went_⟩
      rcases workLone e _ _ here' with ⟨zero,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
      · rw [zero] at hs
        simp only [workObject,object,vec_val] at hs
        cases hs
        left; show start < 4294968507+6; omega
      · left; omega
      · left; omega
    | _+2 => rw [e] at hm; cases hm
#print axioms small_suits
end UnwindLinkExample
