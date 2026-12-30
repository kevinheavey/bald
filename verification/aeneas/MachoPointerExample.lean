import MachoPointerStage
import MachoPointerCases
import RunSteps
import ParFlat
import MachoTwoPointers
import MachoPointerPairs

/-! An object with a pointer to a name of a library and one to itself, for which the assumptions of `table_right` hold: Bald collects a row for each. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_link_util
open MachoPointerFound MachoPointerSpots MachoPointerNeeds MachoPointerRows MachoPointerStage
open MachoPointerCases hiding object input rows
open bald_macho_read.pairs (PairedRelocation PairedRelocations)
namespace MachoPointerExample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem vec_val {α : Type} {xs : List α} (h : xs.length ≤ 100) : (vec xs).val = xs := by
  have : xs.length ≤ Std.Usize.max := by scalar_tac
  simp [vec,this]
theorem slice_val {α : Type} {xs : List α} (h : xs.length ≤ 100) : (slice xs).val = xs := by
  have : xs.length ≤ Std.Usize.max := by scalar_tac
  simp [slice,this]

/-! ## The object -/

/-- A pointer to symbol 0, and one to section 1, which is this one. -/
def far : Info := ⟨0#i32,0x0e000000#u32⟩
def near : Info := ⟨8#i32,0x06000001#u32⟩
def stored : List Std.U8 := [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def data : bald_macho_input.MachoSection := ⟨toStr "__DATA",toStr "__data",0x100#u64,0x10#u64,0#u32,3#u32,0#u64,0#u32,0#u32,vec [far,near],none⟩
def other : bald_macho_types.Nlist64 := ⟨0#u32,1#u8,0#u8,0#u16,0#u64⟩
def source : bald_macho_input.MachoObject := { MachoPointerCases.object with data := slice stored, sections := vec [data], symbols := vec [other], sym_sect := vec [0#u32] }
def input : PointerInputs := { MachoPointerCases.input with objects := slice [source] }

theorem objects_val : input.objects.val = [source] := slice_val (by decide)
theorem sections_val : source.sections.val = [data] := vec_val (by decide)
theorem symbols_val : source.symbols.val = [other] := vec_val (by decide)
theorem relocs_val : data.relocs.val = [far,near] := vec_val (by decide)
theorem data_val : source.data.val = stored := slice_val (by decide)

/-! ## The two records -/

/-- 8 bytes, in both ways to shift. -/
theorem eight : (1#usize <<< (3#u8) : Result Std.Usize) = ok 8#usize ∧ Std.Usize.wrapping_shl 1#usize (UScalar.cast .U32 (3#u8 : Std.U8)) = 8#usize := by
  have bits : 32 ≤ UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq
    change 32 ≤ System.Platform.numBits
    omega
  have is : (⟨(1#usize : Std.Usize).bv <<< 3⟩ : Std.Usize) = 8#usize := by
    refine UScalar.eq_of_val_eq ?_
    change ((1#usize : Std.Usize).bv <<< 3).toNat = _
    have one : (1#usize : Std.Usize).bv.toNat = 1 := rfl
    rw [BitVec.toNat_shiftLeft,one,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [← is]
  constructor
  · change UScalar.shiftLeft_UScalar 1#usize 3#u8 = _
    simp only [UScalar.shiftLeft_UScalar,UScalar.shiftLeft,show (3#u8 : Std.U8).val < UScalarTy.Usize.numBits from Nat.lt_of_lt_of_le (by decide) bits,ite_true]
    rfl
  · apply (UScalar.eq_equiv_bv_eq _ _).mpr
    change (1#usize : Std.Usize).bv.shiftLeft _ = _
    exact congrArg _ (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) bits))

theorem kinds : bald_macho_types.RelocationInfo.r_type far = ok 0#u8 ∧ bald_macho_types.RelocationInfo.r_type near = ok 0#u8 := by
  constructor <;> straight [bald_macho_types.RelocationInfo.r_type]
theorem externs : bald_macho_types.RelocationInfo.is_extern far = ok true ∧ bald_macho_types.RelocationInfo.is_extern near = ok false := by
  constructor <;> straight [bald_macho_types.RelocationInfo.is_extern]
theorem widths : bald_macho_types.RelocationInfo.field_width far = ok 8#usize ∧ bald_macho_types.RelocationInfo.field_width near = ok 8#usize := by
  have l : bald_macho_types.RelocationInfo.length far = ok 3#u8 := by straight [bald_macho_types.RelocationInfo.length]
  have m : bald_macho_types.RelocationInfo.length near = ok 3#u8 := by straight [bald_macho_types.RelocationInfo.length]
  simp only [bald_macho_types.RelocationInfo.field_width,bald_macho_types.RelocationInfo.width,l,m,lift,bind_ok,eight.1,eight.2,bald_macho_types.FieldWidth.bytes,and_self]

theorem pcrels : bald_macho_types.RelocationInfo.pcrel far = ok false ∧ bald_macho_types.RelocationInfo.pcrel near = ok false := by
  constructor <;> straight [bald_macho_types.RelocationInfo.pcrel]

/-! ## Reading them -/

def relocs : Slice Info := alloc.vec.Vec.deref data.relocs
theorem list_val : relocs.val = [far,near] := by rw [← relocs_val]; simp [relocs,alloc.vec.Vec.deref]
def state (n : Std.Usize) : PairedRelocations := ⟨relocs,n,.Arm64,false⟩
def first : PairedRelocation := ⟨0#usize,far,none,.Single⟩
def second : PairedRelocation := ⟨1#usize,near,none,.Single⟩

theorem up : (∃ z, 0#usize + 1#usize = ok z ∧ Std.Usize.wrapping_add 0#usize 1#usize = z ∧ z = 1#usize) ∧ ∃ z, 1#usize + 1#usize = ok z ∧ Std.Usize.wrapping_add 1#usize 1#usize = z ∧ z = 2#usize := by
  constructor
  · obtain ⟨z,a,b,v⟩ := Straight.plusSize 0#usize 1#usize (by scalar_tac)
    exact ⟨z,a,b,UScalar.eq_of_val_eq (by rw [v]; rfl)⟩
  · obtain ⟨z,a,b,v⟩ := Straight.plusSize 1#usize 1#usize (by scalar_tac)
    exact ⟨z,a,b,UScalar.eq_of_val_eq (by rw [v]; rfl)⟩

theorem took {n m : Std.Usize} {r : Info} (h : relocs.val[n.val]? = some r) (kind : bald_macho_types.RelocationInfo.r_type r = ok 0#u8)
    (sum : ∃ z, n + 1#usize = ok z ∧ Std.Usize.wrapping_add n 1#usize = z ∧ z = m) : pairs.next (state n) = ok (some ⟨n,r,none,.Single⟩,state m) := by
  obtain ⟨z,a,b,rfl⟩ := sum
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Info) relocs n = ok (some r) := congrArg ok h
  change bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next (state n) = _
  unfold bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop
  have arm : bald_macho_read.pairs.Dialect.Insts.CoreCmpPartialEqDialect.eq .Arm64 .Arm64 = ok true := by
    simp [bald_macho_read.pairs.Dialect.Insts.CoreCmpPartialEqDialect.eq]
  have take_ : core.mem.take Bool.Insts.CoreDefaultDefault false = ok (false,false) := (Straight.pass (x := false) rfl _).trans rfl
  have no1 : ¬ (0#u8 = bald_macho_types.ARM64_RELOC_ADDEND) := by simp [bald_macho_types.ARM64_RELOC_ADDEND]
  have no2 : ¬ (0#u8 = bald_macho_types.ARM64_RELOC_SUBTRACTOR) := by simp [bald_macho_types.ARM64_RELOC_SUBTRACTOR]
  simp only [state,arm,bind_ok]
  rw [LoopRounds.last (y := (some ⟨n,r,none,.Single⟩,z,false)) (by
    simp only [bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,get,bind_ok,core.option.Try.branch,a,b,lift,ite_true,kind,no1,no2,
      ite_false,decide_false,take_,uncurry_apply_pair,Bool.false_eq_true])]
  simp only [bind_ok,uncurry_apply_pair]

theorem stopped : pairs.next (state 2#usize) = ok (none,state 2#usize) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Info) relocs 2#usize = ok none := by
    refine congrArg ok ?_
    change relocs.val[2]? = none
    rw [list_val]; rfl
  change bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next (state 2#usize) = _
  unfold bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop
  have arm : bald_macho_read.pairs.Dialect.Insts.CoreCmpPartialEqDialect.eq .Arm64 .Arm64 = ok true := by
    simp [bald_macho_read.pairs.Dialect.Insts.CoreCmpPartialEqDialect.eq]
  simp only [state,arm,bind_ok]
  rw [LoopRounds.last (y := (none,2#usize,false)) (by
    simp only [bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,get,bind_ok,core.option.Try.branch]
    exact (Straight.pass (x := none) rfl _).trans rfl)]
  simp only [bind_ok,uncurry_apply_pair]

theorem reads_ : Reads (state 0#usize) [first,second] :=
  .cons (took (by rw [list_val]; rfl) kinds.1 up.1) (.cons (took (by rw [list_val]; rfl) kinds.2 up.2) (.nil stopped))

/-! ## Bald's tables -/

theorem max32 : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32-1 := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> simp [core.num.U32.MAX,U32.rMax,UScalarTy.numBits,h])
theorem zero32 : (UScalar.cast .U32 0#usize : Std.U32) = 0#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
theorem same_size {t} (x : UScalar t) (n : Std.Usize) (h : x.val = n.val) : (UScalar.cast .Usize x : Std.Usize) = n :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,h]; exact Nat.mod_eq_of_lt n.bv.isLt)
theorem zero_size {t} (x : UScalar t) (h : x.val = 0) : (UScalar.cast .Usize x : Std.Usize) = 0#usize := same_size x _ h

def atom_ : bald_macho_ids.AtomId := ⟨0#u32,0#u32⟩
theorem object_id : bald_macho_ids.ObjectId.from_usize_unchecked 0#usize = ok 0#u32 := by
  have le : (0#usize : Std.Usize) ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
    show (0#usize : Std.Usize).val ≤ _
    rw [max32]; decide
  simp only [bald_macho_ids.ObjectId.from_usize_unchecked,lift,massert,le,ite_true,bind_ok,zero32]
theorem atom_is : bald_macho_ids.AtomId.from_indices_unchecked 0#usize 0#usize = ok atom_ := by
  have le : (0#usize : Std.Usize) ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
    show (0#usize : Std.Usize).val ≤ _
    rw [max32]; decide
  simp only [bald_macho_ids.AtomId.from_indices_unchecked,object_id,bald_macho_ids.InputSectionId.from_usize_unchecked,lift,massert,le,ite_true,bind_ok,zero32,bald_macho_ids.AtomId.new,atom_]

def seat : bald_macho_core.OutSec := ⟨.ofList [],.ofList [],0#u32,3#u32,⟨0x100#u64,0#u64⟩,0x8000#u64,0x8000#u32,false,0#u32,0#u32,vec [(⟨0#u32,0#u32⟩,0x10#u64)]⟩
theorem seat_ : Slice.index_usize input.out_sections 0#usize = ok seat := by
  have : input.out_sections.val = [seat] := slice_val (by decide)
  simp [Slice.index_usize,this]
theorem placed_ : bald_macho_core.MachoPlacements.get input.placements atom_ = ok (some ⟨0#u32,0x10#u64⟩) := rfl
theorem source_ : Slice.index_usize input.objects 0#usize = ok source := by simp [Slice.index_usize,objects_val]
theorem at_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,core.slice.index.SliceIndexUsizeSlice,Slice.index_usize]
  rw [show v.slice[i]? = some x from h]
theorem data_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_input.MachoSection) source.sections 0#usize = ok data := at_vec (by rw [sections_val]; rfl)

theorem starts : fixup_section_addr input.out_sections input.placements 0#usize 0#usize = ok (some 0x8010#u64) := by
  obtain ⟨z,a,b,v⟩ := Straight.plus64 0x8000#u64 0x10#u64 (by scalar_tac)
  obtain rfl : z = 0x8010#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  unfold fixup_section_addr
  simp only [atom_is,bind_ok,placed_,core.option.Try.branch,bald_macho_ids.OutputSectionId.index,lift,zero_size (0#u32 : Std.U32) rfl,seat_,seat,Bool.false_eq_true,ite_false,
    show ∀ o s, bald_macho_core.OutSec.in_segment o s = ok false from fun _ _ => rfl,a,b]

theorem here_ : pointer_section input 0#usize 0#usize = ok (some (0x8010#u64,state 0#usize)) := by
  have some_ : alloc.vec.Vec.is_empty data.relocs = ok false := by simp [alloc.vec.Vec.is_empty,relocs_val]
  have pointers_ (r i) : bald_macho_references.References.has_pointers r i = ok true := rfl
  unfold pointer_section
  simp only [source_,data_,some_,bind_ok,Bool.false_eq_true,ite_false,ite_true,bald_macho_ids.InputSectionId.index,lift,pointers_,starts,core.option.Try.branch]
  exact (Straight.pass (x := state 0#usize) rfl _).trans rfl

theorem type_ : bald_macho_input.MachoSection.sect_type data = ok 0#u32 := congrArg ok (UScalar.eq_of_val_eq (by unfold bald_macho_types.SECTION_TYPE; rfl))
theorem plain : holds_descriptors data = ok false := by
  unfold holds_descriptors
  simp [type_,bald_macho_types.S_THREAD_LOCAL_VARIABLES]

theorem fixed {r : Info} (kind : bald_macho_types.RelocationInfo.r_type r = ok 0#u8) (width : bald_macho_types.RelocationInfo.field_width r = ok 8#usize)
    (pc : bald_macho_types.RelocationInfo.pcrel r = ok false) (n : Std.Usize) :
    is_pointer input 0#usize 0#usize ⟨n,r,none,.Single⟩ = ok (.Ok true) ∧ auth_and_addend source data r = ok (.Ok none) ∧ is_narrow source data r = ok false := by
  have arm : ¬ source.cputype = bald_macho_types.CPU_TYPE_ARM := by unfold bald_macho_types.CPU_TYPE_ARM; decide
  have half : bald_macho_read.pairs.Pairing.Insts.CoreCmpPartialEqPairing.eq .Single .Minuend = ok false := by
    simp [bald_macho_read.pairs.Pairing.Insts.CoreCmpPartialEqPairing.eq,Aeneas.Std.Discriminant.read_discriminant,SharedTypes.bald_macho_read.pairs.Pairing.read_discriminant]
  have whole : is_data_pointer source r = ok true := by
    simp only [is_data_pointer,arm,ite_false,kind,bind_ok,width]
    exact (Straight.pass (x := true) rfl _).trans (by simp)
  refine ⟨?_,?_,?_⟩
  · unfold is_pointer
    simp only [half,bind_ok,Bool.false_eq_true,ite_false,source_,data_,arm,whole,ite_true]
  · have no : ((0#u8 : Std.U8) != bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER) = true := by unfold bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER; decide
    unfold auth_and_addend
    simp only [kind,bind_ok,no,ite_true]
  · have zero : (0#u8 : Std.U8) = bald_macho_types.ARM64_RELOC_UNSIGNED := by unfold bald_macho_types.ARM64_RELOC_UNSIGNED; rfl
    unfold is_narrow
    simp only [plain,bind_ok,Bool.false_eq_true,ite_false,bne_iff_ne.mpr arm,ite_true,kind,← zero,pc,width]
    simp

theorem owned : owns_fixups input.out_sections input.placements 0#usize 0#usize = ok true := by
  have parts : seat.parts.val = [(atom_,0x10#u64)] := vec_val (by decide)
  have view : (alloc.vec.Vec.deref seat.parts).val = [(atom_,0x10#u64)] := by rw [← parts]; simp [alloc.vec.Vec.deref]
  obtain ⟨f,search,fv⟩ := Straight.result (core.slice.Slice.partition_point.spec owns_fixups.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairAtomIdU64Bool
    (alloc.vec.Vec.deref seat.parts) 0x10#u64 0 (by simp) (by
      intro i less
      have : i = 0 := by rw [view] at less; simpa using less
      subst this
      simp only [view]
      rfl))
  obtain rfl : f = 0#usize := UScalar.eq_of_val_eq fv
  obtain ⟨rest,cut,rv⟩ : ∃ s, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice (bald_macho_ids.AtomId × Std.U64)) seat.parts ⟨0#usize⟩ = ok s ∧ s.val = [(atom_,0x10#u64)] := by
    refine ⟨alloc.vec.Vec.deref seat.parts,?_,view⟩
    simp [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,alloc.vec.Vec.deref,Slice.drop]
    exact (Slice.eq_iff _ _).mpr (by rw [Slice.from_val]; rfl)
  have items := core.iter.traits.iterator.Iterator.Yields.ofSlice rest 0
  rw [rv] at items
  have near_ := items.takeWhile owns_fixups.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared2PairAtomIdU64Bool 0x10#u64 (fun p => decide (p.2 = 0x10#u64)) (fun p _ => rfl)
  obtain ⟨j,all,_⟩ := near_.any owns_fixups.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2PairAtomIdU64Bool atom_ (fun p => true) (fun p m => by
    have : p = (atom_,0x10#u64) := by simpa using (List.takeWhile_sublist _).mem m
    subst this
    exact (Straight.pass (x := true) (by simp [bald_macho_ids.AtomId.Insts.CoreCmpPartialEqAtomId.eq,bald_macho_ids.ObjectId.Insts.CoreCmpPartialEqObjectId.eq,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq]) _).trans rfl)
  unfold owns_fixups
  simp only [atom_is,bind_ok,placed_,bald_macho_ids.OutputSectionId.index,lift,zero_size (0#u32 : Std.U32) rfl,seat_,search,cut]
  refine (Straight.pass (x := (⟨rest,0⟩ : core.slice.iter.Iter (bald_macho_ids.AtomId × Std.U64))) rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass all _).trans ?_))
  simp

/-! ## What each pointer needs -/

theorem get_vec {α : Type} {v : alloc.vec.Vec α} {n : Std.U32} (zero : n.val = 0) {x : α} (h : v.val[0]? = some x) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.deref v) (UScalar.cast .Usize n) = ok (some x) := by
  rw [zero_size n zero]
  refine congrArg ok ?_
  change (alloc.vec.Vec.deref v).val[0]? = _
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref],h]

theorem no_global : bald_macho_name_map.NameMap.get input.globals 0#u32 = ok none := by
  have slots : input.globals.slots.val = [0#u32,1#u32,0#u32,2#u32] := vec_val (by decide)
  have found : bald_macho_name_map.NameMap.find input.globals 0#u32 = ok none := by
    unfold bald_macho_name_map.NameMap.find
    simp only [bald_macho_names.NameId.index,lift,bind_ok,get_vec (n := 0#u32) rfl (by rw [slots]; rfl)]
    rfl
  unfold bald_macho_name_map.NameMap.get
  simp only [found,bind_ok,core.option.Try.branch]
  rfl

theorem import_is : bald_macho_name_map.NameMap.get input.imports 0#u32 = ok (some 1#i64) := by
  have slots : input.imports.slots.val = [1#u32] := vec_val (by decide)
  have entries : input.imports.entries.val = [(0#u32,1#i64)] := vec_val (by decide)
  have found : bald_macho_name_map.NameMap.find input.imports 0#u32 = ok (some 0#usize) := by
    obtain ⟨z,a,b,v⟩ := Straight.minusSize 1#usize 1#usize (Nat.le_refl _)
    obtain rfl : z = 0#usize := UScalar.eq_of_val_eq (by rw [v]; rfl)
    have one : (UScalar.cast .Usize (1#u32 : Std.U32) : Std.Usize) = 1#usize := same_size _ _ rfl
    unfold bald_macho_name_map.NameMap.find
    simp only [bald_macho_names.NameId.index,lift,bind_ok,get_vec (n := 0#u32) rfl (by rw [slots]; rfl)]
    split
    · rename_i h; exact absurd (congrArg UScalar.val h) (by decide)
    simp only [one,a,b,bind_ok]
  unfold bald_macho_name_map.NameMap.get
  simp only [found,bind_ok,core.option.Try.branch,at_vec (v := input.imports.entries) (i := 0#usize) (x := (0#u32,1#i64)) (by rw [entries]; rfl),uncurry_apply_pair]

theorem needs_far : need input 0#usize far = ok (.Import 0#u32 1#i64) := by
  have symbol : bald_macho_types.RelocationInfo.symbolnum far = ok 0#u32 := congrArg ok (UScalar.eq_of_val_eq (by rfl))
  have entry : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) source.symbols 0#usize = ok other := at_vec (by rw [symbols_val]; rfl)
  have own : bald_macho_types.Nlist64.is_defined_sect other = ok false := (defined_is (text "") other).trans (congrArg ok (by decide))
  have absolute : bald_macho_types.Nlist64.is_absolute other = ok false := (absolute_is (text "") other).trans (congrArg ok (by decide))
  have name_ : bald_macho_names.ObjectNames.get input.object_names ⟨0#u32,0#u32⟩ = ok 0#u32 := congrArg ok (UScalar.eq_of_val_eq (by rfl))
  unfold need
  simp only [externs.1,bind_ok,ite_true,symbol,bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,source_,bald_macho_ids.SymbolId.index,lift,zero_size (0#u32 : Std.U32) rfl,entry,
    object_id,bald_macho_ids.InputSymbolId.new,name_,own,absolute,Bool.false_eq_true,ite_false,no_global,import_is]

theorem needs_near : need input 0#usize near = ok .Own := by
  unfold need
  simp only [externs.2,bind_ok,Bool.false_eq_true,ite_false]

/-! ## The stored addend, and the segment -/

theorem field_ {n e : Std.Usize} {bs : List Std.U8} (add_ : e.val = n.val+8) (room : e.val ≤ 16) (is : (stored.drop n.val).take 8 = bs) (len : bs.length = 8) :
    ∃ r : bald_binary_read.FixedRecord 8#usize, relocation_field source.data n = ok (.Ok r) ∧ r.bytes.val = bs := by
  have long : source.data.val.length = 16 := by rw [data_val]; rfl
  have sum : Usize.checked_add n 8#usize = some e := by
    have := Std.Usize.checked_add_bv_spec n 8#usize
    cases h : Usize.checked_add n 8#usize <;> rw [h] at this <;> simp at this ⊢
    · scalar_tac
    · exact UScalar.eq_of_val_eq (by omega)
  have ended_ : bald_binary_read.range_end source.data n 8#usize = ok (some e) := by
    have keep : bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once source.data e = ok true := by
      refine congrArg ok (decide_eq_true ?_)
      change e.val ≤ (Slice.len source.data).val
      rw [show (Slice.len source.data).val = 16 by simp [long]]; exact room
    unfold bald_binary_read.range_end
    simp only [sum,lift,bind_ok]
    exact (Straight.pass keep _).trans rfl
  obtain ⟨part_,cut,pv⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) source.data ⟨n,e⟩ = ok s ∧ s.val = bs := by
    have h1 : n ≤ e := by show n.val ≤ e.val; omega
    have h2 : e.val ≤ source.data.val.length := by rw [long]; exact room
    refine ⟨_,by simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index]; rw [ite_eq_left ⟨h1,h2⟩],?_⟩
    rw [Slice.from_val,data_val,← is]
    simp [List.slice,add_]
  have size : Slice.len part_ = 8#usize := UScalar.eq_of_val_eq (by simp [pv,len])
  have made : core.array.TryFromSharedArraySlice.try_from 8#usize part_ = ok (.Ok (.from part_.val (by scalar_tac))) := by
    unfold core.array.TryFromSharedArraySlice.try_from
    rw [dite_eq_left size]
  refine ⟨⟨.from part_.val (by scalar_tac)⟩,?_,by simp [pv]⟩
  unfold relocation_field bald_binary_read.FixedRecord.at bald_binary_read.slice bald_binary_read.FixedRecord.new
  simp only [ended_,bind_ok,core.option.Try.branch,cut,made,core.result.Result.ok,core.option.Option.ok_or_else]

/-- Bald takes the number that the field holds. -/
theorem holds_ {r : bald_binary_read.FixedRecord 8#usize} {b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8} (rv : r.bytes.val = [b0,b1,b2,b3,b4,b5,b6,b7]) :
    bald_binary_read.FixedRecord.i64_le 0#usize r = ok (core.num.I64.from_le_bytes (Array.make 8#usize [b0,b1,b2,b3,b4,b5,b6,b7])) := by
  have at_ (k : Std.Usize) (x : Std.U8) (h : [b0,b1,b2,b3,b4,b5,b6,b7][k.val]? = some x) : Array.index_usize r.bytes k = ok x := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨y,run,same_⟩ := Straight.result (Array.index_usize_spec r.bytes k (by rw [Array.length,rv]; exact lt))
    rw [run,same_]
    exact congrArg ok (by rw [← is]; simp [rv])
  have sum (k : Std.Usize) : 0#usize + k = ok k ∧ Std.Usize.wrapping_add 0#usize k = k := by
    obtain ⟨z,a,b,v⟩ := Straight.plusSize 0#usize k (by have := k.hBounds; scalar_tac)
    obtain rfl : z = k := UScalar.eq_of_val_eq (by rw [v]; simp)
    exact ⟨a,b⟩
  have eight_ : bald_binary_read.FixedRecord.array8 0#usize r = ok (Array.make 8#usize [b0,b1,b2,b3,b4,b5,b6,b7]) := by
    unfold bald_binary_read.FixedRecord.array8
    simp only [sum,lift,bind_ok,at_ 0#usize b0 rfl,at_ 1#usize b1 rfl,at_ 2#usize b2 rfl,at_ 3#usize b3 rfl,at_ 4#usize b4 rfl,at_ 5#usize b5 rfl,at_ 6#usize b6 rfl,at_ 7#usize b7 rfl]
  unfold bald_binary_read.FixedRecord.i64_le
  rw [eight_]
  exact Straight.pass rfl _

theorem adds {i : Std.Usize} {info : Info} {n : Std.Usize} {v : Std.I64} (place : (IScalar.hcast .Usize info.r_address : Std.Usize) = n)
    (width : bald_macho_types.RelocationInfo.field_width info = ok 8#usize)
    (reads : ∃ r : bald_binary_read.FixedRecord 8#usize, relocation_field source.data n = ok (.Ok r) ∧ bald_binary_read.FixedRecord.i64_le 0#usize r = ok v)
    (plus : (core.num.I64.wrapping_add v 0#i64) = v) : bind_addend source data ⟨i,info,none,.Single⟩ none = ok (.Ok v) := by
  obtain ⟨r,run,value⟩ := reads
  have number_ : pointer_addend source data info = ok (.Ok v) := by
    unfold pointer_addend
    simp only [show bald_macho_input.MachoObject.section_bytes source data = ok source.data from rfl,bind_ok,lift,place,width]
    rw [ite_eq_right (by decide)]
    simp only [run,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,value]
  have extra : bald_macho_link_util.bald_macho_read.pairs.PairedRelocation.addend ⟨i,info,none,.Single⟩ = ok 0#i64 := rfl
  unfold bind_addend
  simp only [number_,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,extra,lift]
  exact congrArg (fun x => ok (core.result.Result.Ok x)) plus

theorem spot32 {x : Std.I32} {n : Std.Usize} (h : x.bv.msb = false) (v : x.bv.toNat = n.val) : (IScalar.hcast .Usize x : Std.Usize) = n := by
  refine UScalar.eq_of_val_eq ?_
  change (BitVec.signExtend _ x.bv).toNat = _
  rw [BitVec.signExtend_eq_setWidth_of_msb_false h,BitVec.toNat_setWidth,v]
  exact Nat.mod_eq_of_lt n.bv.isLt

theorem addend_ : bind_addend source data first none = ok (.Ok 0#i64) := by
  obtain ⟨r,run,rv⟩ := field_ (n := 0#usize) (e := 8#usize) (bs := [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]) rfl (by decide) rfl rfl
  exact adds (spot32 rfl rfl) widths.1 ⟨r,run,(holds_ rv).trans rfl⟩ rfl
theorem addend8 : bind_addend source data second none = ok (.Ok 0x100#i64) := by
  obtain ⟨r,run,rv⟩ := field_ (n := 8#usize) (e := 16#usize) (bs := [0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]) rfl (by decide) rfl rfl
  exact adds (spot32 rfl rfl) widths.2 ⟨r,run,(holds_ rv).trans rfl⟩ rfl

def low_ : Segment := ⟨.ofList [],0x4000#u64,0x4000#u64,0x4000#u64,0x4000#u64,3#i32,3#i32,0#u32,vec []⟩
def high_ : Segment := ⟨.ofList [],0x8000#u64,0x4000#u64,0x8000#u64,0x4000#u64,3#i32,3#i32,0#u32,vec []⟩

theorem tested (k : Std.Usize) (s : Segment) (z : Std.U64) (fit : s.vmaddr.val+s.vmsize.val ≤ 2^64-1) :
    data_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeShared1SegOutBool.call_mut z (k,s) = ok (decide (s.vmaddr.val ≤ z.val ∧ z.val < s.vmaddr.val+s.vmsize.val),z) := by
  obtain ⟨e,checked,wraps,is⟩ := Straight.plus64 s.vmaddr s.vmsize (by simpa [Std.U64.max,Std.U64.numBits] using fit)
  unfold data_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeShared1SegOutBool.call_mut
  simp only [checked,wraps,lift,bind_ok,uncurry_apply_pair]
  have lt : (z < e) = (z.val < s.vmaddr.val+s.vmsize.val) := by rw [← is]; rfl
  have ge : (z ≥ s.vmaddr) = (s.vmaddr.val ≤ z.val) := rfl
  simp only [ge,lt]
  split <;> simp [*]

theorem spot_ {z d : Std.U64} (low : 0x8000 ≤ z.val) (high : z.val < 0xc000) (is : d.val = z.val-0x8000) (asks : Need) :
    field_spot input source data z asks false = ok (.Ok (some (2#u8,d))) := by
  have segments : input.data_segments.val = [low_,high_] := slice_val (by decide)
  obtain ⟨e,p1,p2,ve⟩ := Straight.plus64 0#u64 0x4000#u64 (by scalar_tac)
  obtain rfl : e = 0x4000#u64 := UScalar.eq_of_val_eq (by rw [ve]; rfl)
  obtain ⟨d',m1,m2,vd⟩ := Straight.minus64 z 0x8000#u64 low
  obtain rfl : d' = d := UScalar.eq_of_val_eq (by rw [vd,is]; rfl)
  have found : data_segment input.data_segments input.text_segment_index z = ok (some (2#u8,high_)) := by
    obtain ⟨xs,items,are,places⟩ := PartialPicks.numbered input.data_segments 0#usize _ rfl
    obtain rfl : xs = [(0#usize,low_),(1#usize,high_)] := by
      rw [show input.data_segments.val.drop (0#usize : Std.Usize).val = [low_,high_] from segments] at are places
      have len : xs.length = 2 := by rw [← List.length_map,are]; rfl
      match xs, len, are, places with
      | [(i,x),(j,y)], _, are, places =>
        simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at are
        obtain ⟨rfl,rfl⟩ := are
        have places : [i.val,j.val] = [0,1] := places
        simp only [List.cons.injEq,and_true] at places
        rw [show i = 0#usize from UScalar.eq_of_val_eq places.1,show j = 1#usize from UScalar.eq_of_val_eq places.2]
    obtain ⟨j,search,_⟩ := items.find data_segment.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeShared1SegOutBool z
      (fun p => decide (p.2.vmaddr.val ≤ z.val ∧ z.val < p.2.vmaddr.val+p.2.vmsize.val)) (by
        intro p m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl | rfl
        · exact tested 0#usize low_ z (by decide)
        · exact tested 1#usize high_ z (by decide))
    have picked : ([(0#usize,low_),(1#usize,high_)] : List (Std.Usize × Segment)).find? (fun p => decide (p.2.vmaddr.val ≤ z.val ∧ z.val < p.2.vmaddr.val+p.2.vmsize.val)) = some (1#usize,high_) := by
      have no_ : decide (low_.vmaddr.val ≤ z.val ∧ z.val < low_.vmaddr.val+low_.vmsize.val) = false := decide_eq_false (by
        rintro ⟨_,h⟩
        change z.val < 0x4000+0x4000 at h
        omega)
      have yes_ : decide (high_.vmaddr.val ≤ z.val ∧ z.val < high_.vmaddr.val+high_.vmsize.val) = true := decide_eq_true ⟨low,by change z.val < 0x8000+0x4000; omega⟩
      simp only [List.find?_cons,no_,yes_]
    rw [picked] at search
    obtain ⟨u,c1,c2,vu⟩ := Straight.plusSize 0#usize 1#usize (by scalar_tac)
    obtain rfl : u = 1#usize := UScalar.eq_of_val_eq (by rw [vu]; rfl)
    obtain ⟨u,c3,c4,vu⟩ := Straight.plusSize 1#usize 1#usize (by scalar_tac)
    obtain rfl : u = 2#usize := UScalar.eq_of_val_eq (by rw [vu]; rfl)
    have number_ : bald_macho_ids.OutputSegmentId.from_usize_unchecked 2#usize = ok 2#u8 := by
      have le : (2#usize : Std.Usize) ≤ (UScalar.cast .Usize core.num.U8.MAX : Std.Usize) := by
        rw [same_size core.num.U8.MAX 255#usize (by simp [core.num.U8.MAX,U8.rMax])]; decide
      have two : (UScalar.cast .U8 2#usize : Std.U8) = 2#u8 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
      simp only [bald_macho_ids.OutputSegmentId.from_usize_unchecked,lift,massert,le,ite_true,bind_ok,two]
    unfold data_segment
    refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass search _).trans ?_))
    simp only [core.option.Try.branch,bind_ok,uncurry_apply_pair,bald_macho_ids.OutputSegmentId.index,lift,zero_size input.text_segment_index rfl,c1,c2,c3,c4,number_]
  unfold field_spot
  simp only [Bool.false_eq_true,ite_false,show input.image_base = 0#u64 from rfl,show input.text_vmsize = 0x4000#u64 from rfl,p1,p2,lift,bind_ok]
  rw [ite_eq_right (by change ¬ z.val < 0x4000; omega)]
  simp only [found,bind_ok,uncurry_apply_pair]
  rw [ite_eq_right (by unfold bald_macho_types.VM_PROT_WRITE; decide)]
  simp only [show high_.vmaddr = 0x8000#u64 from rfl,m1,m2,bind_ok]

/-! ## The rows -/

def bind_ (weak : Bool) : NamedBind := ⟨0#u32,⟨2#u8,0x10#u64,1#i64,⟨text "_other"⟩,0#i64,weak,none⟩⟩
def slide_ : bald_macho_opcodes.Rebase := ⟨2#u8,0x18#u64,none⟩

theorem has_first {set : bald_macho_name_map.NameSet} {w : Std.U64} (is : set.words.val = [w]) :
    bald_macho_name_map.NameSet.contains set 0#u32 = ok ((w &&& 1#u64) != 0#u64) := by
  obtain ⟨z,div,vz⟩ := Straight.result (Usize.div_spec 0#usize (y := 64#usize) (by decide))
  obtain rfl : z = 0#usize := UScalar.eq_of_val_eq vz
  obtain ⟨r,rem,vr⟩ := Straight.result (Usize.rem_spec 0#usize (y := 64#usize) (by decide))
  obtain rfl : r = 0#usize := UScalar.eq_of_val_eq vr
  have shift : Shared0U64.Insts.CoreOpsBitShrUsizeU64.shr w 0#usize = ok w := by
    change UScalar.shiftRight_UScalar w 0#usize = _
    simp only [UScalar.shiftRight_UScalar,UScalar.shiftRight,show (0#usize : Std.Usize).val < UScalarTy.U64.numBits from by decide,ite_true]
    exact congrArg ok (UScalar.eq_of_val_eq (by change (w.bv >>> 0).toNat = _; rw [BitVec.ushiftRight_zero]; rfl))
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) (alloc.vec.Vec.deref set.words) 0#usize = ok (some w) := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref,is]
  unfold bald_macho_name_map.NameSet.contains
  rw [show bald_macho_names.NameId.index 0#u32 = ok 0#usize from congrArg ok (zero_size _ rfl),bind_ok]
  refine (Straight.pass div _).trans ?_
  rw [got,bind_ok]
  change bald_macho_name_map.NameSet.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U64Bool.call_once 0#usize w = _
  unfold bald_macho_name_map.NameSet.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U64Bool.call_once
  refine (Straight.pass rem _).trans ?_
  simp only [shift,bind_ok,lift]

theorem optional : ∃ b, bald_macho_name_map.NameSet.contains input.weak_imports 0#u32 = ok b :=
  ⟨_,has_first (vec_val (by decide) : input.weak_imports.words.val = [1#u64])⟩

theorem added_far {d : DataPointers} (few : d.direct_binds.val.length < 100) : ∃ v weak, add_pointer input 0#usize 0#usize 0x8010#u64 first d = ok (.Ok (),{ d with direct_binds := v }) ∧
    v.val = d.direct_binds.val++[bind_ weak] := by
  obtain ⟨_,signing,narrow⟩ := fixed kinds.1 widths.1 pcrels.1 0#usize
  obtain ⟨weak,may⟩ := optional
  obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec d.direct_binds (bind_ weak) (by scalar_tac))
  obtain ⟨z,a,b,vz⟩ := Straight.plus64 0x8010#u64 0#u64 (by scalar_tac)
  obtain rfl : z = 0x8010#u64 := UScalar.eq_of_val_eq vz
  have place : (IScalar.hcast .U64 far.r_address : Std.U64) = 0#u64 := UScalar.eq_of_val_eq (by rfl)
  have stay : stays input data (.Import 0#u32 1#i64) = ok false := rfl
  have called : bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index input.names 0#u32 = ok (text "_other") := rfl
  obtain ⟨t,copied,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (text "_other") fun _ _ => rfl)
  have same_ : t = ⟨text "_other"⟩ := alloc.vec.Vec.eq_iff _ _ |>.mpr (by rw [is])
  subst same_
  refine ⟨v,weak,?_,vv⟩
  unfold add_pointer
  simp only [source_,data_,bind_ok,show first.reloc = far from rfl,signing,core.result.Result.Insts.CoreOpsTry.branch,needs_far,stay,Bool.false_eq_true,ite_false,lift,place,a,b,narrow,
    spot_ (z := 0x8010#u64) (d := 0x10#u64) (by decide) (by decide) (by decide) (.Import 0#u32 1#i64),uncurry_apply_pair,core.option.Option.map,addend_,called,copied,may]
  exact (Straight.pass push _).trans rfl

theorem added_near {d : DataPointers} (few : d.rebases.val.length < 100) : ∃ v, add_pointer input 0#usize 0#usize 0x8010#u64 second d = ok (.Ok (),{ d with rebases := v }) ∧
    v.val = d.rebases.val++[slide_] := by
  obtain ⟨_,signing,narrow⟩ := fixed kinds.2 widths.2 pcrels.2 1#usize
  obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec d.rebases slide_ (by scalar_tac))
  obtain ⟨z,a,b,vz⟩ := Straight.plus64 0x8010#u64 8#u64 (by scalar_tac)
  obtain rfl : z = 0x8018#u64 := UScalar.eq_of_val_eq (by rw [vz]; rfl)
  have place : (IScalar.hcast .U64 near.r_address : Std.U64) = 8#u64 := UScalar.eq_of_val_eq (by rfl)
  have stay : stays input data .Own = ok false := (ite_eq_right (by decide)).trans plain
  refine ⟨v,?_,vv⟩
  unfold add_pointer
  simp only [source_,data_,bind_ok,show second.reloc = near from rfl,signing,core.result.Result.Insts.CoreOpsTry.branch,needs_near,stay,Bool.false_eq_true,ite_false,lift,place,a,b,narrow,
    spot_ (z := 0x8018#u64) (d := 0x18#u64) (by decide) (by decide) (by decide) .Own,uncurry_apply_pair,core.option.Option.map]
  exact (Straight.pass push _).trans rfl

/-! ## The whole run -/

theorem counts {r : Info} (kind : bald_macho_types.RelocationInfo.r_type r = ok 0#u8) (width : bald_macho_types.RelocationInfo.field_width r = ok 8#usize)
    (_ : bald_macho_types.RelocationInfo.pcrel r = ok false) (n : Std.Usize) : is_pointer input 0#usize 0#usize ⟨n,r,none,.Single⟩ = ok (.Ok true) := by
  have eq : bald_macho_read.pairs.Pairing.Insts.CoreCmpPartialEqPairing.eq .Single .Minuend = ok false := by
    simp [bald_macho_read.pairs.Pairing.Insts.CoreCmpPartialEqPairing.eq,Discriminant.read_discriminant,SharedTypes.bald_macho_read.pairs.Pairing.read_discriminant]
  have no : ¬ (source.cputype = bald_macho_types.CPU_TYPE_ARM) := by unfold bald_macho_types.CPU_TYPE_ARM; decide
  have is : is_data_pointer source r = ok true := by
    unfold is_data_pointer
    simp only [no,ite_false,kind,width,bind_ok]
    exact (Straight.pass (x := true) rfl _).trans rfl
  unfold is_pointer
  simp only [eq,bind_ok,Bool.false_eq_true,ite_false,source_,data_,no,is,ite_true]

def empty_ : DataPointers := ⟨.new _,.new _,.new _⟩
theorem empty_vals : empty_.direct_binds.val = [] ∧ empty_.rebases.val = [] ∧ empty_.weak_binds.val = [] := by simp [empty_]

theorem sectioned : ∃ (d : DataPointers) (weak : Bool), section_pointers input 0#usize 0#usize empty_ = ok (.Ok (),d) ∧ d.direct_binds.val = [bind_ weak] ∧ d.rebases.val = [slide_] ∧ d.weak_binds.val = [] := by
  obtain ⟨v,weak,one,vv⟩ := added_far (d := empty_) (by rw [empty_vals.1]; decide)
  obtain ⟨w,two,wv⟩ := added_near (d := { empty_ with direct_binds := v }) (by rw [empty_vals.2.1]; decide)
  refine ⟨⟨v,w,empty_.weak_binds⟩,weak,?_,by rw [vv,empty_vals.1]; rfl,by rw [wv,empty_vals.2.1]; rfl,empty_vals.2.2⟩
  have n0 := took (n := 0#usize) (r := far) (by rw [list_val]; rfl) kinds.1 up.1
  have n1 := took (n := 1#usize) (r := near) (by rw [list_val]; rfl) kinds.2 up.2
  have c0 : is_pointer _ 0#usize 0#usize first = _ := counts kinds.1 widths.1 pcrels.1 0#usize
  have c1 : is_pointer _ 0#usize 0#usize second = _ := counts kinds.2 widths.2 pcrels.2 1#usize
  have ran : section_pointers_loop input input.text_segment_index input.image_base input.text_vmsize input.no_pie 0#usize 0#usize empty_ 0x8010#u64 false (state 0#usize) =
      ok (.Ok (),⟨v,w,empty_.weak_binds⟩,true) := by
    unfold section_pointers_loop
    rw [LoopRounds.more (y := ({ empty_ with direct_binds := v },true,state 1#usize)) (by
          refine (Straight.pass n0 _).trans ((Straight.pass c0 _).trans ((Straight.pass (x := core.ops.control_flow.ControlFlow.Continue true) rfl _).trans ((Straight.pass owned _).trans ((Straight.pass one _).trans ?_))))
          exact (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue ()) rfl _).trans rfl),
      LoopRounds.more (y := (⟨v,w,empty_.weak_binds⟩,true,state 2#usize)) (by
          refine (Straight.pass n1 _).trans ((Straight.pass c1 _).trans ((Straight.pass (x := core.ops.control_flow.ControlFlow.Continue true) rfl _).trans ((Straight.pass two _).trans ?_)))
          exact (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue ()) rfl _).trans rfl),
      LoopRounds.last (y := (.Ok (),⟨v,w,empty_.weak_binds⟩,true)) (by exact (Straight.pass stopped _).trans rfl)]
  unfold section_pointers
  exact (Straight.pass here_ _).trans ((Straight.pass ran _).trans rfl)

theorem whole (d : DataPointers) (run : section_pointers input 0#usize 0#usize empty_ = ok (.Ok (),d)) : object_pointers input 0#usize = ok (.Ok d) := by
  have none_ : DataPointers.Insts.CoreDefaultDefault.default = ok empty_ := (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  have len : (alloc.vec.Vec.len source.sections).val = 1 := by simp [sections_val]
  obtain ⟨n,vn,go⟩ := LoopRounds.number 0#usize (alloc.vec.Vec.len source.sections) (by rw [len]; decide)
  unfold object_pointers object_pointers_loop
  refine (Straight.pass none_ _).trans ((Straight.pass source_ _).trans ?_)
  dsimp only
  rw [LoopRounds.more (y := (⟨n,alloc.vec.Vec.len source.sections⟩,d)) (by
        simp only [object_pointers_loop.body,go,bind_ok,uncurry_apply_pair,run,core.result.Result.Insts.CoreOpsTry.branch]),
    LoopRounds.last (y := .Ok d) (by simp only [object_pointers_loop.body,LoopRounds.noNumber _ _ (show ¬ n.val < (alloc.vec.Vec.len source.sections).val by rw [vn,len]; decide),bind_ok,uncurry_apply_pair])]

theorem collected (par : bald_par.Par) : ∃ (out : DataPointers) (weak : Bool), collect_pointers par input = ok (.Ok out) ∧ out.direct_binds.val = [bind_ weak] ∧ out.rebases.val = [slide_] ∧ out.weak_binds.val = [] := by
  have none_ : DataPointers.Insts.CoreDefaultDefault.default = ok empty_ := (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  obtain ⟨d,weak,run,d1,d2,d3⟩ := sectioned
  have room := input.objects.property
  obtain ⟨ys,num,at_,places⟩ := ParLaws.numbered_ok input.objects.val 0 (by omega)
  obtain ⟨x,rfl⟩ : ∃ x, ys = [(0#usize,x)] := by
    rw [objects_val] at at_ places
    match ys, at_, places with
    | [(i,x)], _, places =>
      simp at places
      exact ⟨x,congrArg (fun i => [(i,x)]) (UScalar.eq_of_val_eq places)⟩
  have gives := ParLaws.gives_map collect_pointers.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3MachoObjectResultDataPointersError input (ys := [d].map .Ok)
    (ParLaws.gives_enumerate (ParLaws.gives_iter par input.objects) num) (by
      simp only [bald_par.each]
      exact (Straight.pass (whole d run) _).trans ((Straight.pass (x := []) rfl _).trans rfl))
  obtain ⟨v,all,vv⟩ := ParFlat.collects_good gives (by simp; scalar_tac)
  obtain ⟨b,r1,b1⟩ := ParFlat.extends_ empty_.direct_binds d.direct_binds (by rw [empty_vals.1,d1]; simp; scalar_tac)
  obtain ⟨c,r2,c1⟩ := ParFlat.extends_ empty_.rebases d.rebases (by rw [empty_vals.2.1,d2]; simp; scalar_tac)
  obtain ⟨w,r3,w1⟩ := ParFlat.extends_ empty_.weak_binds d.weak_binds (by rw [empty_vals.2.2,d3]; simp)
  refine ⟨⟨b,c,w⟩,weak,?_,by rw [b1,empty_vals.1,d1]; rfl,by rw [c1,empty_vals.2.1,d2]; rfl,by rw [w1,empty_vals.2.2,d3]; rfl⟩
  have joined : collect_pointers_loop v empty_ = ok ⟨b,c,w⟩ := by
    have yields := core.iter.traits.iterator.Iterator.Yields.ofVec v
    rw [vv] at yields
    cases yields with
    | cons next rest =>
    cases rest with
    | nil last =>
    unfold collect_pointers_loop
    rw [LoopRounds.more (y := (_,⟨b,c,w⟩)) (by
          refine (Straight.pass next _).trans ?_
          exact (Straight.pass r1 _).trans ((Straight.pass r2 _).trans ((Straight.pass r3 _).trans rfl))),
      LoopRounds.last (y := ⟨b,c,w⟩) (by exact (Straight.pass last _).trans rfl)]
  unfold collect_pointers
  refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass all _).trans ((Straight.pass (x := core.ops.control_flow.ControlFlow.Continue v) rfl _).trans ?_))))
  exact (Straight.pass none_ _).trans ((Straight.pass rfl _).trans ((Straight.pass joined _).trans rfl))

section
open MachoTwoPointers hiding file
open MachoLink MachoLink.Meaning MachoLink.Bald


/-! ## Both together -/

theorem place_is {o k : Std.Usize} {j : Nat} {obj sec start p} (h : Place input o k j obj sec start p) :
    o = 0#usize ∧ k = 0#usize ∧ obj = source ∧ sec = data ∧ start = 0x8010#u64 ∧ (j = 0 ∧ p = first ∨ j = 1 ∧ p = second) := by
  obtain ⟨object,part,⟨s,ps,run,reads,at_⟩,_⟩ := h
  rw [objects_val] at object
  obtain ⟨zo,rfl⟩ : o.val = 0 ∧ source = obj := by
    match e : o.val, object with
    | 0, h => exact ⟨rfl,Option.some.inj h⟩
  obtain rfl : o = 0#usize := UScalar.eq_of_val_eq zo
  rw [sections_val] at part
  obtain ⟨zk,rfl⟩ : k.val = 0 ∧ data = sec := by
    match e : k.val, part with
    | 0, h => exact ⟨rfl,Option.some.inj h⟩
  obtain rfl : k = 0#usize := UScalar.eq_of_val_eq zk
  cases ParFold.same (here_.symm.trans run)
  obtain rfl := reads.unique reads_
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  match j, at_ with
  | 0, h => exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl,(Option.some.inj h).symm⟩

theorem place_far : Place input 0#usize 0#usize 0 source data 0x8010#u64 first :=
  ⟨by rw [objects_val]; rfl,by rw [sections_val]; rfl,⟨_,_,here_,reads_,rfl⟩,counts kinds.1 widths.1 pcrels.1 _,owned⟩
theorem place_near : Place input 0#usize 0#usize 1 source data 0x8010#u64 second :=
  ⟨by rw [objects_val]; rfl,by rw [sections_val]; rfl,⟨_,_,here_,reads_,rfl⟩,counts kinds.2 widths.2 pcrels.2 _,owned⟩

/-! The same two relocations as the Lean linker reads them. -/

def numbers : MachoLink.Reloc.Numbering := ⟨fun k => if k = 0 then some 0 else none,1⟩
theorem lean_reads : MachoPointerPairs.Source input .arm64 numbers 16 0#usize 0#usize source data 0x8010#u64 [q0,q1] where
  object := by rw [objects_val]; rfl
  part := by rw [sections_val]; rfl
  cpu := rfl
  reads := by rw [relocs_val]; with_unfolding_all rfl
  there := ⟨_,here_⟩
  owned := owned

/-- Each of them is a pointer for both linkers. -/
theorem found_both : (∀ f ∈ [q0,q1], ∃ j p, Place input 0#usize 0#usize j source data 0x8010#u64 p ∧ MachoRelocPairs.Says numbers (alloc.vec.Vec.deref data.relocs) p f) ∧
    ∀ p ∈ [first,second], ∃ f ∈ [q0,q1], MachoRelocPairs.Says numbers (alloc.vec.Vec.deref data.relocs) p f := by
  constructor
  · intro f m
    obtain ⟨j,p,place,_,told⟩ := MachoPointerPairs.finds lean_reads m (by simp at m; rcases m with rfl | rfl <;> exact ⟨.inl rfl,rfl,rfl⟩)
    exact ⟨j,p,place,told⟩
  · intro p m
    simp at m
    rcases m with rfl | rfl
    · obtain ⟨_,f,mf,_,told⟩ := MachoPointerPairs.others lean_reads place_far (fixed kinds.1 widths.1 pcrels.1 0#usize).2.2
      exact ⟨f,mf,told⟩
    · obtain ⟨_,f,mf,_,told⟩ := MachoPointerPairs.others lean_reads place_near (fixed kinds.2 widths.2 pcrels.2 0#usize).2.2
      exact ⟨f,mf,told⟩
#print axioms found_both

theorem called_ : nameOf (text "_other") = "_other" := by
  have v : (text "_other").val = [95#u8,111#u8,116#u8,104#u8,101#u8,114#u8] := (slice_val (by decide)).trans rfl
  unfold nameOf
  rw [v]
  decide +kernel

theorem named_ : Named input x (shares link) link.job.resolved.follow 0#usize 0#u32 source other (text "_other") where
  object := by rw [objects_val]; rfl
  symbol := by rw [symbols_val]; rfl
  called := rfl
  local_ h := absurd h (by with_unfolding_all decide)
  definition _ i n hi hn := by
    cases ParFold.same (object_id.symm.trans hi)
    cases ParFold.same ((show bald_macho_names.ObjectNames.get input.object_names ⟨0#u32,0#u32⟩ = ok 0#u32 from congrArg ok (UScalar.eq_of_val_eq (by rfl))).symm.trans hn)
    rw [called_]
    refine ⟨none,some 1#i64,no_global,import_is,?_,?_,?_,fun _ => ⟨text "_other",rfl,called_⟩⟩
    · rw [shares_]; exact (has_first (vec_val (by decide) : input.weak_defs.words.val = [2#u64])).trans rfl
    · exact ⟨fun ⟨_,h⟩ => (by cases h),fun ⟨_,h⟩ => (by cases h)⟩
    · exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
  number _ h := absurd h (by with_unfolding_all decide)
  strong _ h := absurd h (by with_unfolding_all decide)
  own _ h := absurd h (by with_unfolding_all decide)

theorem inside_ {z : Nat} (low : 0x8000 ≤ z) (high : z < 0xc000) : Inside input.data_segments.val z :=
  ⟨high_,by rw [show input.data_segments.val = [low_,high_] from slice_val (by decide)]; simp,low,high⟩

theorem stands_ : Stands x link 0 0 (rowOf (text "_other") other) where
  symbol := ⟨MachoTwoPointers.file,undefined_,rfl,rfl,by unfold rowOf; rw [called_]; with_unfolding_all rfl⟩
  local_ h := absurd h (by with_unfolding_all decide)
  object := ⟨0,rfl⟩
  global _ := by rw [referent_,follows]; exact congrArg _ called_.symm
  kept _ h := h

theorem no_auth {info : Info} {signing} (run : auth_and_addend source data info = ok (.Ok signing)) (is : auth_and_addend source data info = ok (.Ok none)) : signing = none := by
  cases ParFold.same (is.symm.trans run); rfl

theorem no_arm : source.cputype ≠ bald_macho_types.CPU_TYPE_ARM := by unfold bald_macho_types.CPU_TYPE_ARM; decide

theorem read_far : Read input x link 0#usize source data 0x8010#u64 first 0 q0 0 where
  target := ⟨some (rowOf (text "_other") other),⟨by decide +kernel,0#u32,other,text "_other",congrArg ok (UScalar.eq_of_val_eq (by rfl)),named_,rfl⟩,⟨_,rfl,stands_⟩,
    fun _ => ⟨_,.library 0,rfl,by with_unfolding_all rfl,by rw [show (rowOf (text "_other") other).name = "_other" from called_]; rfl⟩⟩
  arch := no_arm
  addend signing a h g := by
    cases no_auth h (fixed kinds.1 widths.1 pcrels.1 0#usize).2.1
    cases ParFold.same (addend_.symm.trans g)
    with_unfolding_all rfl
theorem read_near : Read input x link 0#usize source data 0x8010#u64 second 0 q1 256 where
  target := ⟨none,(by decide +kernel : (record near).external = false),rfl,fun h => by cases ParFold.same (plain.symm.trans h)⟩
  arch := no_arm
  addend signing a h g := by
    cases no_auth h (fixed kinds.2 widths.2 pcrels.2 1#usize).2.1
    cases ParFold.same (addend8.symm.trans g)
    with_unfolding_all rfl

theorem spots : spotOf 0x8010#u64 first = 0x8010 ∧ spotOf 0x8010#u64 second = 0x8018 := ⟨rfl,rfl⟩

/-- An image without a file, which this stage doesn't read. -/
def seen_ : Seen := ⟨.empty,{ (default : MachoLink.View) with arch := .arm64 },default,{},#[]⟩
def places : Nat → MachoLink.Piece × Nat × MachoLink.Fixup → Prop := fun _ _ => False

theorem same_ : Same input x link seen_ placed places where
  fits := fits
  laid := by
    have v : input.data_segments.val = [low_,high_] := slice_val (by decide)
    refine ⟨by rw [v]; decide,?_,by decide⟩
    rw [v]; simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro s (rfl | rfl) <;> decide
  pie := rfl
  sized o k j obj sec start p h := by
    obtain ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := place_is h <;> exact ⟨by decide,by decide⟩
  found z f q y s h _ := by
    cases h with
    | entry at_ => cases at_
    | field is =>
      obtain ⟨rfl,rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩ := field_is is
      · exact ⟨_,_,_,_,.field (far_field _),rfl,_,_,_,_,_,_,_,place_far,rfl,inside_ (by decide) (by decide),read_far⟩
      · exact ⟨_,_,_,_,.field (near_field _),rfl,_,_,_,_,_,_,_,place_near,rfl,inside_ (by decide) (by decide),read_near⟩
  else_ o k j obj sec start p r h _ i a at_ _ _ := by
    obtain rfl : i = 0 := by
      cases i with
      | zero => rfl
      | succ i => cases at_
    obtain ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := place_is h
    · exact ⟨_,_,_,_,far_field _⟩
    · exact ⟨_,_,_,_,near_field _⟩
  back o k j obj sec start p r h _ := by
    obtain ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := place_is h
    · exact ⟨_,_,_,_,.field (far_field _),rfl⟩
    · exact ⟨_,_,_,_,.field (near_field _),rfl⟩
  apart o k j obj sec start p r o' k' j' obj' sec' start' p' r' h _ h' _ eq := by
    obtain ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := place_is h <;> obtain ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := place_is h'
    · rfl
    · exact absurd eq (by decide)
    · exact absurd eq (by decide)
    · rfl

theorem only_first {α : Type} {s : Slice α} {n : Std.Usize} {x y : α} (one : s.val = [y]) (run : Slice.index_usize s n = ok x) : n = 0#usize ∧ x = y := by
  by_cases zero : n.val = 0
  · obtain rfl : n = 0#usize := UScalar.eq_of_val_eq zero
    simp [Slice.index_usize,one] at run
    exact ⟨rfl,run.symm⟩
  · have : s.val[n.val]? = none := by rw [one]; exact List.getElem?_eq_none (by simp; omega)
    simp [Slice.index_usize,this] at run

/-- No other section has pointers. -/
theorem only_data {o k : Std.Usize} {start s} (run : pointer_section input o k = ok (some (start,s))) : o = 0#usize ∧ k = 0#usize := by
  unfold pointer_section at run
  obtain ⟨obj,first_,run⟩ := PartialLoop.bound run
  obtain ⟨rfl,rfl⟩ := only_first objects_val first_
  obtain ⟨sec,part,_⟩ := PartialLoop.bound run
  exact ⟨rfl,(only_first (s := source.sections.slice) sections_val part).1⟩

theorem readable : Readable input := by
  intro o k start s run
  obtain ⟨rfl,rfl⟩ := only_data run
  cases ParFold.same (here_.symm.trans run)
  exact ⟨_,reads_⟩

/-- **Bald asks dyld for both pointers of a small object**, one to a function of a library and one to the object itself, and that is what the claim asks for. -/
theorem righted (par : bald_par.Par) : ∃ (out : DataPointers) (weak : Bool), collect_pointers par input = ok (.Ok out) ∧ out.direct_binds.val = [bind_ weak] ∧ out.rebases.val = [slide_] ∧
    Right input out x link seen_ placed places := by
  obtain ⟨out,weak,run,binds,slides,_⟩ := collected par
  exact ⟨out,weak,run,binds,slides,table_right (by decide) readable same_ run⟩
#print axioms righted
end

end MachoPointerExample
