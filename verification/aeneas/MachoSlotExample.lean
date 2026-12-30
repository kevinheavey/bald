import MachoSlotStage
import MachoTwoPointers
import LoopRounds

/-! The pointers of a small library, for which the assumptions of `MachoSlotStage` hold. `plan` runs on it to the end, and dyld finds what it wrote. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_finish_dyld
open MachoSlotRows MachoSlotNamed MachoSlotMerge MachoSlotPlan MachoSlotRequests MachoSlotTables
open MachoLink (View Pointer)
open MachoLink.Meaning (Seen seen)
open PartialLoop (bound)
namespace MachoSlotExample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def slice {α : Type} (xs : List α) : Slice α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)
def vec {α : Type} (xs : List α) : alloc.vec.Vec α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)
theorem vec_val {α : Type} {xs : List α} (h : xs.length ≤ 100) : (vec xs).val = xs := by
  have : xs.length ≤ Std.Usize.max := by scalar_tac
  simp [vec,this]
theorem slice_val {α : Type} {xs : List α} (h : xs.length ≤ 100) : (slice xs).val = xs := by
  have : xs.length ≤ Std.Usize.max := by scalar_tac
  simp [slice,this]

/-! ## The link -/

def other : List Std.U8 := [95#u8,111#u8,116#u8,104#u8,101#u8,114#u8]
def name_ : alloc.vec.Vec Std.U8 := .from other (by unfold other; simp; scalar_tac)
theorem name_val : name_.val = other := alloc.vec.Vec.from_val _ _
def low_ : bald_macho_core.SegOut := ⟨.ofList [],0x4000#u64,0x4000#u64,0x4000#u64,0x8#u64,3#i32,3#i32,0#u32,vec []⟩
def high_ : bald_macho_core.SegOut := ⟨.ofList [],0x8000#u64,0x4000#u64,0x8000#u64,0x20#u64,3#i32,3#i32,0#u32,vec []⟩
/-- One name, which a library has. -/
def libraries : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal := ⟨vec [1#u32],vec [(0#u32,1#i64)]⟩
def bind_ : bald_macho_opcodes.Bind := ⟨2#u8,0x10#u64,1#i64,name_,0#i64,true,none⟩
def slide_ : bald_macho_opcodes.Rebase := ⟨2#u8,0x18#u64,none⟩
/-- What `MachoPointerExample` finds for the object. -/
def pointers : bald_macho_link_util.DataPointers := ⟨vec [⟨0#u32,bind_⟩],vec [slide_],vec []⟩

instance : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit

instance : Calls Unit where
  function0 _ f := ok (.Ok (),f)
  function1 _ := ok ()
  function2 _ := ok ()
  function3 _ f := ok (.Ok (),f)
  function4 _ f := ok (.Ok (),f)
  function5 _ _ _ _ := ok ()
  function6 _ _ _ := ok ()
  function7 _ _ _ _ := ok ()
  function8 _ _ := ok ()
  function9 _ f := ok (.Ok (),f)
  function10 _ f := ok (.Ok (),f)
  function11 image _ fixups _ _ _ _ := ok (.Err (),image,fixups)
  function12 _ := ok (some .Arm64)
  function13 _ _ := ok (.Ok pointers)
  function14 inst i := do
    let it ← inst.into_iter i
    let (o,_) ← inst.iteratorInst.next it
    match o with
    | some x => ok ⟨vec [1#u32],vec [x]⟩
    | none => ok ⟨vec [],vec []⟩
  function15 := ok ⟨vec [0#u64],0#usize⟩
  function16 _ := ok ()
  function17 _ := ok (some 0#u32,())
  function18 _ _ := ok none
  function19 _ n := if n = 0#u32 then ok (slice other) else fail .panic
  function20 _ _ _ _ := ok ⟨[]⟩
  function21 _ _ _ _ _ := ok (vec [])
  function22 _ _ := ok ()
  function23 _ := ok true

def none_ {V : Type} : bald_macho_name_map.NameMap V := ⟨vec [],vec []⟩
def empty_ : bald_macho_name_map.NameSet := ⟨vec [],0#usize⟩
def first_ : bald_macho_name_map.NameSet := ⟨vec [1#u64],1#usize⟩
def imports : bald_macho_core.Imports where
  stub := none_
  thumb_tails := none_
  interwork := ⟨[]⟩
  weak_stub := none_
  objc_stub := none_
  got := none_
  names := first_
  tlv := none_
  local_got := none_
  local_got_symbol := ⟨[]⟩
  tlv_symbol := ⟨[]⟩
def layout : bald_macho_layout.ImageLayout where
  text_out := vec []
  data_out := vec []
  install_name := .ofList []
  sizeofcmds := 0#u32
  arm64e := false
  chained := none
  text_vmsize := 0x4000#u64
  text_filesize := 0x4000#u64
  data_vmaddr := 0x4000#u64
  data_vmsize := 0x8000#u64
  data_fileoff := 0x4000#u64
  data_segs := vec [low_,high_]
  linkedit_fileoff := 0xc000#u64
/-- A cell at 0x4000 holds the address of the name. -/
def input : DyldInput where
  context := ⟨slice [],⟨⟨slice [],vec []⟩⟩,(),⟨vec [],vec []⟩,none_,libraries,first_,empty_,empty_,slice [],empty_⟩
  image := ⟨slice [],layout,0#u64,0x4000#u64⟩
  fixups := ⟨imports,slice [],slice [],slice [],slice [0#u32],0x4000#u64,0x5000#u64,⟨[]⟩⟩
  mode := ⟨.Dylib,(13#u32,0#u32,0#u32),.Arm64,false⟩

theorem segs_val : (alloc.vec.Vec.deref layout.data_segs).val = [low_,high_] := by
  rw [show (alloc.vec.Vec.deref layout.data_segs).val = layout.data_segs.val by simp [alloc.vec.Vec.deref]]
  exact vec_val (by decide)

/-! ## The run of `plan` -/

theorem zero_size {t} (x : UScalar t) (h : x.val = 0) : (UScalar.cast .Usize x : Std.Usize) = 0#usize :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,h]; simp)
theorem seg_is {n : Std.Usize} {k : Std.U8} (h : n.val = k.val) : bald_macho_ids.OutputSegmentId.from_usize_unchecked n = ok k := by
  have most : (UScalar.cast .Usize core.num.U8.MAX : Std.Usize).val = 255 := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : _ < 2^32) (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))]; rfl
  have is : (UScalar.cast .U8 n : Std.U8) = k := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]; exact h)
  unfold bald_macho_ids.OutputSegmentId.from_usize_unchecked
  have low : n ≤ (UScalar.cast .Usize core.num.U8.MAX : Std.Usize) := by show n.val ≤ _; rw [most]; scalar_tac
  simp only [massert,low,is,lift,bind_ok,ite_true]

def slots : Slots := slotsFor input 0#u8 ⟨[]⟩ libraries

theorem each {α : Type} (s : Slice α) (i j : Std.Usize) (n m : Nat) (hn : i.val = n) (hm : m = n+1) (up : j.val = n+1) (x : α) (h : s.val[n]? = some x) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,n⟩,i⟩ = ok (some (i,x),⟨⟨s,m⟩,j⟩) := by
  subst hn hm
  obtain ⟨less,rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨k,_,vk,run,_⟩ := Relr.Dynamic.Extracted.stepEnum s i _ _ (List.drop_eq_getElem_cons less)
  obtain rfl : k = j := UScalar.eq_of_val_eq (by omega)
  rw [← vk]; exact run

theorem found : SlotSegments.find slots.segments 0x4000#u64 = ok (.Ok (1#u8,0#u64)) := by
  have n0 := each slots.segments.data 0#usize 1#usize 0 1 rfl rfl rfl low_ (by rw [show slots.segments.data.val = _ from segs_val]; rfl)
  obtain ⟨z,a1,a2,vz⟩ := Straight.plus64 0x4000#u64 0x4000#u64 (by scalar_tac)
  obtain ⟨y,b1,b2,vy⟩ := Straight.minus64 0x4000#u64 0x4000#u64 (Nat.le_refl _)
  obtain rfl : y = 0#u64 := UScalar.eq_of_val_eq (by rw [vy]; rfl)
  obtain ⟨o,c1,c2,vo⟩ := Straight.plusSize 0#usize 1#usize (by scalar_tac)
  obtain rfl : o = 1#usize := UScalar.eq_of_val_eq (by rw [vo]; rfl)
  obtain ⟨n,d1,d2,vn⟩ := Straight.plusSize 1#usize 0#usize (by scalar_tac)
  obtain rfl : n = 1#usize := UScalar.eq_of_val_eq (by rw [vn]; rfl)
  have lt : (0x4000#u64 : Std.U64) < z := by show _ < z.val; rw [vz]; decide
  have writes : ¬ (low_.initprot &&& bald_macho_types.VM_PROT_WRITE) = 0#i32 := by unfold bald_macho_types.VM_PROT_WRITE; decide
  unfold SlotSegments.find
  refine (Straight.pass (x := (⟨slots.segments.data,0⟩ : core.slice.iter.Iter bald_macho_core.SegOut)) rfl _).trans ((Straight.pass (x := (⟨⟨slots.segments.data,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter bald_macho_core.SegOut))) rfl _).trans ?_)
  unfold SlotSegments.find_loop
  rw [LoopRounds.last (y := .Ok (1#u8,0#u64)) (by
    simp only [SlotSegments.find_loop.body,n0,bind_ok,uncurry_apply_pair,show low_.vmaddr = 0x4000#u64 from rfl,show low_.vmsize = 0x4000#u64 from rfl,ge_iff_le,le_refl,ite_true,a1,a2,lift,lt,writes,ite_false,
      bald_macho_ids.OutputSegmentId.index,show slots.segments.text = 0#u8 from rfl,zero_size (0#u8 : Std.U8) rfl,c1,c2,d1,d2,seg_is (n := 1#usize) (k := 1#u8) rfl,b1,b2])]

def cell : bald_macho_opcodes.Bind := ⟨1#u8,0#u64,1#i64,name_,0#i64,true,none⟩

theorem at_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,core.slice.index.SliceIndexUsizeSlice,Slice.index_usize]
  rw [show v.slice[i]? = some x from h]
theorem get_vec {α : Type} {v : alloc.vec.Vec α} {n : Std.U32} (zero : n.val = 0) {x : α} (h : v.val[0]? = some x) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.deref v) (UScalar.cast .Usize n) = ok (some x) := by
  rw [zero_size n zero]
  refine congrArg ok ?_
  change (alloc.vec.Vec.deref v).val[0]? = _
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref],h]

theorem first_library : bald_macho_name_map.NameMap.get libraries 0#u32 = ok (some 1#i64) := by
  have slots : libraries.slots.val = [1#u32] := vec_val (by decide)
  have entries : libraries.entries.val = [(0#u32,1#i64)] := vec_val (by decide)
  have found : bald_macho_name_map.NameMap.find libraries 0#u32 = ok (some 0#usize) := by
    obtain ⟨z,a,b,v⟩ := Straight.minusSize 1#usize 1#usize (Nat.le_refl _)
    obtain rfl : z = 0#usize := UScalar.eq_of_val_eq (by rw [v]; rfl)
    have one : (UScalar.cast .Usize (1#u32 : Std.U32) : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : _ < 2^32) (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))]; rfl)
    unfold bald_macho_name_map.NameMap.find
    simp only [bald_macho_names.NameId.index,lift,bind_ok,get_vec (n := 0#u32) rfl (by rw [slots]; rfl)]
    split
    · rename_i h; exact absurd (congrArg UScalar.val h) (by decide)
    simp only [one,a,b,bind_ok]
  unfold bald_macho_name_map.NameMap.get
  simp only [found,bind_ok,core.option.Try.branch,at_vec (v := libraries.entries) (i := 0#usize) (x := (0#u32,1#i64)) (by rw [entries]; rfl),uncurry_apply_pair]

theorem contains_ {set : bald_macho_name_map.NameSet} {w : Std.U64} (is : set.words.val = [w]) :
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

theorem has_first : bald_macho_name_map.NameSet.contains first_ 0#u32 = ok true := (contains_ (vec_val (by decide) : first_.words.val = [1#u64])).trans rfl

theorem bound_ : Slots.bind slots 0#u32 0x4000#u64 = ok (.Ok cell) := by
  have auth_ : Slots.auth slots 0x4000#u64 = ok none := by
    unfold Slots.auth
    exact (Straight.pass (x := false) (by rfl) _).trans rfl
  have called : bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index () 0#u32 = ok (slice other) := by rfl
  obtain ⟨t,copied,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (slice other) fun _ _ => rfl)
  obtain rfl : t = name_ := alloc.vec.Vec.eq_iff _ _ |>.mpr (by rw [name_val,← slice_val (xs := other) (by decide)]; exact (congrArg Slice.val is).symm)
  unfold Slots.bind
  simp only [found,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry_apply_pair,auth_,show slots.imports = libraries from rfl,first_library,core.option.Option.copied,lift,core.option.Option.unwrap_or,
    show slots.names = () from rfl,called,copied,show slots.weak_imports = first_ from rfl,has_first]
  rfl

/-- A set of the names so far, with room for a few more. -/
structure Few (used : UsedImports) (n : Nat) : Prop where
  words : used.seen.words.val.length = 1
  len : used.seen.len.val ≤ n
  symbols : used.symbols.val.length ≤ n

theorem uses_ {used : UsedImports} {n : Nat} (h : Few used n) (few : n ≤ 5) : ∃ used', UsedImports.push used 0#u32 = ok used' ∧ Few used' (n+1) := by
  obtain ⟨one,len,sym⟩ := h
  obtain ⟨z,div,vz⟩ := Straight.result (Usize.div_spec 0#usize (y := 64#usize) (by decide))
  obtain rfl : z = 0#usize := UScalar.eq_of_val_eq vz
  obtain ⟨r,rem,vr⟩ := Straight.result (Usize.rem_spec 0#usize (y := 64#usize) (by decide))
  obtain rfl : r = 0#usize := UScalar.eq_of_val_eq vr
  obtain ⟨b,sh1,sh2⟩ : ∃ b, (1#u64 <<< (0#usize : Std.Usize) : Result Std.U64) = ok b ∧ Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 (0#usize : Std.Usize)) = b := by
    refine ⟨_,?_,rfl⟩
    change UScalar.shiftLeft_UScalar 1#u64 0#usize = _
    simp only [UScalar.shiftLeft_UScalar,UScalar.shiftLeft,show (0#usize : Std.Usize).val < UScalarTy.U64.numBits from by decide,ite_true]
    refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
    have none_ : (UScalar.cast .U32 (0#usize : Std.Usize) : Std.U32) = 0#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
    rw [none_]; rfl
  have less : ¬ (0#usize : Std.Usize) ≥ alloc.vec.Vec.len used.seen.words := by
    show ¬ (alloc.vec.Vec.len used.seen.words).val ≤ (0#usize : Std.Usize).val
    simp [one]
  have at_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) used.seen.words 0#usize = ok (used.seen.words.val[0]'(by omega)) :=
    at_vec (List.getElem?_eq_getElem (by rw [one]; decide))
  have change_ : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) used.seen.words 0#usize = ok (used.seen.words.val[0]'(by omega),used.seen.words.set 0#usize) := by
    rw [alloc.vec.Vec.index_mut_slice_index]; simp only [alloc.vec.Vec.index_mut_usize,← alloc.vec.Vec.index_slice_index,at_]; exact Straight.pass rfl _
  have added : ∀ c : Bool, ∃ l, used.seen.len + core.convert.num.FromUsizeBool.from c = ok l ∧ Std.Usize.wrapping_add used.seen.len (core.convert.num.FromUsizeBool.from c) = l ∧ l.val ≤ n+1 := by
    intro c
    have small : (core.convert.num.FromUsizeBool.from c).val ≤ 1 := by cases c <;> decide
    obtain ⟨l,a1,a2,vl⟩ := Straight.plusSize used.seen.len (core.convert.num.FromUsizeBool.from c) (by scalar_tac)
    exact ⟨l,a1,a2,by omega⟩
  obtain ⟨l,a1,a2,vl⟩ := added (decide ((used.seen.words.val[0]'(by omega) &&& b) = 0#u64))
  have insert_ : bald_macho_name_map.NameSet.insert used.seen 0#u32 = ok (decide ((used.seen.words.val[0]'(by omega) &&& b) = 0#u64),⟨used.seen.words.set 0#usize (used.seen.words.val[0]'(by omega) ||| b),l⟩) := by
    unfold bald_macho_name_map.NameSet.insert
    rw [show bald_macho_names.NameId.index 0#u32 = ok 0#usize from congrArg ok (zero_size _ rfl),bind_ok]
    refine (Straight.pass div _).trans ((Straight.pass rem _).trans ?_)
    simp only [sh1,sh2,lift,bind_ok,less,ite_false,at_,change_,uncurry_apply_pair,a1,a2]
  have after : (used.seen.words.set 0#usize (used.seen.words.val[0]'(by omega) ||| b)).val.length = 1 := by simp [one]
  unfold UsedImports.push
  rw [insert_,bind_ok]
  simp only [uncurry_apply_pair]
  split
  · obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec used.symbols (0#u32 : Std.U32) (by scalar_tac))
    exact ⟨_,Straight.pass push _,after,vl,by rw [vv]; simp; omega⟩
  · exact ⟨_,rfl,after,vl,by show used.symbols.val.length ≤ _; omega⟩

theorem globals_ {used : UsedImports} (h : Few used 0) : ∃ used' bs, Slots.globals slots (slice [0#u32]) 0x4000#u64 8#u64 used (alloc.vec.Vec.new bald_macho_opcodes.Bind) = ok (.Ok (),used',bs) ∧
    Few used' 1 ∧ bs.val = [cell] := by
  obtain ⟨used',push,h'⟩ := uses_ h (by decide)
  obtain ⟨bs,put,bv⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new bald_macho_opcodes.Bind) cell (by simp; scalar_tac))
  obtain ⟨z,a,b,_⟩ := Straight.plus64 0x4000#u64 8#u64 (by scalar_tac)
  have v : (slice [0#u32]).val = [0#u32] := slice_val (by decide)
  have n0 := (LoopRounds.item (slice [0#u32]) 0 (0#u32 : Std.U32) [] (by rw [v]; rfl)).1
  have n1 := LoopRounds.noItem (slice [0#u32]) 1 (by rw [v]; rfl)
  refine ⟨used',bs,?_,h',by rw [bv]; simp⟩
  unfold Slots.globals
  refine (Straight.pass (x := (⟨slice [0#u32],0⟩ : core.slice.iter.Iter bald_macho_names.NameId)) rfl _).trans ?_
  unfold Slots.globals_loop
  rw [LoopRounds.more (y := (⟨slice [0#u32],1⟩,used',bs,z)) (by
      simp only [Slots.globals_loop.body,n0,bind_ok,uncurry_apply_pair,push,show Slots.bind _ 0#u32 0x4000#u64 = _ from bound_,core.result.Result.Insts.CoreOpsTry.branch,put,a,b,lift]),
    LoopRounds.last (y := (.Ok (),used',bs)) (by simp only [Slots.globals_loop.body,n1,bind_ok,uncurry_apply_pair])]

theorem direct_ {used : UsedImports} {bs : alloc.vec.Vec bald_macho_opcodes.Bind} (h : Few used 1) (bv : bs.val = [cell]) : ∃ used' bs', UsedImports.bind used pointers.direct_binds bs = ok (used',bs') ∧
    bs'.val = [cell,bind_] := by
  obtain ⟨used',push,h'⟩ := uses_ h (by decide)
  obtain ⟨bs',put,bv'⟩ := Straight.result (alloc.vec.Vec.push_spec bs bind_ (by rw [bv]; simp; scalar_tac))
  have yields := core.iter.traits.iterator.Iterator.Yields.ofVec pointers.direct_binds
  rw [show pointers.direct_binds.val = [⟨0#u32,bind_⟩] from vec_val (by decide)] at yields
  cases yields with
  | cons next rest =>
  cases rest with
  | nil last =>
  refine ⟨used',bs',?_,by rw [bv',bv]; rfl⟩
  unfold UsedImports.bind
  refine (Straight.pass rfl _).trans ?_
  unfold UsedImports.bind_loop
  rw [LoopRounds.more (y := (_,used',bs')) (by exact (Straight.pass next _).trans ((Straight.pass push _).trans ((Straight.pass put _).trans rfl))),
    LoopRounds.last (y := (used',bs')) (by exact (Straight.pass last _).trans rfl)]

theorem nothing {α : Type} : (slice ([] : List α)).val = [] := slice_val (Nat.zero_le _)
theorem locals_ : Slots.local slots imports empty_ (slice []) (slice []) false pointers = ok (.Ok (),pointers) := by
  have none_ : bald_macho_name_map.NameSet.is_empty empty_ = ok true := by simp [bald_macho_name_map.NameSet.is_empty,empty_]
  have a : ∀ sh rs, Slots.slide_threads slots (slice []) sh rs = ok (.Ok (),rs) := by
    intro sh rs
    have n := LoopRounds.noItem (slice ([] : List (Std.U64 × Std.U64))) 0 (by rw [nothing]; rfl)
    unfold Slots.slide_threads
    refine (Straight.pass (x := (⟨slice [],0⟩ : core.slice.iter.Iter (Std.U64 × Std.U64))) rfl _).trans ?_
    unfold Slots.slide_threads_loop
    rw [LoopRounds.last (y := (.Ok (),rs)) (by simp only [Slots.slide_threads_loop.body,n,bind_ok,uncurry_apply_pair])]
  have b : ∀ sh rs, Slots.slide slots (slice []) sh rs = ok (.Ok (),rs) := by
    intro sh rs
    have n := LoopRounds.noItem (slice ([] : List Std.U64)) 0 (by rw [nothing]; rfl)
    unfold Slots.slide
    refine (Straight.pass (x := (⟨slice [],0⟩ : core.slice.iter.Iter Std.U64)) rfl _).trans ?_
    unfold Slots.slide_loop
    rw [LoopRounds.last (y := (.Ok (),rs)) (by simp only [Slots.slide_loop.body,n,bind_ok,uncurry_apply_pair])]
  unfold Slots.local
  refine (Straight.pass (x := (⟨[]⟩ : std.collections.hash.set.HashSet Std.U64)) rfl _).trans ?_
  simp only [none_,bind_ok,ite_true,Bool.false_eq_true,ite_false,a,b,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch]

theorem threads_ (used : UsedImports) (bs) : Slots.threads slots (slice []) 0x5000#u64 used bs = ok (.Ok (),used,bs) := by
  have n := LoopRounds.noItem (slice ([] : List (bald_macho_ids.TlvpSlotId × bald_macho_names.NameId))) 0 (by rw [nothing]; rfl)
  unfold Slots.threads
  refine (Straight.pass (x := (⟨slice [],0⟩ : core.slice.iter.Iter (bald_macho_ids.TlvpSlotId × bald_macho_names.NameId))) rfl _).trans ?_
  unfold Slots.threads_loop
  rw [LoopRounds.last (y := (.Ok (),used,bs)) (by simp only [Slots.threads_loop.body,n,bind_ok,uncurry_apply_pair])]

theorem libraries_ : librariesOf input = ok libraries := by
  have flat_ : ∃ d, bald_macho_ids.DylibOrdinal.from_raw (core.convert.num.FromI64I8.from bald_macho_types.BIND_SPECIAL_DYLIB_FLAT_LOOKUP) = ok d := ⟨_,rfl⟩
  obtain ⟨d,flat_⟩ := flat_
  have maps : plan.closure.Insts.CoreOpsFunctionFnMutTupleNameIdPairNameIdDylibOrdinal.call_mut libraries 0#u32 = ok ((0#u32,1#i64),libraries) := by
    unfold plan.closure.Insts.CoreOpsFunctionFnMutTupleNameIdPairNameIdDylibOrdinal.call_mut
    simp only [first_library,bind_ok,core.option.Option.copied,lift,flat_,core.option.Option.unwrap_or]
  unfold librariesOf
  refine (Straight.pass (x := ()) rfl _).trans ((Straight.pass rfl _).trans ?_)
  unfold core.iter.traits.iterator.Iterator.collect.default
  have next_ : core.iter.adapters.map.Map.next bald_macho_name_map.SetIter.Insts.CoreIterTraitsIteratorIteratorNameId plan.closure.Insts.CoreOpsFunctionFnMutTupleNameIdPairNameIdDylibOrdinal
      ⟨(),libraries⟩ = ok (some (0#u32,1#i64),⟨(),libraries⟩) := by
    unfold core.iter.adapters.map.Map.next
    refine (Straight.pass (x := (some 0#u32,())) rfl _).trans ?_
    exact (Straight.pass maps _).trans rfl
  exact (Straight.pass rfl _).trans ((Straight.pass next_ _).trans rfl)

theorem big : 2^32-1 ≤ Std.Usize.max := by scalar_tac
theorem room_r {rs : List bald_macho_opcodes.Rebase} (v : rs = [slide_]) : ∀ first rest, (first :: rest).Perm rs → (MachoOpcodeRebase.stream 8 first rest).size+8 ≤ Std.Usize.max := by
  intro first rest perm
  rw [v] at perm
  obtain ⟨rfl,rfl⟩ := List.cons.inj (List.perm_singleton.mp perm)
  have : (MachoOpcodeRebase.stream 8 slide_ []).size ≤ 100 := by decide +kernel
  have := big; omega
theorem room_b {bs : List bald_macho_opcodes.Bind} (v : bs = [cell,bind_]) : (MachoOpcodeBinds.stream bs).size+8 ≤ Std.Usize.max := by
  have : (MachoOpcodeBinds.stream bs).size ≤ 100 := by rw [v]; decide +kernel
  have := big; omega
theorem room_w : ∀ l s, l.Perm (vec ([] : List bald_macho_opcodes.WeakBind)).val → (∀ x ∈ s, x ∈ (slice ([] : List (Slice Std.U8))).val.map (·.val)) → s.Nodup → (MachoOpcodeWeak.stream l s).size+8 ≤ Std.Usize.max := by
  intro l s perm sub _
  rw [show (vec ([] : List bald_macho_opcodes.WeakBind)).val = [] from vec_val (Nat.zero_le _)] at perm
  obtain rfl := List.perm_nil.mp perm
  obtain rfl : s = [] := List.eq_nil_iff_forall_not_mem.mpr fun x m => by have := sub x m; rw [nothing] at this; cases this
  have : (MachoOpcodeWeak.stream [] []).size ≤ 100 := by decide +kernel
  have := big; omega

theorem wide : bald_macho_core.Arch.is_64 .Arm64 = ok true := (Straight.pass (x := some bald_macho_core.Arch64.Arm64) rfl _).trans rfl
theorem size_ : bald_macho_core.Arch.ptr_size .Arm64 = ok 8#u64 := by
  unfold bald_macho_core.Arch.ptr_size; exact (Straight.pass wide _).trans rfl
theorem planned (par : bald_par.Par) : ∃ out r b w rs bs, plan par input = ok (.Ok out) ∧ out.fixups = .Classic r b w ∧ rs.val = [slide_] ∧ bs.val = [cell,bind_] ∧
    bald_macho_finish_dyld.bald_macho_dyld.encode_rebase_for_width rs .Bits64 = ok (.Ok r) ∧ bald_macho_finish_dyld.bald_macho_dyld.encode_bind bs = ok (.Ok b) ∧
    bald_macho_finish_dyld.bald_macho_dyld.encode_weak_bind (vec []) (slice []) = ok (.Ok w) := by
  have e1 : bald_macho_core.OutputMode.has_dyld input.mode.output = ok true := by
    unfold bald_macho_core.OutputMode.has_dyld
    exact (Straight.pass (x := false) rfl _).trans (by simp)
  obtain ⟨used0,make0,h0⟩ : ∃ u, UsedImports.Insts.CoreDefaultDefault.default = ok u ∧ Few u 0 := by
    refine ⟨⟨alloc.vec.Vec.new _,⟨vec [0#u64],0#usize⟩⟩,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),?_⟩
    exact ⟨by rw [vec_val (by decide)]; rfl,Nat.le_refl _,by simp⟩
  obtain ⟨used1,bs1,run1,h1,v1⟩ := globals_ h0
  obtain ⟨used2,bs2,run2,v2⟩ := direct_ h1 v1
  have small : (0#u8 : Std.U8).val ≤ 1 := by decide
  obtain ⟨rs,rep,rv⟩ : ∃ rs, Coalesced.repeat { names := input.context.names, imports := input.context.imported_weak_defs } (alloc.vec.Vec.deref bs2) false pointers.rebases pointers.weak_binds = ok (rs,vec []) ∧ rs.val = [slide_] := by
    have shown : (alloc.vec.Vec.deref pointers.weak_binds).val = [] := by simp [alloc.vec.Vec.deref,pointers,vec_val]
    have n := LoopRounds.noItem (alloc.vec.Vec.deref pointers.weak_binds) 0 (by rw [shown]; rfl)
    refine ⟨pointers.rebases,?_,vec_val (by decide)⟩
    unfold Coalesced.repeat
    simp only [Bool.false_eq_true,ite_false]
    refine (Straight.pass (x := pointers.rebases) rfl _).trans ((Straight.pass (x := (⟨alloc.vec.Vec.deref pointers.weak_binds,0⟩ : core.slice.iter.Iter bald_macho_opcodes.WeakBind)) rfl _).trans ?_)
    unfold Coalesced.repeat_loop1
    rw [LoopRounds.last (y := pointers.rebases) (by simp only [Coalesced.repeat_loop1.body,n,bind_ok,uncurry_apply_pair])]
    exact (Straight.pass rfl _).trans ((Straight.pass (by simp [bald_macho_name_map.NameSet.is_empty,input,empty_] : _ = ok true) _).trans rfl)
  obtain ⟨r,re,_⟩ : ∃ r, bald_macho_finish_dyld.bald_macho_dyld.encode_rebase_for_width rs .Bits64 = ok (.Ok r) ∧ True := by
    rw [rebases_same]
    obtain ⟨r,run,_⟩ := MachoTableReads.rebases_runs (room_r rv) (by rw [rv]; intro r m; obtain rfl := List.mem_singleton.mp m; exact ⟨by decide,by change (0x18#u64 : Std.U64).val+8 ≤ _; scalar_tac⟩)
    exact ⟨r,run,trivial⟩
  obtain ⟨b,be,_⟩ : ∃ r, bald_macho_finish_dyld.bald_macho_dyld.encode_bind (alloc.vec.Vec.deref bs2) = ok (.Ok r) ∧ True := by
    have v : (alloc.vec.Vec.deref bs2).val = [cell,bind_] := by simpa [alloc.vec.Vec.deref] using v2
    rw [binds_same]
    obtain ⟨r,run,_⟩ := MachoTableReads.binds_runs (room_b v) (by rw [v]; intro r m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl | rfl <;> exact ⟨by decide,by decide⟩)
    exact ⟨r,run,trivial⟩
  obtain ⟨w,we,_⟩ : ∃ r, bald_macho_finish_dyld.bald_macho_dyld.encode_weak_bind (vec []) (slice []) = ok (.Ok r) ∧ True := by
    have a : alloc.vec.Vec.is_empty (vec ([] : List bald_macho_opcodes.WeakBind)) = ok true := by simp [alloc.vec.Vec.is_empty,vec_val]
    have b : core.slice.Slice.is_empty (slice ([] : List (Slice Std.U8))) = ok true := by simp [core.slice.Slice.is_empty,Slice.length,nothing]
    unfold bald_macho_finish_dyld.bald_macho_dyld.encode_weak_bind
    simp only [a,b,bind_ok,ite_true]
    exact ⟨_,rfl,trivial⟩
  obtain ⟨names_,l1,rest⟩ := bound libraries_
  obtain ⟨each_,l2,l3⟩ := bound rest
  have none_ : bald_macho_name_map.NameSet.is_empty empty_ = ok true := by simp [bald_macho_name_map.NameSet.is_empty,empty_]
  have no_weak : alloc.vec.Vec.is_empty pointers.weak_binds = ok true := by simp [alloc.vec.Vec.is_empty,pointers,vec_val]
  refine ⟨⟨.Classic r b w,false,vec [],used2.symbols,libraries⟩,r,b,w,rs,alloc.vec.Vec.deref bs2,?_,rfl,rv,by simpa [alloc.vec.Vec.deref] using v2,re,be,we⟩
  unfold plan
  refine (Straight.pass (x := (⟨[]⟩ : std.collections.hash.set.HashSet Std.U64)) rfl _).trans ((Straight.pass (x := true) rfl _).trans ((Straight.pass (x := 0#usize) rfl _).trans
    ((Straight.pass (seg_is (n := 0#usize) (k := 0#u8) rfl) _).trans ((Straight.pass l1 _).trans ((Straight.pass l2 _).trans ((Straight.pass l3 _).trans ((Straight.pass (x := vec []) rfl _).trans
    ((Straight.pass make0 _).trans ((Straight.pass e1 _).trans ?_)))))))))
  refine (Straight.pass (x := core.result.Result.Ok pointers) rfl _).trans ?_
  refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue pointers) rfl _).trans ((Straight.pass locals_ _).trans ?_)
  refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue ()) rfl _).trans ((Straight.pass size_ _).trans ((Straight.pass run1 _).trans ?_))
  refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue ()) rfl _).trans ((Straight.pass (threads_ used1 bs1) _).trans ?_)
  refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue ()) rfl _).trans ((Straight.pass run2 _).trans ((Straight.pass none_ _).trans ?_))
  refine (Straight.pass (x := (bs2,pointers.weak_binds)) rfl _).trans ((Straight.pass no_weak _).trans ?_)
  refine (Straight.pass (x := false) ((Straight.pass none_ _).trans rfl) _).trans ?_
  refine (Straight.pass rep _).trans ((Straight.pass wide _).trans ((Straight.pass (x := bald_macho_finish_dyld.bald_macho_dyld.PointerWidth.Bits64) rfl _).trans ((Straight.pass re _).trans ?_)))
  refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue r) rfl _).trans ((Straight.pass be _).trans ?_)
  refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue b) rfl _).trans ((Straight.pass we _).trans ?_)
  exact (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue w) rfl _).trans rfl

/-! ## The finished file -/

/-- The cell, and the section with the object's pointers. The second one holds the address of the section. -/
def memory : ByteArray := ⟨#[0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x10,0x80,0,0,0,0,0,0]⟩
def region (label : String) (address offset stored : Nat) : MachoLink.Segment := ⟨⟨label,address,0x4000,offset,stored,true,true,false⟩,3,0⟩
def view : View := { (default : View) with
  arch := .arm64
  segments := #[region "__TEXT" 0 0 0,region "__GOT" 0x4000 0 8,region "__DATA" 0x8000 8 0x20]
  sections := #[⟨"__GOT","__got",0x4000,8,0,3,6,0,0⟩] }

theorem positions {z q : Nat} (h : view.position z 8 = some q) : q+8 ≤ 40 := by
  simp only [View.position,show view.segments.toList = [region "__TEXT" 0 0 0,region "__GOT" 0x4000 0 8,region "__DATA" 0x8000 8 0x20] from rfl,List.findSome?_cons,List.findSome?_nil,CoreLink.Region.position,region] at h
  split at h
  · rename_i e; cases h
    split at e <;> simp at e
    rename_i c; omega
  · split at h
    · rename_i e; cases h
      split at e <;> simp at e
      rename_i c; simp at c; omega
    · split at h
      · rename_i e; cases h
        split at e <;> simp at e
        rename_i c; simp at c; omega
      · cases h
def now (z : Nat) : Int := ((view.position z 8).map fun q => Relr.Elf.number memory q 8).getD 0

theorem kept (rest : ByteArray) {q : Nat} (h : q+8 ≤ 40) : CoreLink.field (memory++rest) q 8 = .ok (Relr.Elf.number memory q 8) := by
  unfold CoreLink.field
  have s : memory.size = 40 := rfl
  rw [ite_eq_left (by rw [ByteArray.size_append,s]; omega)]
  refine congrArg _ ?_
  unfold Relr.Elf.number Relr.Store.read
  refine congrArg _ (List.map_congr_left fun i m => ?_)
  have less : q+i < 40 := by have := List.mem_range.mp m; omega
  unfold Relr.Elf.bytes
  rw [dite_eq_left (show q+i < (memory++rest).size by rw [ByteArray.size_append,s]; omega),dite_eq_left (show q+i < memory.size by rw [s]; exact less)]
  exact congrArg _ (ByteArray.getElem_append_left (by rw [s]; exact less))
theorem small_ : ∀ q < 33, Relr.Elf.number memory q 8 < 2^64 := by decide +kernel
theorem now_there : now 0x8018 = 0x8010 := by decide +kernel

/-! ## What layout, reading and the image say -/

section
open MachoLink MachoLink.Meaning MachoLink.Bald MachoTwoPointers

def segs : SlotSegments := MachoSlotStage.segmentsOf input 0#u8
theorem data_ : segs.data.val = [low_,high_] := segs_val

theorem slots_of : slotsOf input.fixups.imports = [] := by
  show (vec ([] : List _)).val ++ (vec ([] : List _)).val = []
  rw [vec_val (Nat.zero_le _)]; rfl
theorem among_empty (n : Std.U32) : among empty_ n = false := by
  have none_ : ∀ i, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) (alloc.vec.Vec.deref empty_.words) i = ok none := by
    intro i
    have : (alloc.vec.Vec.deref empty_.words).val = [] := by simp [alloc.vec.Vec.deref,empty_,vec_val]
    simp [core.slice.Slice.get,core.slice.index.Usize.get,this]
  obtain ⟨z,div,_⟩ := Straight.result (Usize.div_spec (UScalar.cast .Usize n) (y := 64#usize) (by decide))
  refine among_is ?_
  unfold bald_macho_name_map.NameSet.contains
  exact (Straight.pass (x := UScalar.cast .Usize n) rfl _).trans ((Straight.pass div _).trans ((Straight.pass (none_ z) _).trans rfl))
theorem index_ : bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index () 0#u32 = ok (slice other) := rfl
theorem other_ : textOf other = "_other" := by decide +kernel
theorem called_ : MachoSlotRequests.nameOf () 0#u32 = "_other" := by
  rw [← called_is ⟨slice other,index_,rfl⟩,slice_val (by decide)]; exact other_
theorem only_ {n : Std.U32} {text} (h : Called () n text) : n = 0#u32 ∧ text = other := by
  obtain ⟨c,run,rfl⟩ := h
  by_cases zero : n = 0#u32
  · subst zero
    cases ParFold.same (index_.symm.trans run)
    exact ⟨rfl,slice_val (by decide)⟩
  · exfalso
    have : bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index () n = (if n = 0#u32 then ok (slice other) else fail .panic) := rfl
    rw [this,ite_eq_right zero] at run
    simp at run
theorem cells_ : cells input 8#u64 = [(0x4000,.bind "_other" 0)] := by
  have a : input.fixups.tlvp_rebases.val = [] := nothing
  have b : input.fixups.local_got_rebases.val = [] := nothing
  have c : input.fixups.got_names.val = [0#u32] := slice_val (by decide)
  have d : input.fixups.tlvp_imports.val = [] := nothing
  unfold cells
  simp only [slots_of,a,b,c,d]
  simp [List.zipIdx,show input.context.names = () from rfl,called_]
  rfl
theorem rooms : ∀ text size, text.val = textNumber input → bald_macho_core.Arch.ptr_size input.mode.arch = ok size → Rooms input text size ∧
      ∀ z o, (z,o) ∈ cells input size → Inside (MachoSlotStage.segmentsOf input text) z ∧
        ∀ d ∈ input.image.layout.data_segs.val, d.vmaddr.val ≤ z → z < d.vmaddr.val+d.vmsize.val → z+8 ≤ d.vmaddr.val+d.vmsize.val := by
  intro text size low is
  replace low : text.val ≤ 1 := by rw [low]; decide
  cases ParFold.same (size_.symm.trans is)
  have data : input.image.layout.data_segs.val = [low_,high_] := vec_val (by decide)
  have shown : (MachoSlotStage.segmentsOf input text).data.val = [low_,high_] := segs_val
  refine ⟨⟨?_,?_,?_,?_,fun _ => among_empty⟩,?_⟩
  · rw [data]; simp; omega
  · rw [data]; simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro d (rfl | rfl) <;> decide
  · rw [show input.fixups.got_names.val = [0#u32] from slice_val (by decide)]; decide
  · rw [show input.fixups.tlvp_imports.val = [] from nothing]; simp
  · intro z o m
    rw [cells_] at m
    cases List.mem_singleton.mp m
    refine ⟨⟨low_,by rw [shown]; simp,by decide,by decide⟩,?_⟩
    rw [data]; simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro d (rfl | rfl) <;> decide

theorem shows_ : Shows segs view := by
  refine ⟨by rw [data_]; decide,?_,by rw [data_]; simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro d (rfl | rfl) <;> decide⟩
  rw [data_]
  intro k d h
  match k, h with
  | 0, h => cases h; exact ⟨_,rfl,rfl,rfl⟩
  | 1, h => cases h; exact ⟨_,rfl,rfl,rfl⟩
theorem whole_slide : Whole segs slide_.seg.val slide_.seg_off.val := ⟨by decide,high_,by rw [data_]; rfl,by decide⟩
theorem whole_bind : Whole segs bind_.seg.val bind_.seg_off.val := ⟨by decide,high_,by rw [data_]; rfl,by decide⟩
theorem whole_cell : Whole segs cell.seg.val cell.seg_off.val := ⟨by decide,low_,by rw [data_]; rfl,by decide⟩

def file (r b w : List Std.U8) : ByteArray := memory++(LinkBytes.bytes r++LinkBytes.bytes b++LinkBytes.bytes w)
def draft (r b w : List Std.U8) : MachoLink.Image.Draft := ⟨view,{ rebase := some ⟨"rebase",40,r.length⟩, bind := some ⟨"bind",40+r.length,b.length⟩, weak := some ⟨"weak",40+r.length+b.length,w.length⟩ }⟩

theorem filed {rs : alloc.vec.Vec bald_macho_opcodes.Rebase} {bs : Slice bald_macho_opcodes.Bind} {r b w : alloc.vec.Vec Std.U8} (rv : rs.val = [slide_]) (bv : bs.val = [cell,bind_])
    (re : bald_macho_finish_dyld.bald_macho_dyld.encode_rebase_for_width rs .Bits64 = ok (.Ok r)) (be : bald_macho_finish_dyld.bald_macho_dyld.encode_bind bs = ok (.Ok b))
    (we : bald_macho_finish_dyld.bald_macho_dyld.encode_weak_bind (vec []) (slice []) = ok (.Ok w)) :
    ∃ v, Filed (file r.val b.val w.val) (draft r.val b.val w.val) v segs now r.val b.val w.val ∧ v.sections = view.sections ∧ v.dependencies = view.dependencies := by
  have nr := LinkBytes.bytes_size r.val
  have nb := LinkBytes.bytes_size b.val
  have nw := LinkBytes.bytes_size w.val
  have ar : CoreLink.At (file r.val b.val w.val) 40 (LinkBytes.bytes r.val) := ⟨memory,LinkBytes.bytes b.val++LinkBytes.bytes w.val,by simp only [file,ByteArray.append_assoc],rfl⟩
  have ab : CoreLink.At (file r.val b.val w.val) (40+r.val.length) (LinkBytes.bytes b.val) :=
    ⟨memory++LinkBytes.bytes r.val,LinkBytes.bytes w.val,by simp only [file,ByteArray.append_assoc],by rw [ByteArray.size_append,nr]; rfl⟩
  have aw : CoreLink.At (file r.val b.val w.val) (40+r.val.length+b.val.length) (LinkBytes.bytes w.val) :=
    ⟨memory++LinkBytes.bytes r.val++LinkBytes.bytes b.val,.empty,by simp only [file,ByteArray.append_assoc,ByteArray.append_empty],by rw [ByteArray.size_append,ByteArray.size_append,nr,nb]; rfl⟩
  have none_ : (vec ([] : List bald_macho_opcodes.WeakBind)).val = [] := vec_val (Nat.zero_le _)
  obtain ⟨ps,h1,_⟩ := MachoTableReads.rebases_right ((rebases_same rs).symm.trans re) (room_r rv) (t := ⟨"rebase",40,r.val.length⟩) (view := view) ar rfl
    (fun x m => by
      rw [rv] at m; obtain rfl := List.mem_singleton.mp m
      obtain ⟨a,f,c,_⟩ := whole_slide.shown shows_
      exact ⟨a,f,c⟩)
    (fun x m => by
      rw [rv] at m; obtain rfl := List.mem_singleton.mp m
      exact ⟨32,by decide +kernel,by simp only [file,ByteArray.size_append]; have : memory.size = 40 := rfl; omega⟩)
  have h2 := MachoTableReads.binds_right ((binds_same bs).symm.trans be) (room_b bv) (t := ⟨"bind",40+r.val.length,b.val.length⟩) (view := view) ab rfl
    (fun x m => by
      rw [bv] at m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      have clean : 0#u8 ∉ name_.val := by rw [name_val]; decide
      have u : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
      rcases m with rfl | rfl
      · obtain ⟨a,f,c,_⟩ := whole_cell.shown shows_
        exact ⟨a,by decide,clean,f,by omega⟩
      · obtain ⟨a,f,c,_⟩ := whole_bind.shown shows_
        exact ⟨a,by decide,clean,f,by omega⟩)
  obtain ⟨qs,names,h3,_⟩ := MachoTableReads.weak_right ((weak_same _ _).symm.trans we) room_w (t := ⟨"weak",40+r.val.length+b.val.length,w.val.length⟩) (view := view) aw rfl
    (fun x m => by rw [none_] at m; cases m) (fun x m => by rw [nothing] at m; cases m)
  have made : ∃ v, MachoLink.Image.tables (file r.val b.val w.val) (draft r.val b.val w.val) = .ok v ∧ v.sections = view.sections ∧ v.dependencies = view.dependencies := by
    unfold MachoLink.Image.tables
    simp only [draft,MachoLink.Image.optional,h1,h2,h3]
    exact ⟨_,rfl,rfl,rfl⟩
  obtain ⟨v,made,sections,dependencies⟩ := made
  refine ⟨v,⟨made,rfl,rfl,⟨ar,rfl⟩,⟨ab,rfl⟩,⟨aw,rfl⟩,shows_,?_⟩,sections,dependencies⟩
  intro d _ z _ _ q at_
  replace at_ : view.position z 8 = some q := at_
  have room := positions at_
  rw [show file r.val b.val w.val = memory++_ from rfl,kept _ room]
  refine congrArg _ ?_
  have := small_ q (by omega)
  unfold now; rw [at_]; simp only [Option.map_some,Option.getD_some]
  omega

def nowhere : Nat → Piece × Nat × MachoLink.Fixup → Prop := fun _ _ => False
theorem site_is {s : Seen} {z f q y stored} (h : Site link s placed nowhere z f q y stored) : f = 0 ∧ Asked z q stored ∧ _root_.MachoLink.Bald.Field link s placed 0 z f q y stored := by
  cases h with
  | entry at_ => cases at_
  | field is =>
    obtain ⟨rfl,rfl,asked⟩ := field_is is
    exact ⟨rfl,asked,is⟩

theorem order_far : order link 0 0 q0 = .bind "_other" 0 := by
  change MachoLink.Bald.orderOf link (.global "_other") _ _ = _
  unfold MachoLink.Bald.orderOf
  simp only [home_]
  exact congrArg _ (by with_unfolding_all rfl)
theorem order_near : order link 0 256 q1 = .slide := by with_unfolding_all rfl

theorem only_library {n : Std.U32} {g} (lib : bald_macho_name_map.NameMap.get libraries n = ok (some g)) : n = 0#u32 ∧ g = 1#i64 := by
  have slots : libraries.slots.val = [1#u32] := vec_val (by decide)
  by_cases zero : n = 0#u32
  · subst zero
    cases ParFold.same (first_library.symm.trans lib); exact ⟨rfl,rfl⟩
  · exfalso
    have past : libraries.slots.val[(UScalar.cast .Usize n : Std.Usize).val]? = none := by
      rw [slots]
      rw [List.getElem?_eq_none_iff]
      have v : (UScalar.cast .Usize n : Std.Usize).val = n.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le n.bv.isLt (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))
      have : n.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      rw [v]; simp; omega
    have none_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) (alloc.vec.Vec.deref libraries.slots) (UScalar.cast .Usize n) = ok none := by
      refine congrArg ok ?_
      change (alloc.vec.Vec.deref libraries.slots).val[(UScalar.cast .Usize n : Std.Usize).val]? = none
      rw [show (alloc.vec.Vec.deref libraries.slots).val = libraries.slots.val by simp [alloc.vec.Vec.deref]]; exact past
    have found : bald_macho_name_map.NameMap.find libraries n = ok none := by
      unfold bald_macho_name_map.NameMap.find
      simp only [bald_macho_names.NameId.index,lift,bind_ok,none_]
    unfold bald_macho_name_map.NameMap.get at lib
    simp only [found,bind_ok,core.option.Try.branch] at lib
    cases ParFold.same lib
theorem tables_ (v : View) (deps : v.dependencies = #[]) : MachoSlotStage.Tables input link v libraries fun _ => false where
  known n g w lib weak := by
    obtain ⟨rfl,rfl⟩ := only_library lib
    cases ParFold.same (has_first.symm.trans weak)
    refine ⟨library_,?_,?_,?_,rfl⟩
    · rw [show input.context.names = () from rfl,called_]; exact home_
    · unfold MachoLink.Meaning.source; rw [deps]; rfl
    · rw [show input.context.names = () from rfl,called_]; unfold Link.optional; rw [show link.strict = {} from rfl]; simp
  searched text := rfl
  gots n m := by
    rw [show input.fixups.got_names.val = [0#u32] from slice_val (by decide)] at m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,first_library⟩
  threads p m := by rw [show input.fixups.tlvp_imports.val = [] from nothing] at m; cases m
  special n g lib := by rw [(only_library lib).2]; decide
  clean n text h := by rw [(only_ h).2]; decide
  one n m text h h' := (only_ h).1.trans (only_ h').1.symm
  mine n h := by rw [show among input.context.weak_defs n = false from among_empty n] at h; cases h

theorem table_ : (requests segs [slide_] [bind_] []).table = [(0x8018,.slide),(0x8010,.bind "_other" 0)] := by
  have p : placeOf segs slide_.seg slide_.seg_off = 0x8018 := by unfold placeOf spot; rw [data_]; rfl
  have q : placeOf segs bind_.seg bind_.seg_off = 0x8010 := by unfold placeOf spot; rw [data_]; rfl
  simp only [requests,Requests.table,List.map_cons,List.map_nil,boundOf,p,q,show bind_.name = name_ from rfl,name_val,other_]
  rfl

theorem inputs_ (s : Seen) : MachoSlotStage.Inputs input segs libraries x link s placed nowhere pointers := by
  have a : pointers.rebases.val = [slide_] := vec_val (by decide)
  have b : pointers.direct_binds.val = [⟨0#u32,bind_⟩] := vec_val (by decide)
  have c : pointers.weak_binds.val = [] := vec_val (Nat.zero_le _)
  refine ⟨?_,?_,?_,?_,?_,fun _ => ⟨?_,?_,?_⟩⟩
  · rw [a,b,c]
    change Pointed _ _ _ _ _ (requests segs [slide_] [bind_] []).table
    rw [table_]
    refine ⟨by decide,?_,?_,?_⟩
    · intro z f q y stored h _
      obtain ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩,_⟩ := site_is h
      · rw [order_far]; simp
      · rw [order_near]; simp
    · intro z o m
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
      rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨_,_,_,_,.field (near_field s),rfl,order_near.symm⟩
      · exact ⟨_,_,_,_,.field (far_field s),rfl,order_far.symm⟩
    · intro z o m i a at_ _ _
      obtain rfl : i = 0 := by
        cases i with
        | zero => rfl
        | succ i => cases at_
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
      rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨_,_,_,_,near_field s⟩
      · exact ⟨_,_,_,_,far_field s⟩
  all_goals first
    | (rw [a]; intro r m; obtain rfl := List.mem_singleton.mp m; first | exact whole_slide | rfl)
    | (rw [c]; intro r m; cases m)
    | (rw [b]; intro r m; obtain rfl := List.mem_singleton.mp m; first | exact whole_bind | rfl | exact ⟨0#u32,⟨slice other,index_,by rw [slice_val (by decide)]; exact name_val⟩,first_library,has_first⟩)

theorem added_ {s : Seen} (there : s.view.sections = view.sections) : Added x link s placed nowhere now (cells input 8#u64) [] [(0x4000,.global "_other",none)] := by
  rw [cells_]
  have apart {z f q y stored} (h : Site link s placed nowhere z f q y stored) : z ≠ 0x4000 := by
    obtain ⟨_,⟨rfl,_,_⟩ | ⟨rfl,_,_⟩,_⟩ := site_is h <;> decide
  refine ⟨?_,by decide,?_,?_,nofun,nofun,?_,?_,?_⟩
  · refine List.Perm.of_eq ?_
    simp only [List.nil_append,List.map_cons,List.map_nil,MachoLink.Bald.orderOf,home_]
  · intro z o m f q y stored h
    cases List.mem_singleton.mp m
    exact absurd rfl (apart h)
  · intro z f q y stored h none_
    obtain ⟨rfl,_⟩ := site_is h
    cases none_
  · intro c m i a at_ lt
    cases List.mem_singleton.mp m
    obtain rfl : i = 0 := by
      cases i with
      | zero => rfl
      | succ i => cases at_
    cases (at_ : some 0x8010 = some a)
    exact absurd lt (by decide)
  · intro c m
    cases List.mem_singleton.mp m
    refine ⟨?_,.inl ⟨library_,home_⟩⟩
    unfold Seen.cells Seen.around
    rw [there]; decide
  · intro z n via m
    cases List.mem_singleton.mp m
    exact ⟨by with_unfolding_all decide,nofun⟩

theorem stored_ (s : Seen) : Stored link s placed nowhere now := by
  intro z f q y stored h
  obtain ⟨rfl,asked,is⟩ := site_is h
  obtain ⟨a,at_,za,k,c,_,_,run⟩ := is.kept
  cases (at_ : some 0x8010 = some a)
  rcases asked with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · cases (field0 s 0x8010 c).symm.trans run
    refine ⟨nofun,?_,?_⟩
    · intro k n a target _ at_
      cases target
      exfalso
      rw [referent_] at at_
      unfold Link.address Link.resolve at at_
      rw [home_] at at_; cases at_
    · exact fun _ _ _ h => by cases h
  · cases (field1 s c).symm.trans run
    refine ⟨?_,nofun,nofun⟩
    rintro v ⟨⟩; exact now_there

/-- What `plan` asks for is what the run above gives. -/
theorem cell_is {signed} (signs : signed.keys = []) {r : bald_macho_opcodes.Bind} (h : Binds (slotsFor input 0#u8 signed libraries) 0x4000 0#u32 r) : r = cell := by
  have here_ := h.spot ⟨low_,by rw [show (slotsFor input 0#u8 signed libraries).segments.data.val = [low_,high_] from segs_val]; simp,by decide,by decide⟩
  obtain ⟨c,named,text⟩ := h.text
  obtain ⟨o,get,lib⟩ := h.library
  cases ParFold.same (index_.symm.trans named)
  cases ParFold.same (first_library.symm.trans get)
  have weak := ParFold.same (has_first.symm.trans h.optional)
  have sign := h.sign signs
  have add := h.addend
  obtain ⟨seg,off,library,label,addend,optional,auth⟩ := r
  simp only at here_ text lib weak sign add
  have label_ : label = name_ := alloc.vec.Vec.eq_iff _ _ |>.mpr (text.trans ((slice_val (by decide)).trans name_val.symm))
  have add_ : addend = 0#i64 := IScalar.eq_of_val_eq (by rw [add]; rfl)
  have place : seg = 1#u8 ∧ off = 0#u64 := by
    unfold spot at here_
    rw [show (slotsFor input 0#u8 signed libraries).segments.data.val = [low_,high_] from segs_val,show (slotsFor input 0#u8 signed libraries).segments.text = 0#u8 from rfl] at here_
    split at here_
    · rename_i past
      match e : seg.val-((0#u8 : Std.U8).val+1), here_ with
      | 0, here_ =>
        have one : seg.val = 1 := by change 0 < _ at past; change _ - (0+1) = 0 at e; omega
        simp [low_] at here_
        exact ⟨UScalar.eq_of_val_eq one,UScalar.eq_of_val_eq here_.2⟩
      | 1, here_ => simp [high_] at here_; omega
      | n+2, here_ => simp at here_
    · cases here_
  subst label_ add_
  obtain ⟨rfl,rfl⟩ := place
  subst lib weak sign
  rfl
theorem asked_rows {par : bald_par.Par} {q binds rs bs ws} (asks : MachoSlotStage.Asks par input 0#u8 q binds) (rows : ClassicRows input q binds rs bs ws) : rs = [slide_] ∧ bs = [cell,bind_] ∧ ws = [] := by
  obtain ⟨signed,libs,size,p,signs,l,s,merged⟩ := asks
  cases ParFold.same (libraries_.symm.trans l)
  cases ParFold.same (size_.symm.trans s)
  cases ParFold.same ((show bald_macho_link_util.collect_pointers par _ = ok (.Ok pointers) from rfl).symm.trans merged.collected)
  obtain ⟨_,⟨ws1,w1,w2⟩,ys,r1,r2⟩ := merged.own
  obtain ⟨gs,ts,is,g2,t2⟩ := merged.others
  rw [slots_of] at w2
  cases w2
  rw [show input.fixups.tlvp_rebases.val = [] from nothing,show input.fixups.local_got_rebases.val = [] from nothing] at r2
  obtain rfl : ys = [] := by simpa using r2
  rw [show input.fixups.tlvp_imports.val = [] from nothing] at t2
  cases t2
  rw [show input.fixups.got_names.val = [0#u32] from slice_val (by decide)] at g2
  cases g2 with
  | cons one rest =>
  cases rest
  have one := cell_is (signs rfl) one
  subst one
  rw [show pointers.rebases.val = [slide_] from vec_val (by decide)] at r1
  rw [show pointers.weak_binds.val = [] from vec_val (Nat.zero_le _)] at w1
  rw [show pointers.direct_binds.val = [⟨0#u32,bind_⟩] from vec_val (by decide)] at is
  obtain ⟨a,b,c⟩ := rows
  refine ⟨?_,?_,?_⟩
  · rw [a,r1,w1]; simp
  · rw [b,is]; rfl
  · rw [c,w1]
    have : input.context.imported_weak_defs.len = 0#usize := rfl
    simp [this]

theorem outside_ (f i : Nat) (p) : link.job.resolved.home (.own f i) ≠ .outside p := by
  unfold Resolved.home
  dsimp only
  split
  · unfold Resolved.symbolHome; split <;> nofun
  · nofun

/-- **dyld fills in both pointers and the cell of a small library.** -/
theorem finished (par : bald_par.Par) (c : MachoLink.Runtime.Contents) : ∃ out b v, plan par input = ok (.Ok out) ∧ link.Pointers (seen b v c) placed ∧ link.Cell (seen b v c) placed (.global "_other") 0x4000 none := by
  have dyld : bald_macho_core.OutputMode.has_dyld input.mode.output = ok true := by
    unfold bald_macho_core.OutputMode.has_dyld
    exact (Straight.pass (x := false) rfl _).trans (by simp)
  obtain ⟨out,r,b,w,rs,bs,run,is,rv,bv,re,be,we⟩ := planned par
  obtain ⟨v,filed_,sections,deps⟩ := filed rv bv re be we
  have done := MachoSlotStage.pointers_right (b := file r.val b.val w.val) (v := v) (c := c) (x := x) (l := link) (im := placed) (now := now) (weak := fun _ => false) (own := []) (cs := [(0x4000,.global "_other",none)]) (places := nowhere)
    run dyld rfl rfl rooms wide (fun x m => by rw [show input.context.strong_overrides.val = [] from nothing] at m; cases m) (by decide) rfl
    outside_
    (fun libs h => by cases ParFold.same (libraries_.symm.trans h); exact tables_ v deps)
    (fun text libs p low h h' => by
      cases ParFold.same (libraries_.symm.trans h)
      obtain rfl : text = 0#u8 := UScalar.eq_of_val_eq low
      cases ParFold.same ((show bald_macho_link_util.collect_pointers par _ = ok (.Ok pointers) from rfl).symm.trans h')
      exact inputs_ _)
    (fun size h => by cases ParFold.same (size_.symm.trans h); exact added_ sections)
    (stored_ _) (fun text low => by
      obtain rfl : text = 0#u8 := UScalar.eq_of_val_eq low
      rw [is]
      refine ⟨_,filed_,fun q binds rs' bs' ws' asks rows => ?_⟩
      obtain ⟨a,b,c⟩ := asked_rows asks rows
      refine ⟨⟨room_r a,room_b b,fun l s perm sub once => ?_⟩,fun x m => ?_⟩
      · rw [c] at perm; exact room_w l s (by rw [show (vec ([] : List bald_macho_opcodes.WeakBind)).val = [] from vec_val (Nat.zero_le _)]; exact perm) sub once
      · rw [a] at m; obtain rfl := List.mem_singleton.mp m
        refine ⟨32,?_,by simp only [file,ByteArray.size_append]; have : memory.size = 40 := rfl; omega⟩
        rw [show placeOf (MachoSlotStage.segmentsOf input 0#u8) slide_.seg slide_.seg_off = 0x8018 by unfold placeOf spot; rw [show (MachoSlotStage.segmentsOf input 0#u8).data.val = [low_,high_] from segs_val]; rfl]
        exact (by decide +kernel : view.position 0x8018 8 = some 32))
  exact ⟨out,_,v,run,done.1,done.2.1 _ _ _ (List.mem_singleton.mpr rfl)⟩
#print axioms finished
end
end MachoSlotExample
