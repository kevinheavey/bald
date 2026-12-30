import MachoStartStage
import MachoStartCases
import RunSteps
import ParFlat

/-! An object with one function to run at load, for which the assumptions of `initializers_right` hold: its table of pointers becomes one of offsets, which leads dyld
to the function. -/
open Aeneas Aeneas.Std Result bald_macho_init_offsets
open MachoStartRead MachoStartOrder MachoStartWrite MachoStartStage MachoStartCases
open LinkBytes (bytes)
open MachoLink (Piece Fixup)
open MachoLink.Meaning (Link Seen)
namespace MachoStartExample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem vec_val {α : Type} {xs : List α} (h : xs.length ≤ 100) : (vec xs).val = xs := by
  have : xs.length ≤ Std.Usize.max := by scalar_tac
  simp [vec,this]
theorem slice_val {α : Type} {xs : List α} (h : xs.length ≤ 100) : (slice xs).val = xs := by
  have : xs.length ≤ Std.Usize.max := by scalar_tac
  simp [slice,this]

/-! ## Bald's tables -/

def record : Info := field 0#i32 0
def rows : bald_macho_input.MachoSection := part 9#u32 [record]
def source : bald_macho_input.MachoObject := object zeros [part 0#u32 [],rows]
def inputs : Slice bald_macho_input.MachoObject := slice [source]

theorem inputs_val : inputs.val = [source] := slice_val (by decide)
theorem sections_val : source.sections.val = [part 0#u32 [],rows] := vec_val (by decide)
theorem relocs_val : rows.relocs.val = [record] := vec_val (by decide)
theorem data_val : source.data.val = List.replicate 16 0#u8 := slice_val (by decide)

theorem kind_is : bald_macho_types.RelocationInfo.r_type record = ok 0#u8 := by
  have s := Straight.shr record.r_info 28#i32 (by decide)
  have s' := Straight.shrU32 record.r_info 28#i32 (by decide)
  simp only [bald_macho_types.RelocationInfo.r_type,s,s',lift,bind_ok]
  rfl
theorem extern_is : bald_macho_types.RelocationInfo.is_extern record = ok true := by
  have s := Straight.shr record.r_info 27#i32 (by decide)
  have s' := Straight.shrU32 record.r_info 27#i32 (by decide)
  simp only [bald_macho_types.RelocationInfo.is_extern,s,s',lift,bind_ok]
  rfl
theorem pcrel_is : bald_macho_types.RelocationInfo.pcrel record = ok false := by
  have s := Straight.shr record.r_info 24#i32 (by decide)
  have s' := Straight.shrU32 record.r_info 24#i32 (by decide)
  simp only [bald_macho_types.RelocationInfo.pcrel,s,s',lift,bind_ok]
  rfl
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
theorem width_is : bald_macho_types.RelocationInfo.field_width record = ok 8#usize := by
  have s := Straight.shr record.r_info 25#i32 (by decide)
  have s' := Straight.shrU32 record.r_info 25#i32 (by decide)
  have three : (UScalar.cast .U8 ((⟨record.r_info.bv >>> (25#i32 : Std.I32).toNat⟩ : Std.U32) &&& 3#u32) : Std.U8) = 3#u8 := by rfl
  simp only [bald_macho_types.RelocationInfo.field_width,bald_macho_types.RelocationInfo.width,bald_macho_types.RelocationInfo.length,s,s',lift,bind_ok,three,eight.1,eight.2,
    bald_macho_types.FieldWidth.bytes]

/-! ## The run -/

theorem max32 : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32-1 := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> simp [core.num.U32.MAX,U32.rMax,UScalarTy.numBits,h])

def atom_ : bald_macho_ids.AtomId := ⟨0#u32,1#u32⟩

theorem atom_is : bald_macho_ids.AtomId.from_indices_unchecked 0#usize 1#usize = ok atom_ := by
  have le (n : Std.Usize) (h : n.val < 2) : n ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
    show n.val ≤ _
    rw [max32]; omega
  have zero : (UScalar.cast .U32 0#usize : Std.U32) = 0#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  have one : (UScalar.cast .U32 1#usize : Std.U32) = 1#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  simp only [bald_macho_ids.AtomId.from_indices_unchecked,bald_macho_ids.ObjectId.from_usize_unchecked,bald_macho_ids.InputSectionId.from_usize_unchecked,
    lift,massert,le 0#usize (by decide),le 1#usize (by decide),ite_true,bind_ok,zero,one,bald_macho_ids.AtomId.new,atom_]

theorem each {α : Type} (s : Slice α) (i j : Std.Usize) (n m : Nat) (hn : i.val = n) (hm : m = n+1) (up : j.val = n+1) (x : α) (h : s.val[n]? = some x) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,n⟩,i⟩ = ok (some (i,x),⟨⟨s,m⟩,j⟩) := by
  subst hn hm
  obtain ⟨less,rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨k,_,vk,run,_⟩ := Relr.Dynamic.Extracted.stepEnum s i _ _ (List.drop_eq_getElem_cons less)
  obtain rfl : k = j := UScalar.eq_of_val_eq (by omega)
  rw [← vk]; exact run
theorem ended {α : Type} (s : Slice α) (i : Std.Usize) (n : Nat) (hn : i.val = n) (h : s.val.length = n) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,n⟩,i⟩ = ok (none,⟨⟨s,n⟩,i⟩) := by
  subst hn
  exact Relr.Dynamic.Extracted.stop s i (by simp [h])

/-- The one record is fit for an offset. -/
theorem sound {rs : Slice Info} (h : rs.val = [record]) : table_fault source.data rs = ok none := by
  have whole : core.num.Usize.is_multiple_of (Slice.len source.data) 8#usize = ok true := by
    have : (Slice.len source.data).val = 16 := by simp [data_val]
    simp [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,this]
  obtain ⟨z,m1,m2,vz⟩ := Straight.timesSize 0#usize 8#usize (by scalar_tac)
  obtain rfl : z = 0#usize := UScalar.eq_of_val_eq (by rw [vz]; rfl)
  obtain ⟨z,p1,p2,vz⟩ := Straight.plusSize 0#usize 8#usize (by scalar_tac)
  obtain rfl : z = 8#usize := UScalar.eq_of_val_eq (by rw [vz]; rfl)
  have place : (IScalar.hcast .Usize record.r_address : Std.Usize) = 0#usize := by
    have : record.r_address = 0#i32 := rfl
    rw [this]
    refine UScalar.eq_of_val_eq ?_
    change (BitVec.signExtend _ (0#32)).toNat = 0
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by decide)]; simp
  obtain ⟨part_,cut,pv⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) source.data ⟨0#usize,8#usize⟩ = ok s ∧ s.val = List.replicate 8 0#u8 := by
    have h1 : (0#usize : Std.Usize) ≤ 8#usize := by decide
    have h2 : (8#usize : Std.Usize).val ≤ source.data.val.length := by rw [data_val]; decide
    refine ⟨_,by simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index]; rw [ite_eq_left ⟨h1,h2⟩],?_⟩
    rw [Slice.from_val,data_val]; rfl
  have clean : core.array.equality.SliceArray.ne core.cmp.PartialEqU8 part_ (Array.repeat 8#usize 0#u8) = ok false := by
    have : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 part_ (Array.repeat 8#usize 0#u8) = ok true := by
      unfold core.array.equality.SliceArray.eq
      simp [pv,Array.repeat]
      rfl
    exact (Straight.pass this _).trans rfl
  unfold table_fault table_fault_loop
  simp only [whole,bind_ok,ite_true,core.slice.Slice.iter,show core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Info) ⟨rs,0⟩ = ok ⟨⟨rs,0⟩,0#usize⟩ from rfl]
  have n0 := each rs 0#usize 1#usize 0 1 rfl rfl rfl record (by rw [h]; rfl)
  have n1 := ended rs 1#usize 1 rfl (by rw [h]; rfl)
  rw [LoopRounds.more (y := ⟨⟨rs,1⟩,1#usize⟩) (by
      unfold table_fault_loop.body
      simp only [n0,bind_ok,uncurry_apply_pair,kind_is,width_is,pcrel_is,extern_is,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,lift,m1,m2,p1,p2,place,cut,clean]),
    LoopRounds.last (y := (none,true)) (by
      unfold table_fault_loop.body
      simp only [n1,bind_ok,uncurry_apply_pair])]
  simp

theorem taken_ : ∃ rs, functions source 1#usize = ok (.Ok rs) ∧ rs.val = [record] := by
  have section_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_input.MachoSection) source.sections 1#usize = ok rows := by
    simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,core.slice.index.SliceIndexUsizeSlice,Slice.index_usize]
    rw [show source.sections.slice[1#usize]? = some rows from by rw [Slice.getElem?_Usize_eq]; change source.sections.val[1]? = _; rw [sections_val]; rfl]
  obtain ⟨copy,cloned,cv⟩ : ∃ v, alloc.vec.CloneVec.clone bald_macho_types.RelocationInfo.Insts.CoreCloneClone rows.relocs = ok v ∧ v = rows.relocs := by
    obtain ⟨t,run,is⟩ := Straight.result (Slice.clone_spec (clone := bald_macho_types.RelocationInfo.Insts.CoreCloneClone.clone) (s := rows.relocs.slice) fun _ _ => rfl)
    refine ⟨_,(Straight.pass run _).trans rfl,?_⟩
    rw [← is]
  subst cv
  have law : bald_par.sort.Order (fun a b : Info => do
      let (x,_) ← functions.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoI32.call_mut () a
      let (y,_) ← functions.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoI32.call_mut () b
      core.cmp.OrdI32.cmp x y) rows.relocs.slice.val (fun _ _ => false) := by
    have one : ∀ a ∈ rows.relocs.slice.val, a = record := fun a m => by
      have : a ∈ rows.relocs.val := m
      rw [relocs_val] at this; exact List.mem_singleton.mp this
    refine ⟨fun a ma b mb => ?_,fun _ _ _ _ h => (by simp at h),fun _ _ _ _ _ _ _ _ => rfl⟩
    rw [one a ma,one b mb]
    refine ⟨.eq,?_,by simp⟩
    exact (Straight.pass (x := (record.r_address,())) rfl _).trans ((Straight.pass (x := (record.r_address,())) rfl _).trans rfl)
  obtain ⟨o,sort,sv⟩ := ParLaws.stable_ok law
  have ov : o.val = [record] := by
    rw [sv,show rows.relocs.slice.val = [record] from relocs_val]; simp
  have back : (⟨o⟩ : alloc.vec.Vec Info).val = [record] := ov
  refine ⟨⟨o⟩,?_,back⟩
  have fine := sound (rs := alloc.vec.Vec.deref ⟨o⟩) (by rw [viewed]; exact back)
  unfold functions
  simp only [section_,cloned,bind_ok,lift,alloc.vec.Vec.deref_mut,uncurry_apply_pair,alloc.slice.Slice.sort_by_key]
  refine (Straight.pass sort _).trans ((Straight.pass (x := source.data) rfl _).trans ((Straight.pass fine _).trans rfl))

/-- One table, in one object. -/
theorem read_ {ts : Slice (alloc.vec.Vec Std.Usize)} {t : alloc.vec.Vec Std.Usize} (h : ts.val = [t]) (ht : t.val = [1#usize]) :
    ∃ v rs, read_tables inputs ts none = ok (.Ok v) ∧ v.val = [⟨atom_,rs⟩] ∧ rs.val = [record] := by
  obtain ⟨rs,take,rv⟩ := taken_
  have source_ : Slice.index_usize inputs 0#usize = ok source := by simp [Slice.index_usize,inputs_val]
  obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new bald_macho_init_offsets.Section) (⟨atom_,rs⟩ : bald_macho_init_offsets.Section) (by simp; scalar_tac))
  have dt : (alloc.vec.Vec.deref t).val = [1#usize] := by rw [← ht]; simp [alloc.vec.Vec.deref]
  have a0 := (LoopRounds.item (alloc.vec.Vec.deref t) 0 1#usize [] (by rw [dt]; rfl)).1
  have a1 := LoopRounds.noItem (alloc.vec.Vec.deref t) 1 (by rw [dt]; rfl)
  have object_ : read_object inputs 0#usize (alloc.vec.Vec.deref t) none (alloc.vec.Vec.new _) = ok (.Ok (),v) := by
    unfold read_object read_object_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    rw [LoopRounds.more (y := (⟨alloc.vec.Vec.deref t,1⟩,v)) (by
        simp only [read_object_loop.body,a0,bind_ok,uncurry_apply_pair,atom_is,is_live,ite_true,source_,take,core.result.Result.Insts.CoreOpsTry.branch,push]),
      LoopRounds.last (y := (.Ok (),v)) (by simp only [read_object_loop.body,a1,bind_ok,uncurry_apply_pair])]
  have n0 := each ts 0#usize 1#usize 0 1 rfl rfl rfl t (by rw [h]; rfl)
  have n1 := ended ts 1#usize 1 rfl (by rw [h]; rfl)
  refine ⟨v,rs,?_,by simpa using vv,rv⟩
  unfold read_tables read_tables_loop
  refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ?_)
  rw [LoopRounds.more (y := (⟨⟨ts,1⟩,1#usize⟩,v)) (by
      simp only [read_tables_loop.body,n0,bind_ok,uncurry_apply_pair,object_,core.result.Result.Insts.CoreOpsTry.branch]),
    LoopRounds.last (y := .Ok v) (by simp only [read_tables_loop.body,n1,bind_ok,uncurry_apply_pair])]

theorem tables_ : ∃ ts, object_tables 0#usize source none .Arm64 = ok (.Ok ts) ∧ ts.val = [1#usize] := by
  obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.Usize) 1#usize (by simp; scalar_tac))
  have dv : (alloc.vec.Vec.deref source.sections).val = [part 0#u32 [],rows] := by rw [← sections_val]; simp [alloc.vec.Vec.deref]
  have n0 := each (alloc.vec.Vec.deref source.sections) 0#usize 1#usize 0 1 rfl rfl rfl (part 0#u32 []) (by rw [dv]; rfl)
  have n1 := each (alloc.vec.Vec.deref source.sections) 1#usize 2#usize 1 2 rfl rfl rfl rows (by rw [dv]; rfl)
  have n2 := ended (alloc.vec.Vec.deref source.sections) 2#usize 2 rfl (by rw [dv]; rfl)
  have t0 : bald_macho_input.MachoSection.sect_type (part 0#u32 []) = ok 0#u32 := congrArg ok (UScalar.eq_of_val_eq (by unfold bald_macho_types.SECTION_TYPE; rfl))
  have t1 : bald_macho_input.MachoSection.sect_type rows = ok 9#u32 := congrArg ok (UScalar.eq_of_val_eq (by unfold bald_macho_types.SECTION_TYPE; rfl))
  have vv : v.val = [1#usize] := by simpa using vv
  have b0 : object_tables_loop.body ⟨⟨alloc.vec.Vec.deref source.sections,0⟩,0#usize⟩ (alloc.vec.Vec.new Std.Usize) =
      ok (.cont (⟨⟨alloc.vec.Vec.deref source.sections,1⟩,1#usize⟩,alloc.vec.Vec.new Std.Usize)) := by
    simp only [object_tables_loop.body,n0,bind_ok,uncurry_apply_pair,t0]
    try rw [ite_eq_right (by simp [bald_macho_types.S_MOD_INIT_FUNC_POINTERS])]
  refine ⟨v,?_,vv⟩
  unfold object_tables object_tables_loop
  refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ?_)
  rw [LoopRounds.more b0,
    LoopRounds.more (y := (⟨⟨alloc.vec.Vec.deref source.sections,2⟩,2#usize⟩,v)) (by
      simp only [object_tables_loop.body,n1,bind_ok,uncurry_apply_pair,t1]
      rw [ite_eq_left (by simp [bald_macho_types.S_MOD_INIT_FUNC_POINTERS])]
      simp only [push,bind_ok]),
    LoopRounds.last (y := v) (by simp only [object_tables_loop.body,n2,bind_ok,uncurry_apply_pair])]
  have some_ : alloc.vec.Vec.is_empty v = ok false := by simp [alloc.vec.Vec.is_empty,vv]
  simp only [bind_ok,some_,Bool.false_eq_true,ite_false]
  exact (Straight.pass (x := core.result.Result.Ok ()) rfl _).trans ((Straight.pass rfl _).trans rfl)

theorem sound_ {rs : alloc.vec.Vec (core.result.Result (alloc.vec.Vec Std.Usize) anyhow.Error)} {t} (h : rs.val = [.Ok t]) : ∃ v, sound_tables rs = ok (.Ok v) ∧ v.val = [t] := by
  obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.Usize) (alloc.vec.Vec.len rs)) t (by simp [alloc.vec.Vec.with_capacity]; scalar_tac))
  refine ⟨v,?_,by simpa [alloc.vec.Vec.with_capacity] using vv⟩
  have items := core.iter.traits.iterator.Iterator.Yields.ofVec rs
  rw [h] at items
  cases items with
  | cons n0 rest =>
    cases rest with
    | nil n1 =>
      unfold sound_tables sound_tables_loop
      refine (Straight.pass (x := rs) rfl _).trans ?_
      rw [LoopRounds.more (y := (_,v)) (by
          unfold sound_tables_loop.body
          refine (Straight.pass n0 _).trans ?_
          exact (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue t) rfl _).trans ((Straight.pass push _).trans rfl)),
        LoopRounds.last (y := .Ok v) (by
          unfold sound_tables_loop.body
          exact (Straight.pass n1 _).trans rfl)]

theorem converted (par : bald_par.Par) : ∃ plan rs, convert () par inputs none .Arm64 = ok (.Ok plan,inputs) ∧ plan.sections.val = [⟨atom_,rs⟩] ∧ rs.val = [record] := by
  obtain ⟨t,made,tv⟩ := tables_
  obtain ⟨ys,num,at_,places⟩ := ParLaws.numbered_ok inputs.val 0 (by have := inputs.property; omega)
  obtain rfl : ys = [(0#usize,source)] := by
    rw [inputs_val] at at_ places
    match ys, at_, places with
    | [(i,x)], at_, places =>
      simp at at_ places
      exact congrArg (·::[]) (Prod.ext (UScalar.eq_of_val_eq places) at_)
  have gives := ParLaws.gives_map convert.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared4MachoObjectResultVecUsizeError (none,.Arm64) (ys := [.Ok t])
    (ParLaws.gives_enumerate (ParLaws.gives_iter par inputs) num) (by
      simp only [bald_par.each]
      exact (Straight.pass made _).trans ((Straight.pass (x := []) rfl _).trans rfl))
  have collected := ParFlat.collects gives (by simp; scalar_tac)
  obtain ⟨v,good,vv⟩ := sound_ (t := t) (alloc.vec.Vec.from_val _ _)
  obtain ⟨ss,rs,read,sv,rv⟩ := read_ (ts := alloc.vec.Vec.deref v) (t := t) (by rw [viewed,vv]) tv
  refine ⟨⟨ss⟩,rs,?_,sv,rv⟩
  unfold convert
  refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass collected _).trans ((Straight.pass good _).trans ((Straight.pass (x := core.ops.control_flow.ControlFlow.Continue v) rfl _).trans ?_)))))
  refine (Straight.pass (x := core.result.Result.Ok ()) rfl _).trans ((Straight.pass (x := core.ops.control_flow.ControlFlow.Continue ()) rfl _).trans ((Straight.pass read _).trans ((Straight.pass (x := core.ops.control_flow.ControlFlow.Continue ss) rfl _).trans ?_)))
  exact (Straight.pass (x := inputs) rfl _).trans rfl

def output : Slice Std.U8 := slice (List.replicate 32 0#u8)
theorem output_val : output.val = List.replicate 32 0#u8 := slice_val (by decide)
def table {V : Type} : bald_macho_name_map.NameMap V := ⟨vec [],vec []⟩
def seat : bald_macho_core.OutSec := ⟨.ofList [],.ofList [],0x16#u32,2#u32,⟨0x20#u64,0#u64⟩,0x100000000#u64,0#u32,false,0#u32,0#u32,vec []⟩
/-- Layout puts the table 16 bytes into the image. -/
def context : Context := ⟨slice [seat],⟨⟨slice [],vec []⟩⟩,inputs,⟨vec [],vec []⟩,table,false⟩
def imports : bald_macho_core.Imports := ⟨table,table,⟨[]⟩,table,table,table,⟨vec [],0#usize⟩,table,table,⟨[]⟩,⟨[]⟩⟩

theorem target_ : bald_macho_init_offsets.target context imports 0#u32 record = ok (.Ok 0x100001000#u64) := by
  have none_ : (UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  have first : record.r_info &&& 16777215#u32 = 0#u32 := UScalar.eq_of_val_eq (by rfl)
  have object_ : Slice.index_usize context.objects 0#usize = ok source := by simp [Slice.index_usize,context,inputs_val]
  have local_ : bald_macho_types.Nlist64.is_ext ⟨0#u32,0xe#u8,1#u8,0#u16,0#u64⟩ = ok false := by simp [bald_macho_types.Nlist64.is_ext,bald_macho_types.N_EXT,lift]; rfl
  have symbol_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) source.symbols 0#usize = ok ⟨0#u32,0xe#u8,1#u8,0#u16,0#u64⟩ := by
    simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,core.slice.index.SliceIndexUsizeSlice,Slice.index_usize]
    have v : source.symbols.val = _ := vec_val (by decide)
    rw [show source.symbols.slice[0#usize]? = some _ from by rw [Slice.getElem?_Usize_eq]; change source.symbols.val[0]? = _; rw [v]; rfl]
  unfold bald_macho_init_offsets.target
  simp only [bald_macho_types.RelocationInfo.symbolnum,bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.ObjectId.index,bald_macho_ids.SymbolId.index,lift,bind_ok,first,none_,object_,symbol_,local_,
    Bool.false_eq_true,ite_false]
  exact congrArg (fun x => ok (core.result.Result.Ok x)) (UScalar.eq_of_val_eq (by rfl))

theorem put_runs {out : Slice Std.U8} {a : Std.Usize} (v : Std.U32) (room : a.val+4 ≤ out.val.length) : ∃ out', put out a v = ok (true,out') := by
  obtain ⟨e,p1,p2,ve⟩ := Straight.plusSize a 4#usize (by have := out.property; change a.val+4 ≤ _; omega)
  replace ve : e.val = a.val+4 := ve
  unfold put
  simp only [p1,p2,lift,bind_ok,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  have inside : a ≤ e ∧ e.val ≤ out.length := ⟨by show a.val ≤ e.val; omega,by rw [Slice.length]; omega⟩
  rw [ite_eq_left inside]
  simp only [bind_ok,uncurry_apply_pair]
  have len : (Array.to_slice (core.num.U32.to_le_bytes v)).val.length = 4 := word_length v
  obtain ⟨t,copied,_⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 (Slice.from (List.slice a.val e.val out.val) (by
      have := out.property; simp [List.slice]; omega)) (Array.to_slice (core.num.U32.to_le_bytes v)) (by
      change (Slice.val _).length = (Slice.val _).length
      rw [len,Slice.from_val]; simp [List.slice]; omega))
  simp only [copied,bind_ok]
  exact ⟨_,rfl⟩

theorem placed_ : bald_macho_core.MachoPlacements.get context.placements atom_ = ok (some ⟨0#u32,0x10#u64⟩) :=
  congrArg (fun x => ok (some (⟨0#u32,x⟩ : bald_macho_core.Placement))) (UScalar.eq_of_val_eq (by rfl))

theorem wrote {plan : Plan} {rs : alloc.vec.Vec Info} (one : plan.sections.val = [⟨atom_,rs⟩]) (rv : rs.val = [record]) :
    ∃ out, Plan.write plan output context imports 0x100000000#u64 = ok (.Ok (),out) := by
  have room : (output.val.length = 32) := by rw [output_val]; rfl
  obtain ⟨w,store⟩ := put_runs (out := output) (a := 16#usize) 0x1000#u32 (by rw [room]; decide)
  obtain ⟨z,m1,m2,vz⟩ := Straight.timesSize 0#usize 4#usize (by scalar_tac)
  obtain rfl : z = 0#usize := UScalar.eq_of_val_eq (by rw [vz]; rfl)
  obtain ⟨z,p1,p2,vz⟩ := Straight.plusSize 16#usize 0#usize (by scalar_tac)
  obtain rfl : z = 16#usize := UScalar.eq_of_val_eq (by rw [vz]; rfl)
  obtain ⟨z,q1,q2,vz⟩ := Straight.plusSize 0#usize 16#usize (by scalar_tac)
  obtain rfl : z = 16#usize := UScalar.eq_of_val_eq (by rw [vz]; rfl)
  have offset_ : offset 0x100001000#u64 0x100000000#u64 = ok (some 0x1000#u32) := by
    obtain ⟨z,m1,m2,vz⟩ := Straight.minus64 0x100001000#u64 0x100000000#u64 (by decide)
    obtain rfl : z = 0x1000#u64 := UScalar.eq_of_val_eq (by rw [vz]; rfl)
    have most : (core.convert.num.FromU64U32.from core.num.U32.MAX : Std.U64).val = 2^32-1 := by simp [core.num.U32.MAX,U32.rMax]
    unfold offset
    rw [ite_eq_right (by decide)]
    simp only [m1,m2,lift,bind_ok]
    rw [ite_eq_right (by change ¬ _ < (0x1000#u64 : Std.U64).val; rw [most]; decide)]
    exact congrArg (fun x => ok (some x)) (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl))
  have dv : (alloc.vec.Vec.deref rs).val = [record] := by rw [viewed,rv]
  have n0 := each (alloc.vec.Vec.deref rs) 0#usize 1#usize 0 1 rfl rfl rfl record (by rw [dv]; rfl)
  have n1 := ended (alloc.vec.Vec.deref rs) 1#usize 1 rfl (by rw [dv]; rfl)
  have own : Section.write ⟨atom_,rs⟩ output 16#usize context imports 0x100000000#u64 = ok (.Ok (),w) := by
    unfold Section.write Section.write_loop
    refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ?_)
    rw [LoopRounds.more (y := (⟨⟨alloc.vec.Vec.deref rs,1⟩,1#usize⟩,w)) (by
        simp only [Section.write_loop.body,n0,bind_ok,uncurry_apply_pair,bald_macho_ids.AtomId.impl.object,atom_,show bald_macho_init_offsets.target ⟨context.out_secs,context.placements,context.objects,context.object_names,context.globals,context.demangle⟩ imports 0#u32 record = _ from target_,core.result.Result.Insts.CoreOpsTry.branch,offset_,m1,m2,p1,p2,lift,store,ite_true]),
      LoopRounds.last (y := (.Ok (),w)) (by simp only [Section.write_loop.body,n1,bind_ok,uncurry_apply_pair])]
  have dv : (alloc.vec.Vec.deref plan.sections).val = [⟨atom_,rs⟩] := by rw [viewed,one]
  have a0 := (LoopRounds.item (alloc.vec.Vec.deref plan.sections) 0 (⟨atom_,rs⟩ : bald_macho_init_offsets.Section) [] (by rw [dv]; rfl)).1
  have a1 := LoopRounds.noItem (alloc.vec.Vec.deref plan.sections) 1 (by rw [dv]; rfl)
  have none_ (x : Std.U32) (h : x = 0#u32) : (UScalar.cast .Usize x : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by rw [h,UScalar.cast_val_eq]; rfl)
  have put_ : (UScalar.cast .Usize (0x10#u64 : Std.U64) : Std.Usize) = 16#usize := UScalar.eq_of_val_eq (by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h] : 32 ≤ UScalarTy.Usize.numBits))))
  have seat_ : Slice.index_usize context.out_secs 0#usize = ok seat := by
    have : context.out_secs.val = [seat] := slice_val (by decide)
    simp [Slice.index_usize,this]
  refine ⟨w,?_⟩
  unfold Plan.write Plan.write_loop
  refine (Straight.pass (x := (⟨alloc.vec.Vec.deref plan.sections,0⟩ : core.slice.iter.Iter bald_macho_init_offsets.Section)) rfl _).trans ?_
  rw [LoopRounds.more (y := (⟨alloc.vec.Vec.deref plan.sections,1⟩,w)) (by
      simp only [Plan.write_loop.body,a0,bind_ok,uncurry_apply_pair,placed_,bald_macho_ids.OutputSectionId.index,none_ _ rfl,seat_,lift,put_,seat,q1,q2,
        show Section.write ⟨atom_,rs⟩ output 16#usize ⟨context.out_secs,context.placements,context.objects,context.object_names,context.globals,context.demangle⟩ imports 0x100000000#u64 = _ from own,
        core.result.Result.Insts.CoreOpsTry.branch]),
    LoopRounds.last (y := (.Ok (),w)) (by simp only [Plan.write_loop.body,a1,bind_ok,uncurry_apply_pair])]

/-! ## The claim's tables -/

def zeros8 : ByteArray := ⟨#[0,0,0,0,0,0,0,0]⟩
def q : Fixup := ⟨0,⟨0,8,false,none⟩,.symbol 0,0⟩
def table_ : Piece := ⟨some 0,1,"__DATA","__mod_init_func",9,8,0,16,8,zeros8,#[q],#[]⟩
def code : Piece := ⟨some 0,0,"__TEXT","__text",0x80000400,4,0,0,16,.empty,#[],#[0]⟩
def file : MachoLink.ObjectFile := { (default : MachoLink.ObjectFile) with
  sections := #[⟨"__TEXT","__text",0x80000400,4,0,16,.empty,#[],0,0⟩,⟨"__DATA","__mod_init_func",9,8,16,8,zeros8,#[q],0,0⟩]
  symbols := #[⟨"_start",.inside 0,0,false,false,0⟩] }
def link : Link := { (default : Link) with
  job := { (default : MachoLink.Job) with resolved := { files := #[file] } }
  pieces := { all := #[table_,code], first := #[#[some 1,some 0]], atoms := #[#[#[⟨0,0,16,#[0],#[]⟩],#[⟨1,0,8,#[],#[q]⟩]]] } }
def placed : MachoLink.Meaning.Image := ⟨#[none,some 0x100001000],#[],#[]⟩
def offsets : MachoLink.OutputSection := ⟨"__TEXT","__init_offsets",0x100000010,4,0x10,2,0x16,0,0⟩
def seen_ : Seen := ⟨.empty,{ (default : MachoLink.View) with
  segments := #[⟨⟨"__TEXT",0x100000000,0x4000,0,0x40,true,false,true⟩,5,0⟩]
  sections := #[offsets]
  initializers := #[0x100001000] },default,{},#[]⟩

theorem runs_is : link.runs 9 = [(table_,0,q)] := by with_unfolding_all rfl
theorem base_is : seen_.view.base = 0x100000000 := by with_unfolding_all rfl
theorem leads : link.Leads seen_ placed (.own 0 0) 3 0x100001000 := .inl ⟨by with_unfolding_all rfl,rfl⟩
theorem bare : MachoLink.Bald.Bare link (table_,0,q) (.own 0 0) := ⟨⟨0,rfl,by with_unfolding_all rfl⟩,rfl,rfl,by with_unfolding_all rfl⟩

/-! ## Both together -/

theorem short : Short inputs.val := by
  intro x m s ms
  rw [inputs_val] at m
  obtain rfl := List.mem_singleton.mp m
  rw [sections_val] at ms
  have big : 100 < Std.Usize.max := by scalar_tac
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ms
  rcases ms with rfl | rfl
  · rw [show (part 0#u32 []).relocs.val = [] from vec_val (by decide)]; simp; omega
  · rw [relocs_val]; simp; omega

theorem ordered : order none (inputs.val.map tablesOf) 0 = [(0,1)] := by
  obtain ⟨ts,run,tv⟩ := tables_
  have of_ := object_is run
  rw [tv] at of_
  have live := lives_is (live := none) atom_is rfl
  rw [inputs_val]
  simp only [List.map_cons,List.map_nil,← of_]
  replace live : lives none 0 1 = true := live
  unfold order
  simp [List.zipIdx,live]

theorem reads : Reads inputs.val context imports link seen_ placed [(0,1)] := by
  refine ⟨[[(table_,0,q)]],runs_is,.cons ?_ .nil⟩
  rintro s ⟨⟨i,j,i0,j1,atom⟩,k,x,k1,object_,⟨sec,data,there,_,perm,_⟩⟩
  obtain rfl : i = 0#usize := UScalar.eq_of_val_eq i0
  obtain rfl : j = 1#usize := UScalar.eq_of_val_eq j1
  obtain rfl : k = 1#usize := UScalar.eq_of_val_eq k1
  rw [inputs_val] at object_
  cases object_
  rw [sections_val] at there
  cases there
  rw [relocs_val] at perm
  have one := List.perm_singleton.mp perm
  have at_ : s.atom = atom_ := ParFold.same (atom.symm.trans atom_is)
  refine ⟨by rw [one]; rfl,fun i f r hf hr => ?_⟩
  rw [one] at hr
  match i with
  | 0 =>
    cases hf; cases hr
    refine ⟨_,bare,fun o t own aims => ?_⟩
    rw [at_] at own
    cases ParFold.same own
    cases ParFold.same (aims.symm.trans target_)
    exact leads
  | n+1 => simp at hr

theorem seated {rs : alloc.vec.Vec Info} : Contiguous context 16 [⟨atom_,rs⟩] := by
  refine ⟨⟨⟨0#u32,0x10#u64⟩,seat,placed_,by rw [show context.out_secs.val = [seat] from slice_val (by decide)]; rfl,rfl⟩,trivial⟩

/-- **dyld calls the function of the object**: Bald makes the table of offsets and writes it, and each step returns. -/
theorem called (par : bald_par.Par) : ∃ plan out, convert () par inputs none .Arm64 = ok (.Ok plan,inputs) ∧
    Plan.write plan output context imports 0x100000000#u64 = ok (.Ok (),out) ∧
    Link.Along (fun f ws => ws ∈ link.starts seen_ placed f ∨ link.Through seen_ placed f ws) (link.runs 9) (Link.called seen_ 9) := by
  obtain ⟨plan,rs,convert_,one,rv⟩ := converted par
  obtain ⟨out,write_⟩ := wrote one rv
  have seats : Contiguous context 16 plan.sections.val := by rw [one]; exact seated
  have count : (functionsOf plan.sections.val).length = 1 := by simp [one,functionsOf,rv]
  have room : 16+4*(functionsOf plan.sections.val).length ≤ Std.Usize.max := by rw [count]; scalar_tac
  obtain ⟨long,stored,_⟩ := write_is (seats.room room) write_
  rw [show output.val.length = 32 by rw [output_val]; rfl] at long
  have found : MachoLink.Image.offsets (bytes out.val) seen_.view = .ok seen_.view.initializers.toList := by
    refine MachoLink.Bald.offsets_read (s := offsets) (fs := [0x100001000]) rfl rfl (by simp [long,offsets]) fun n a h => ?_
    match n with
    | 0 =>
      cases h
      refine ⟨by rw [base_is]; decide,?_⟩
      obtain ⟨o,t,v,own,aims,_,value,holds⟩ := stored ⟨atom_,rs⟩ (by rw [one]; simp) 16 seated.1 0 record (by rw [rv]; rfl)
      cases ParFold.same own
      cases ParFold.same (aims.symm.trans target_)
      rw [LinkFields.field_unsigned _ _ _ (by rw [long]; decide)]
      rw [show Stub.field out.val (offsets.offset+4*0) 4 = word v from holds]
      rw [show Stub.unsigned (word v) = v.val from LeFields.bytes_value v,value,base_is]
      rfl
    | n+1 => simp at h
  refine ⟨plan,out,convert_,write_,?_⟩
  exact initializers_right (arch := .Arm64) short (fun h => by cases h) convert_ write_ (by rw [ordered]; exact reads) (s := offsets) (b := bytes out.val) rfl rfl (by rw [count]; rfl) seats
    (by change 16+4 ≤ _; scalar_tac) (by rw [base_is]; rfl) (by simp [long,offsets]) (fun _ _ _ => rfl) (by simp) found
#print axioms called
end MachoStartExample
