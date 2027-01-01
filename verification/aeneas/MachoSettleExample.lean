import MachoHouse
import MachoFolded

/-! The hypotheses of `settle_is`, `folded_is` and `within_is` hold together: an object with two functions, of which the second is the second half of the first. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got)
open bald_macho_ids (AtomId)
open MachoRoutes MachoSettle
namespace MachoSettleExample
set_option linter.unusedSimpArgs false

def few {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (by scalar_tac)
def vec {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)

/-- Two instructions, aligned as such. -/
def code : bald_macho_input.MachoSection := ⟨toStr "__TEXT",toStr "__text",0#u64,8#u64,0#u32,2#u32,0#u64,0x80000400#u32,0#u32,vec [],none⟩
def object : bald_macho_input.MachoObject := {
  copy_hashes := none, «name» := "a.o", data := few [], cputype := 0#i32, cpusubtype := 0#i32, flags := 0#u32, layout_order := 0#u32, platform := 0#u8, minimum_os := 0#u32
  has_weak_definitions := false, lto_generated := false, lto_mtime := 0#u32, lto_weak_losers := none, outranked := false, sections := vec [code,code], symbols := vec [], references := ()
  has_indirect_symbols := false, sym_name_lens := few [], sym_name_starts := few [], sym_name_hashes := few [], linker_options := vec [], optimization_hints := vec []
  data_in_code := (0#u32,0#u32), sym_sect := vec [], strtab_off := 0#usize, strtab_len := 0#usize }
def header : bald_macho_core.HeaderOptions := ⟨false,false,false,none,false,none,false,false,0#u64,none,false,false,false,none,0#u64,0#u64,false,false,false,false,false,false,false,vec [],few [],
  none,true,few [],few [],false,none,false,none⟩
def routing : bald_macho_section_renames.Routing := ⟨header,⟨[]⟩,⟨[]⟩⟩
def room : Room := ⟨false,few [],⟨0#u64,.Ladder⟩⟩
def objects : Slice bald_macho_input.MachoObject := few [object]
def atom (k : Std.U32) : AtomId := ⟨0#u32,k⟩

theorem no1 : ¬ toStr "__text" = toStr "__StaticInit" := by decide +kernel
theorem no2 : ¬ toStr "__TEXT" = toStr "__DATA" := by decide +kernel
theorem kind_ : (0x80000400#u32 : Std.U32) &&& bald_macho_types.SECTION_TYPE = 0#u32 := by unfold bald_macho_types.SECTION_TYPE; decide
theorem type_ : bald_macho_input.MachoSection.sect_type code = ok 0#u32 := by
  unfold bald_macho_input.MachoSection.sect_type
  rw [show code.flags = 0x80000400#u32 from rfl,kind_]
theorem other : ¬ (0#u32 : Std.U32) = bald_macho_types.S_CSTRING_LITERALS := by unfold bald_macho_types.S_CSTRING_LITERALS; decide

theorem key_ : ∃ k, input_key code = ok k := by
  unfold input_key bald_macho_section_name.SectionName.field
  simp only [type_,bind_ok]
  exact ⟨_,rfl⟩
theorem named : section_names code false routing = ok (toStr "__TEXT",toStr "__text") := by
  unfold section_names bald_macho_section_name.SectionName.as_str core.str.traits.PartialEqStr.eq bald_macho_section_renames.Routing.active bald_macho_section_renames.Routing.unrouted
    core.str.traits.PartialEqStr.eq std.collections.hash.map.HashMap.is_empty
  simp only [bind_ok,type_,other,show code.segname = toStr "__TEXT" from rfl,show code.sectname = toStr "__text" from rfl,no1,no2,decide_true,decide_false,ite_true,ite_false,
    Bool.false_eq_true]
  simp only [show routing.sections.entries.isEmpty = true from rfl,show routing.segments.entries.isEmpty = true from rfl,ite_true,not_true,decide_false,bind_ok,Bool.false_eq_true,
    ite_false]
  simp only [uncurry]
  simp only [no2,decide_false,Bool.false_eq_true,ite_false]

theorem no_names : std.collections.hash.map.HashMap.len (⟨[]⟩ : std.collections.hash.map.HashMap (Str × Str) Std.Usize) = ok 0#usize := by
  unfold std.collections.hash.map.HashMap.len
  split
  · exact congrArg ok (UScalar.eq_of_val_eq rfl)
  · rename_i no; exact absurd (Nat.zero_le _) no

theorem entry_ (eq : core.cmp.Eq (Str × Str)) (n : Str × Str) (i : Std.Usize) :
    ∃ e back back', std.collections.hash.map.HashMap.entry eq ⟨[]⟩ n = ok (e,back) ∧ std.collections.hash.map.Entry.or_insert e i = ok (i,back') := by
  refine ⟨.Vacant ⟨[],n⟩,fun e => ⟨e.entries⟩,_,?_,rfl⟩
  unfold std.collections.hash.map.HashMap.entry std.collections.hash.map.place
  exact bind_tc_ok ..

theorem insert_ (eq : core.cmp.Eq (Std.Array Std.U8 16#usize × Std.Array Std.U8 16#usize × Bool)) (h) {H} (b : core.hash.BuildHasher rustc_hash.FxBuildHasher H) (k) (i : Std.Usize) :
    ∃ o m, std.collections.hash.map.HashMap.insert eq h b ⟨[]⟩ k i = ok (o,m) := by
  unfold std.collections.hash.map.HashMap.insert std.collections.hash.map.search
  simp only [bind_ok]
  exact ⟨_,_,rfl⟩

theorem found : ∃ r, Routes.find ⟨none,⟨[]⟩,⟨[]⟩⟩ code false routing = ok (0#usize,r) := by
  obtain ⟨k,k_⟩ := key_
  unfold Routes.find Routes.look_up std.collections.hash.map.HashMap.get
  simp only [k_,bind_ok,std.collections.hash.map.search,no_names,named,uncurry]
  obtain ⟨e,back,back',e1,e2⟩ := entry_ (Pair.Insts.CoreCmpEq (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)) (toStr "__TEXT",toStr "__text") 0#usize
  obtain ⟨o,m,i1⟩ := insert_ (TupleVUT.Insts.CoreCmpEq (Array.Insts.CoreCmpEq 16#usize core.cmp.EqU8) (Array.Insts.CoreCmpEq 16#usize core.cmp.EqU8) Bool.Insts.CoreCmpEq)
    (TupleTBC.Insts.CoreHashHash (Array.Insts.CoreHashHash 16#usize U8.Insts.CoreHashHash) (Array.Insts.CoreHashHash 16#usize U8.Insts.CoreHashHash) Bool.Insts.CoreHashHash)
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher k 0#usize
  simp only [e1,e2,i1,bind_ok,uncurry]
  exact ⟨_,rfl⟩

/-- The new section. -/
theorem output : ∃ t, output_section code (toStr "__TEXT",toStr "__text") = ok t ∧ t.extent.size = 0#u64 ∧ t.parts.val = [] ∧ t.flags = 0x80000400#u32 := by
  obtain ⟨a,a_,_⟩ := Str.owned_borrow (toStr "__TEXT") (by decide +kernel)
  obtain ⟨b,b_,_⟩ := Str.owned_borrow (toStr "__text") (by decide +kernel)
  obtain ⟨z,z_⟩ : ∃ z, bald_macho_input.MachoSection.is_zerofill code = ok z := by
    unfold bald_macho_input.MachoSection.is_zerofill bald_macho_types.is_zerofill_type
    rw [show code.flags = 0x80000400#u32 from rfl,kind_]
    exact ⟨false,by simp only [lift,bind_ok]; rfl⟩
  unfold output_section
  simp only [uncurry]
  simp only [a_,b_,z_,bind_ok,core.convert.IntoFrom.into,bald_macho_core.SectionExtent.Insts.CoreConvertFromU64,bald_macho_core.SectionExtent.Insts.CoreConvertFromU64.from]
  exact ⟨_,rfl,rfl,by simp,rfl⟩

theorem padded : ∃ m, bald_macho_input.MachoSection.alignment_modulus code = ok m := by
  unfold bald_macho_input.MachoSection.alignment_modulus
  simp only [type_,bind_ok,other,ite_false]
  exact ⟨_,rfl⟩

theorem put {t : bald_macho_core.OutSec} (e : t.extent.size = 0#u64) (n : t.parts.val = []) (f : t.flags = 0x80000400#u32) : ∃ o t', place t (atom 0#u32) code room = ok (.Ok o,t') ∧ o.val < 4 := by
  obtain ⟨m,m_⟩ := padded
  obtain ⟨o,s,run,less⟩ := MachoAppend.append_goes (s := t) (atom := atom 0#u32) (seat := ⟨m,2#u32,0x80000400#u32⟩) (slot := 8#u64) (by show 2 < 64; decide)
    (by rw [e]; show 0+2^2+8 < 2^64; decide) (by rw [n]; decide)
  unfold place
  simp only [f,show code.flags = 0x80000400#u32 from rfl,kind_,lift,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false,show code.align_pow2 = 2#u32 from rfl]
  rw [ite_eq_right (by decide)]
  unfold Room.grows Room.slot
  simp only [show room.incremental = false from rfl,Bool.false_eq_true,ite_false,bind_ok,m_,show code.size = 8#u64 from rfl,run,core.option.Option.ok_or,uncurry]
  exact ⟨_,_,rfl,by rw [e] at less; have less : o.val < 0+2^2 := less; omega⟩

/-- A table with the places of the two functions. -/
def both (a b : Option bald_macho_core.Placement) : bald_macho_core.MachoPlacements := ⟨[[a,b]]⟩

/-- The table has a row with two entries. -/
theorem table : ∃ i m, core.slice.Slice.iter objects = ok i ∧ core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorSliceIter bald_macho_input.MachoObject)
      settle.closure.Insts.CoreOpsFunctionFnMutTupleShared7MachoObjectUsize i () = ok m ∧
    bald_macho_core.MachoPlacements.new (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter
      bald_macho_input.MachoObject) settle.closure.Insts.CoreOpsFunctionFnMutTupleShared7MachoObjectUsize)) m = ok (both none none) := by
  refine ⟨_,_,rfl,rfl,?_⟩
  unfold bald_macho_core.MachoPlacements.new bald_ragged_table.RaggedTable.filled
  have one : core.iter.adapters.map.Map.next (core.iter.traits.iterator.IteratorSliceIter bald_macho_input.MachoObject)
      settle.closure.Insts.CoreOpsFunctionFnMutTupleShared7MachoObjectUsize ⟨⟨objects,0⟩,()⟩ = ok (some 2#usize,⟨⟨objects,1⟩,()⟩) := by
    unfold core.iter.adapters.map.Map.next
    rw [show (core.iter.traits.iterator.IteratorSliceIter bald_macho_input.MachoObject).next ⟨objects,0⟩ = ok (some object,⟨objects,1⟩) from
      (LoopRounds.item objects 0 object [] (by simp [objects,few])).1]
    simp only [bind_ok,uncurry,settle.closure.Insts.CoreOpsFunctionFnMutTupleShared7MachoObjectUsize,settle.closure.Insts.CoreOpsFunctionFnMutTupleShared7MachoObjectUsize.call_mut]
    exact congrArg (fun n : Std.Usize => (ok (some n,⟨⟨objects,1⟩,()⟩) : Result (Option Std.Usize × core.iter.adapters.map.Map (core.slice.iter.Iter bald_macho_input.MachoObject)
      settle.closure))) (UScalar.eq_of_val_eq (by simp [object,vec]) : alloc.vec.Vec.len object.sections = 2#usize)
  have two : core.iter.adapters.map.Map.next (core.iter.traits.iterator.IteratorSliceIter bald_macho_input.MachoObject)
      settle.closure.Insts.CoreOpsFunctionFnMutTupleShared7MachoObjectUsize ⟨⟨objects,1⟩,()⟩ = ok (none,⟨⟨objects,1⟩,()⟩) := by
    unfold core.iter.adapters.map.Map.next
    rw [show (core.iter.traits.iterator.IteratorSliceIter bald_macho_input.MachoObject).next ⟨objects,1⟩ = ok (none,⟨objects,1⟩) from
      LoopRounds.noItem objects 1 (by simp [objects,few])]
    simp only [bind_ok,uncurry]
  have all := (core.iter.traits.iterator.Iterator.Yields.cons (it := core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter bald_macho_input.MachoObject)
    settle.closure.Insts.CoreOpsFunctionFnMutTupleShared7MachoObjectUsize) one (.nil two)).contents []
  simp only [core.iter.traits.collect.IntoIterator.Blanket,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok,all]
  rfl

theorem zero : UScalar.cast .Usize (0#u32 : Std.U32) = 0#usize := UScalar.eq_of_val_eq (by simp)
theorem one_ : UScalar.cast .Usize (1#u32 : Std.U32) = 1#usize := UScalar.eq_of_val_eq (by simp)
theorem few_ (a b : Option bald_macho_core.Placement) : [a,b].length ≤ Std.Usize.max := by simp; scalar_tac

theorem stored (a b q : Option bald_macho_core.Placement) : bald_macho_core.MachoPlacements.set (both a b) (atom 0#u32) q = ok (both q b) ∧
    bald_macho_core.MachoPlacements.set (both a b) (atom 1#u32) q = ok (both a q) := by
  unfold bald_macho_core.MachoPlacements.set
  simp only [bald_macho_ids.AtomId.impl.object,bald_macho_ids.ObjectId.index,bald_macho_ids.AtomId.impl.section,bald_macho_ids.InputSectionId.index,lift,bind_ok,atom,zero,one_,both,
    bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut]
  rw [show ([[a,b]] : List (List (Option bald_macho_core.Placement)))[(0#usize : Std.Usize).val]? = some [a,b] from rfl]
  simp only
  rw [dite_eq_left (few_ a b)]
  obtain ⟨s,run,s_⟩ := Straight.result (Slice.update_spec (Slice.from _ (few_ a b)) 0#usize q (by simp))
  obtain ⟨t,run',t_⟩ := Straight.result (Slice.update_spec (Slice.from _ (few_ a b)) 1#usize q (by simp))
  simp only [bind_ok,uncurry,run,run']
  subst s_ t_
  exact ⟨by simp,by simp⟩

theorem read (a b : Option bald_macho_core.Placement) : bald_macho_core.MachoPlacements.get (both a b) (atom 0#u32) = ok a ∧
    bald_macho_core.MachoPlacements.get (both a b) (atom 1#u32) = ok b := by
  unfold bald_macho_core.MachoPlacements.get
  simp only [bald_macho_ids.AtomId.impl.object,bald_macho_ids.ObjectId.index,bald_macho_ids.AtomId.impl.section,bald_macho_ids.InputSectionId.index,lift,bind_ok,atom,zero,one_,both,
    bald_ragged_table.RaggedTable.get]
  rw [show ([[a,b]] : List (List (Option bald_macho_core.Placement)))[(0#usize : Std.Usize).val]? = some [a,b] from rfl]
  simp only
  rw [dite_eq_left (few_ a b)]
  constructor <;> rcases a with _ | a <;> rcases b with _ | b <;>
    simp [core.option.Try.branch,core.slice.Slice.get,core.option.Option.copied,core.option.OptionOption.flatten,core.option.Option.Insts.CoreMarkerCopy,
      bald_macho_core.Placement.Insts.CoreMarkerCopy]

theorem sec_ : input objects (atom 0#u32) = ok code := by
  have zero : UScalar.cast .Usize (0#u32 : Std.U32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  obtain ⟨a,a1,a2⟩ := Straight.result (Slice.index_usize_spec objects 0#usize (by simp [objects,few]))
  obtain ⟨b,b1,b2⟩ := Straight.result (alloc.vec.Vec.index_usize_spec object.sections 0#usize (by simp [object,vec]))
  obtain rfl : a = object := by simpa [objects,few] using a2
  obtain rfl : b = code := by simpa [object,vec] using b2
  unfold input
  simp only [bald_macho_ids.AtomId.impl.object,bald_macho_ids.ObjectId.index,bald_macho_ids.AtomId.impl.section,bald_macho_ids.InputSectionId.index,lift,bind_ok,atom,zero,a1]
  rw [alloc.vec.Vec.index_slice_index]
  exact b1

/-- **All steps succeed**: the first function has a place, the second gets that of the first, and then its own half. -/
theorem settled : ∃ out o, settle objects (few [atom 0#u32]) (false,routing) room = ok (.Ok (out,both (some ⟨0#u32,o⟩) none)) ∧ o.val < 4 := by
  obtain ⟨i,m,i_,m_,table_⟩ := table
  obtain ⟨r,found_⟩ := found
  obtain ⟨t,t_,e,n,f⟩ := output
  obtain ⟨o,t',put_,less⟩ := put e n f
  have p_ := (stored none none (some ⟨0#u32,o⟩)).1
  generalize p_' : both (some ⟨0#u32,o⟩) none = p at p_
  obtain ⟨v,push,v_⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new bald_macho_core.OutSec) t (by simp; scalar_tac))
  have lent : ∃ back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice bald_macho_core.OutSec) v 0#usize = ok (t,back) := by
    obtain ⟨⟨x,back⟩,run,x_,_⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v 0#usize (by show 0 < v.val.length; rw [v_]; simp))
    obtain rfl : x = t := by simpa [v_] using x_
    exact ⟨back,by rw [alloc.vec.Vec.index_mut_slice_index]; exact run⟩
  obtain ⟨back,lent⟩ := lent
  have number : bald_macho_ids.OutputSectionId.from_usize_unchecked 0#usize = ok 0#u32 := by
    unfold bald_macho_ids.OutputSectionId.from_usize_unchecked
    have zero : UScalar.cast .U32 (0#usize : Std.Usize) = 0#u32 := UScalar.eq_of_val_eq (by simp)
    simp [lift,zero,massert]
  have one : settle_loop.body room routing objects room.incremental room.slack false routing.sections routing.segments ⟨few [atom 0#u32],0⟩ (alloc.vec.Vec.new _) ⟨none,⟨[]⟩,⟨[]⟩⟩ (both none none) =
      ok (.cont (⟨few [atom 0#u32],1⟩,back t',r,p)) := by
    unfold settle_loop.body add
    simp only [(LoopRounds.item (few [atom 0#u32]) 0 (atom 0#u32) [] (by simp [few])).1,bind_ok,uncurry,sec_]
    simp only [show ({ routing with sections := routing.sections, segments := routing.segments } : bald_macho_section_renames.Routing) = routing from rfl,
      ite_true,named,show (0#usize = alloc.vec.Vec.len (alloc.vec.Vec.new bald_macho_core.OutSec)) = True from eq_true (UScalar.eq_of_val_eq (by simp)),
      show ({ room with incremental := room.incremental, slack := room.slack } : Room) = room from rfl,found_,t_,push,lent,put_,number,p_,bind_ok,uncurry]
  have two : settle_loop.body room routing objects room.incremental room.slack false routing.sections routing.segments ⟨few [atom 0#u32],1⟩ (back t') r p = ok (.done (.Ok (back t',p))) := by
    unfold settle_loop.body
    simp only [LoopRounds.noItem (few [atom 0#u32]) 1 (by simp [few]),bind_ok,uncurry]
  refine ⟨back t',o,?_,less⟩
  rw [p_']
  unfold settle Routes.Insts.CoreDefaultDefault.default
  simp only [core.option.Option.Insts.CoreDefaultDefault.default,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,bind_ok,i_,m_,table_,uncurry,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  unfold settle_loop
  exact (LoopRounds.more one).trans (LoopRounds.last two)

theorem text_fits : Named code :=
  ⟨⟨by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by decide +kernel⟩⟩

/-- **The hypotheses hold together.** The first function has a place in the code section, and the second its second half. -/
theorem placed : ∃ (out : alloc.vec.Vec bald_macho_core.OutSec) (p p' : bald_macho_core.MachoPlacements) (ls : List (List MachoLink.Bald.Part)) (q q' : bald_macho_core.Placement),
    Merged false routing objects [atom 0#u32] out.val ls p ∧ MachoFolded.spot p' (atom 0#u32) = some q ∧ MachoFolded.spot p' (atom 1#u32) = some q' ∧ MachoFolded.further 4 q q' := by
  obtain ⟨out,o,run,less⟩ := settled
  obtain ⟨ls,merged⟩ := settle_is (by decide +kernel) (by
    intro a m s s_
    obtain rfl : a = atom 0#u32 := by simpa [few] using m
    obtain rfl := got (sec_.symm.trans s_)
    exact ⟨text_fits,by simp [Modest,room]⟩) run
  let q : bald_macho_core.Placement := ⟨0#u32,o⟩
  let folds : Slice (AtomId × AtomId) := few [(atom 1#u32,atom 0#u32)]
  have reads : IteratorStream.Reads (core.iter.traits.iterator.IteratorSliceIter (AtomId × AtomId)).next ⟨folds,0⟩ [(atom 1#u32,atom 0#u32)] := by
    simpa [folds,few] using IteratorStream.slice folds
  have fold : place_folded (core.iter.traits.iterator.IteratorSliceIter (AtomId × AtomId)) (both (some q) none) ⟨folds,0⟩ = ok (both (some q) (some q)) := by
    unfold place_folded place_folded_loop
    refine (LoopRounds.more (y := (⟨folds,1⟩,both (some q) (some q))) ?_).trans (LoopRounds.last ?_)
    · change place_folded_loop.body _ _ _ = _
      unfold place_folded_loop.body
      simp only [(LoopRounds.item folds 0 (atom 1#u32,atom 0#u32) [] (by simp [folds,few])).1,bind_ok,uncurry,read,stored]
    · change place_folded_loop.body _ _ _ = _
      unfold place_folded_loop.body
      simp only [LoopRounds.noItem folds 1 (by simp [folds,few]),bind_ok,uncurry]
  obtain ⟨n,n1,n2,n_⟩ := Straight.plus64 o 4#u64 (by change o.val+4 ≤ _; scalar_tac)
  let half : Slice (AtomId × Std.U64) := few [(atom 1#u32,4#u64)]
  have within : place_within (both (some q) (some q)) half = ok (both (some q) (some ⟨0#u32,n⟩)) := by
    unfold place_within place_within_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    refine (LoopRounds.more (y := (⟨half,1⟩,both (some q) (some ⟨0#u32,n⟩))) ?_).trans (LoopRounds.last ?_)
    · unfold place_within_loop.body
      simp only [(LoopRounds.item half 0 (atom 1#u32,4#u64) [] (by simp [half,few])).1,bind_ok,uncurry,read,stored,lift,q,n1,n2]
    · unfold place_within_loop.body
      simp only [LoopRounds.noItem half 1 (by simp [half,few]),bind_ok,uncurry]
  have ne : atom 0#u32 ≠ atom 1#u32 := by
    intro e
    have := congrArg (fun a : AtomId => a.section.val) e
    exact absurd this (by decide)
  have start : MachoFolded.spot (both (some q) none) (atom 0#u32) = some q := rfl
  obtain ⟨same,stay⟩ := MachoFolded.folded_is reads (by simp) fold
  have same := same (atom 1#u32,atom 0#u32) (by simp) (by simpa using ne)
  obtain ⟨moved,_,keep⟩ := MachoFolded.within_is (offsets := half) (by simp [half,few]) (by
    intro x m r r_
    obtain rfl : x = (atom 1#u32,4#u64) := by simpa [half,few] using m
    obtain rfl := Option.some.inj ((same.trans start).symm.trans r_)
    show o.val+4 < _; omega) within
  obtain ⟨q',at_,more⟩ := moved (atom 1#u32,4#u64) (by simp [half,few]) q (same.trans start)
  exact ⟨out,_,both (some q) (some ⟨0#u32,n⟩),ls,q,q',by simpa [few] using merged,(keep _ (by simpa [half,few] using ne)).trans ((stay _ (by simpa using ne)).trans start),at_,more⟩

/-- The piece of the claim for each function. -/
def piece : MachoLink.Piece := { (default : MachoLink.Piece) with segment := "__TEXT", «name» := "__text", flags := 0x80000400 }

/-- The first function's section has a name and a type that the claim allows. -/
theorem housed : ∃ (n : Str × Str) (s : bald_macho_core.OutSec) (x : MachoLink.Bald.Part), (∃ y ∈ MachoLink.Meaning.Link.names piece, MachoHouse.Spells n.1 y.1 ∧ MachoHouse.Spells n.2 y.2) ∧
    Bears s n ∧ x.object = 0 ∧ x.index = 0 ∧ MachoLink.Meaning.Link.kindOf s.flags.val = MachoLink.Meaning.Link.kindOf piece.flags ∧ s.flags.val &&& 0x80000400 ≠ 0 := by
  obtain ⟨out,p,p',ls,q,q',merged,_⟩ := placed
  obtain ⟨r,l,x,_,l_,x_,is,_⟩ := merged.places (atom 0#u32) (by simp)
  have inside := (List.getElem?_eq_some_iff.mp l_).1
  obtain ⟨s,s_⟩ : ∃ s, out.val[r.out_sec.val]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [merged.holds.length_eq]; exact inside)⟩
  obtain ⟨a,m,_,sec,s1,suits⟩ := merged.suits _ s l x s_ l_ x_
  obtain rfl : a = atom 0#u32 := by simpa using m
  obtain rfl := got (sec_.symm.trans s1)
  obtain ⟨n,n_,bears⟩ := suits.names
  obtain ⟨kind,code_⟩ := MachoHouse.kind_in suits
  exact ⟨n,s,x,MachoHouse.names_in (p := piece) (by unfold MachoHouse.Spells; decide +kernel) (by unfold MachoHouse.Spells; decide +kernel) rfl rfl rfl (fun h => absurd h (by decide)) n_,bears,
    is.1,is.2,kind,code_ (by decide +kernel)⟩

#print axioms settled
#print axioms placed
#print axioms housed
end MachoSettleExample
