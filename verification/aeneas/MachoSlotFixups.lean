import MachoSlotTables
import ParLaws

/-! How Bald plans chained fixups: one for each request, with the names numbered. See clanker-docs/macho-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_finish_dyld
open PartialLoop (bound pushed)
open ParFold (same)
open MachoSlotRows MachoSlotRequests MachoSlotTables
open SharedTypes.bald_macho_opcodes (Rebase Bind)
open SharedTypes.bald_macho_chain_encoding (Fixup Import)
namespace MachoSlotFixups
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- What layout says of the image. -/
structure Rising (s : SlotSegments) : Prop where
  ends : ∀ d ∈ s.data.val, d.vmaddr.val+d.vmsize.val < 2^64
  start : ∀ d ∈ s.data.val, s.base.val ≤ d.vmaddr.val

def segments (layout : bald_macho_layout.ImageLayout) (text : bald_macho_ids.OutputSegmentId) (base : Std.U64) : SlotSegments :=
  { data := alloc.vec.Vec.deref layout.data_segs, text, base }

variable {layout : bald_macho_layout.ImageLayout} {text : bald_macho_ids.OutputSegmentId} {base : Std.U64}

theorem deref_is {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem each_yields {α : Type} (v : alloc.vec.Vec α) : (core.iter.traits.iterator.IteratorSliceIter α).Yields ⟨alloc.vec.Vec.deref v,0⟩ v.val := by
  have := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref v) 0
  rwa [List.drop_zero,deref_is] at this

theorem index_is (s : bald_macho_ids.OutputSegmentId) : ∃ i, bald_macho_ids.OutputSegmentId.index s = ok i ∧ i.val = s.val := by
  refine ⟨_,rfl,?_⟩
  rw [UScalar.cast_val_eq]
  have : s.val < 2^8 := s.bv.isLt
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))

/-- A segment for data is found by its number. -/
theorem address_is {seg : bald_macho_ids.OutputSegmentId} {d} (past : text.val < seg.val) (at_ : (alloc.vec.Vec.deref layout.data_segs).val[seg.val-(text.val+1)]? = some d) :
    segment_address layout text seg = ok (d.vmaddr,d.fileoff) := by
  obtain ⟨i,ri,vi⟩ := index_is seg
  obtain ⟨j,rj,vj⟩ := index_is text
  have small : text.val < 2^8 := text.bv.isLt
  obtain ⟨k,checked,wraps,vk⟩ := Straight.plusSize j 1#usize (by scalar_tac)
  unfold segment_address
  simp only [ri,rj,bind_ok,lift,checked,wraps]
  have at_' : (alloc.vec.Vec.deref layout.data_segs).val[(core.num.Usize.saturating_sub i k).val]? = some d := by
    rw [show (core.num.Usize.saturating_sub i k).val = seg.val-(text.val+1) by
      have : (core.num.Usize.saturating_sub i k).val = i.val-k.val := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt))
      rw [this,vi,vk,vj]; rfl]
    exact at_
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get]
  simp [Slice.getElem?_Usize_eq,at_',core.option.Option.map,core.option.Option.unwrap_or,
    segment_address.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SegOutPairU64U64,segment_address.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SegOutPairU64U64.call_once]

/-- Where a row's field is. -/
theorem whole_place {s : SlotSegments} {seg : bald_macho_ids.OutputSegmentId} {off : Std.U64} (h : Whole s seg.val off.val) :
    ∃ d, s.text.val < seg.val ∧ s.data.val[seg.val-(s.text.val+1)]? = some d ∧ off.val+8 ≤ d.vmsize.val ∧ placeOf s seg off = d.vmaddr.val+off.val := by
  obtain ⟨past,d,at_,room⟩ := h
  refine ⟨d,past,at_,room,?_⟩
  unfold placeOf spot
  rw [ite_eq_left past,at_]
  simp [show off.val < d.vmsize.val by omega]

/-! ## Binds -/

theorem compares (a b : Slice Std.U8) : (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)).partialEqInst.eq a b = ok (decide (a = b)) := by
  have same_text : (a.val.map UScalar.val == b.val.map UScalar.val) = decide (a = b) := by
    have inj := (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) : Function.Injective (List.map (UScalar.val (ty := .U8))))
    rw [Bool.eq_iff_iff]; simp [inj.eq_iff,Slice.eq_iff]
  change (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq a b = _
  simp [Slice.Insts.CoreCmpEq,Slice.Insts.CoreCmpPartialEqSlice,core.slice.cmp.PartialEqSlice.eq_u8,same_text,core.cmp.EqU8]

theorem copy_is {v w : alloc.vec.Vec Std.U8} (h : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok w) : w = v := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s,run,h⟩ := bound h
  cases same h
  obtain ⟨t,run',is⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) fun _ _ => rfl)
  rw [show s = v.slice from (same (run.symm.trans run')).trans is.symm]

/-- A fixup for a bind. The import that it numbers has the name of the bind. -/
structure Asks (s : SlotSegments) (imports : List Import) (b : Bind) (f : Fixup) : Prop where
  place : f.offset.val+s.base.val = placeOf s b.seg b.seg_off
  sign : f.auth = b.auth
  aim : ∃ i m, f.kind = .Bind i b.addend ∧ imports[i.val]? = some m ∧ m.name = b.name

theorem Asks.more {s : SlotSegments} {imports b f} (h : Asks s imports b f) (l : List Import) : Asks s (imports++l) b f := by
  obtain ⟨p,a,i,m,k,at_,n⟩ := h
  exact ⟨p,a,i,m,k,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_,n⟩

/-- Each fixup has its number in the list to sort. -/
def Listed (fixups : List Fixup) (order : List (Std.U64 × Std.U32)) : Prop := order.map (fun o => (o.1,o.2.val)) = fixups.zipIdx.map fun x => (x.1.offset,x.2)

abbrev Numbers := std.collections.hash.map.HashMap (Slice Std.U8) bald_macho_chain_encoding.ImportId

private theorem narrow {n : Std.Usize} (h : n.val < 2^32) : (UScalar.cast .U32 n : Std.U32).val = n.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h

private theorem wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by
  rw [UScalar.cast_val_eq]
  have : n.val < 2^32 := n.bv.isLt
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])))

private theorem snoc {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β} {x : α} {y : β}, List.Forall₂ R xs ys → R x y → List.Forall₂ R (xs++[x]) (ys++[y])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons a t, h => .cons a (snoc t h)

/-! ## Iterators -/

/-- Two lists side by side, as long as the shorter one. -/
theorem zipped {I J T U : Type} {it : core.iter.traits.iterator.Iterator I T} {jt : core.iter.traits.iterator.Iterator J U} {i : I} {xs : List T} (h : it.Yields i xs) :
    ∀ {j : J} {ys : List U}, jt.Yields j ys → (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair it jt).Yields ⟨i,j⟩ (xs.zip ys) := by
  induction h with
  | @nil i i' stop =>
    intro j ys _
    rw [List.zip_nil_left]
    refine .nil (t := ⟨i',j⟩) ?_
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,stop]
  | @cons i i' _ _ step _ ih =>
    intro j ys k
    cases k with
    | @nil _ j' stop =>
      rw [List.zip_nil_right]
      refine .nil (t := ⟨i',j'⟩) ?_
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,stop]
    | cons step' rest =>
      rw [List.zip_cons_cons]
      refine .cons ?_ (ih rest)
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,step']

/-- The numbers below `n`. -/
theorem numbers_yield (lo hi : Std.U32) (n : Nat) (size : hi.val-lo.val = n) :
    ∃ xs, (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32).Yields ⟨lo,hi⟩ xs ∧ xs.map (·.val) = List.range' lo.val n := by
  induction n generalizing lo with
  | zero =>
    obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_U32_none_spec ⟨lo,hi⟩ (by dsimp; omega))
    exact ⟨[],.nil run,rfl⟩
  | succ n ih =>
    obtain ⟨⟨_,j,last⟩,step,rfl,val,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_U32_some_spec ⟨lo,hi⟩ (by dsimp; omega))
    change j.val = lo.val+1 at val
    obtain ⟨ys,run,values⟩ := ih j (by omega)
    exact ⟨lo :: ys,.cons step run,by simp [List.range',values,val]⟩

/-! ## Binds -/

/-- A number that fits in 32 bits is taken as it is. -/
theorem narrowed {n : Std.Usize} {t} (run : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok t) :
    (∃ x : Std.U32, t = .Ok x ∧ x.val = n.val) ∨ t = .Err () := by
  obtain ⟨t',tried,small,large⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  cases same (run.symm.trans tried)
  by_cases h : n.val ≤ Std.U32.max
  · exact .inl (small h)
  · exact .inr (large (by omega))

/-- The entry of a name: its number, or a place for a new one. -/
theorem entered (m : Numbers) (key : Slice Std.U8) :
    ∃ e, std.collections.hash.map.HashMap.entry (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) m key = ok (e,fun e => ⟨e.entries⟩) ∧
      ((e = .Vacant ⟨m.entries,key⟩ ∧ (m.entries.find? fun e => decide (key = e.1)) = none) ∨
        ∃ n v, e = .Occupied ⟨m.entries,n⟩ ∧ m.entries[n]? = some (key,v) ∧ (m.entries.find? fun e => decide (key = e.1)) = some (key,v)) := by
  obtain ⟨entries⟩ := m
  cases found : entries.findIdx? (fun e => decide (key = e.1)) with
  | none =>
    exact ⟨_,by simp [std.collections.hash.map.HashMap.entry,std.collections.hash.map.place.spec _ key entries (compares key),found],.inl ⟨rfl,by simpa using found⟩⟩
  | some n =>
    obtain ⟨lt,here,before⟩ := List.findIdx?_eq_some_iff_getElem.1 found
    have is : key = entries[n].1 := by simpa using here
    refine ⟨_,by simp [std.collections.hash.map.HashMap.entry,std.collections.hash.map.place.spec _ key entries (compares key),found],.inr ⟨n,entries[n].2,rfl,?_,?_⟩⟩
    · rw [List.getElem?_eq_getElem lt]; exact congrArg some (Prod.ext is.symm rfl)
    · rw [show (key,entries[n].2) = entries[n] from Prod.ext is rfl]
      exact List.find?_eq_some_iff_getElem.2 ⟨here,n,lt,rfl,fun j hj => by simpa using before j hj⟩

/-! ## Places -/

abbrev Placing (σ : Type) [Foreign σ] [Calls σ] := plan_chained.closure.Insts.CoreOpsFunctionFnMutTupleShared2RebaseU64 (σ := σ)
abbrev Taking := plan_chained.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2FixupU64

/-- The place of one rebase. -/
theorem placed {r : Rebase} (rising : Rising (segments layout text base)) (whole : Whole (segments layout text base) r.seg.val r.seg_off.val) :
    ∃ o, (Placing σ).call_mut (layout,text,base) r = ok (o,(layout,text,base)) ∧ o.val+base.val = placeOf (segments layout text base) r.seg r.seg_off := by
  obtain ⟨d,past,at_,room,place⟩ := whole_place whole
  have there := List.mem_of_getElem? at_
  have e1 := rising.ends d there
  have e2 := rising.start d there
  have max : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
  obtain ⟨z,checked,wraps,vz⟩ := Straight.plus64 d.vmaddr r.seg_off (by omega)
  obtain ⟨o,checked',wraps',vo⟩ := Straight.minus64 z base (by simp only [segments] at e2; omega)
  refine ⟨o,?_,?_⟩
  · dsimp only [Placing]
    unfold plan_chained.closure.Insts.CoreOpsFunctionFnMutTupleShared2RebaseU64.call_mut
    simp only [show segment_address layout text r.seg = _ from address_is past at_,bind_ok,uncurry_apply_pair,checked,wraps,checked',wraps',lift]
    rfl
  · simp only [place]; simp only [segments] at e2; omega

/-- The place of a rebase, with its number. -/
def Moves (s : SlotSegments) (x : Rebase × Nat) (o : Std.U64 × Std.U32) : Prop := o.1.val+s.base.val = placeOf s x.1.seg x.1.seg_off ∧ o.2.val = x.2

theorem zip_numbers {α : Type} {f : α → Std.U64} : ∀ {l : List α} {ns : List Std.U32} {k : Nat}, ns.map (·.val) = List.range' k l.length →
    ((l.map f).zip ns).map (fun o => (o.1,o.2.val)) = (l.zipIdx k).map fun x => (f x.1,x.2)
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp [List.range'] at h
  | x :: l, n :: ns, k, h => by
    rw [List.length_cons,List.range'_succ,List.map_cons,List.cons.injEq] at h
    rw [List.map_cons,List.zip_cons_cons,List.map_cons,List.zipIdx_cons,List.map_cons,zip_numbers h.2,h.1]

/-- **All places in one list**: those of the binds, and then those of the rebases, with their numbers. -/
theorem ordered {fixups : alloc.vec.Vec Fixup} {rs : alloc.vec.Vec Rebase} {n : Std.U32} {order : alloc.vec.Vec (Std.U64 × Std.U32)}
    (rising : Rising (segments layout text base)) (whole : ∀ r ∈ rs.val, Whole (segments layout text base) r.seg.val r.seg_off.val)
    (size : n.val = fixups.val.length+rs.val.length)
    (run : core.iter.traits.iterator.Iterator.collect.default (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.iter.traits.iterator.IteratorChain (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Fixup) Taking)
          (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Rebase) (Placing σ)))
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)) (core.iter.traits.collect.FromIteratorVec (Std.U64 × Std.U32))
      ⟨⟨some ⟨⟨alloc.vec.Vec.deref fixups,0⟩,()⟩,⟨⟨alloc.vec.Vec.deref rs,0⟩,(layout,text,base)⟩⟩,⟨0#u32,n⟩⟩ = ok order) :
    ∃ os ms, order.val = os++ms ∧ Listed fixups.val os ∧ List.Forall₂ (Moves (segments layout text base)) (rs.val.zipIdx fixups.val.length) ms := by
  classical
  let place (r : Rebase) : Std.U64 := if m : r ∈ rs.val then (placed (σ := σ) rising (whole r m)).choose else 0#u64
  have is_ (r) (m : r ∈ rs.val) : place r = (placed (σ := σ) rising (whole r m)).choose := by simp only [place,dite_eq_left m]
  have own := core.iter.traits.iterator.Iterator.Yields.map Taking () (fun f => f.offset) (each_yields fixups) fun _ _ => rfl
  have moved := core.iter.traits.iterator.Iterator.Yields.map (Placing σ) (layout,text,base) place (each_yields rs) (by
    intro r m; rw [is_ r m]; exact (placed (σ := σ) rising (whole r m)).choose_spec.1)
  obtain ⟨ns,count,nums⟩ := numbers_yield 0#u32 n n.val (by simp)
  have long : ns.length = n.val := by have := congrArg List.length nums; simpa using this
  have all := zipped (core.iter.traits.iterator.Iterator.Yields.chain own moved) count
  have max : 2^32-1 ≤ Std.Usize.max := by scalar_tac
  have low : n.val < 2^32 := n.bv.isLt
  obtain ⟨v,collected,is⟩ := all.collect (by rw [List.length_zip,long]; omega)
  cases same (run.symm.trans collected)
  have cut : ns = ns.take fixups.val.length++ns.drop fixups.val.length := (List.take_append_drop ..).symm
  have parts : ns.map (·.val) = List.range' 0 fixups.val.length++List.range' fixups.val.length rs.val.length := by
    rw [nums,size]; simpa using (List.range'_append_1 (s := 0) (m := fixups.val.length) (n := rs.val.length)).symm
  refine ⟨(fixups.val.map fun f => f.offset).zip (ns.take fixups.val.length),(rs.val.map place).zip (ns.drop fixups.val.length),?_,?_,?_⟩
  · rw [is]; conv_lhs => rw [cut]
    exact List.zip_append (by simp [long]; omega)
  · refine zip_numbers (k := 0) ?_
    rw [List.map_take,parts,List.take_left' (by simp)]
  · have h := zip_numbers (l := rs.val) (f := place) (ns := ns.drop fixups.val.length) (k := fixups.val.length) (by rw [List.map_drop,parts,List.drop_left' (by simp)])
    refine List.forall₂_iff_get.mpr ⟨?_,fun k lt lt' => ?_⟩
    · have := congrArg List.length h; simpa using this.symm
    · simp only [List.length_zipIdx] at lt
      have e := congrArg (·[k]?) h
      simp only [List.getElem?_map,List.getElem?_eq_getElem lt',List.getElem?_zipIdx,List.getElem?_eq_getElem lt,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
      simp only [List.get_eq_getElem,List.getElem_zipIdx]
      refine ⟨?_,by simpa using e.2⟩
      have m : rs.val[k] ∈ rs.val := List.getElem_mem _
      rw [show ((rs.val.map place).zip (ns.drop fixups.val.length))[k].1 = _ from e.1,is_ _ m]
      exact (placed (σ := σ) rising (whole _ m)).choose_spec.2
#print axioms ordered

/-! ## The plan -/

theorem order_perm {par : bald_par.Par} {s out : Slice (Std.U64 × Std.U32)} (run : bald_par.Par.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU32) par s = ok out) :
    out.val.Perm s.val := by
  have law : bald_par.sort.Order (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU32).cmp s.val
      fun a b => decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val) := by
    refine ⟨fun a _ b _ => ⟨if a.1.val = b.1.val then compare a.2.val b.2.val else compare a.1.val b.1.val,?_,?_⟩,fun a _ b _ h => ?_,fun a _ b _ c _ h k => ?_⟩
    · have p1 (x y : Std.U64) : core.cmp.impls.OrdU64.cmp x y = compare x.val y.val := rfl
      have p2 (x y : Std.U32) : core.cmp.impls.OrdU32.cmp x y = compare x.val y.val := rfl
      simp only [Pair.Insts.CoreCmpOrd,core.cmp.OrdU64,core.cmp.OrdU32,core.tuple.OrdPair.cmp,liftFun2,lift,p1,p2,bind_ok]
      rcases Nat.lt_trichotomy a.1.val b.1.val with h | h | h
      · simp [Nat.compare_eq_lt.mpr h,Nat.ne_of_lt h]
      · simp [h]
      · simp [Nat.compare_eq_gt.mpr h,Nat.ne_of_gt h]
    · split <;> rw [Nat.compare_eq_lt,decide_eq_true_iff] <;> omega
    · simp at h ⊢; omega
    · simp at h k ⊢; omega
  obtain ⟨o,run',perm,_⟩ := ParLaws.unstable_ok law
  rw [← same (run'.symm.trans run)]
  exact perm

/-- **One place to fix for each request**, each with its number. The binds come first. -/
theorem planned_is {par : bald_par.Par} {bs : alloc.vec.Vec Bind} {rs : alloc.vec.Vec Rebase} {p : PlannedFixups}
    (rising : Rising (segments layout text base)) (binds : ∀ b ∈ bs.val, Whole (segments layout text base) b.seg.val b.seg_off.val)
    (rebases : ∀ r ∈ rs.val, Whole (segments layout text base) r.seg.val r.seg_off.val)
    (fits : bs.val.length+rs.val.length ≤ Std.Usize.max) (run : plan_chained par bs rs layout text base = ok (.Ok p)) :
    p.rebases = rs ∧ List.Forall₂ (Asks (segments layout text base) p.imports.val) bs.val p.binds.val ∧
      (∀ m ∈ p.imports.val, ∃ b ∈ bs.val, m = ⟨b.name,b.dylib_ordinal,b.weak⟩) ∧ bs.val.length+rs.val.length < 2^32 ∧
      ∃ os ms, p.order.val.Perm (os++ms) ∧ Listed p.binds.val os ∧ List.Forall₂ (Moves (segments layout text base)) (rs.val.zipIdx bs.val.length) ms := by
  unfold plan_chained at run
  obtain ⟨m,made,run⟩ := bound run
  obtain rfl : ⟨[]⟩ = m := same made
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨alloc.vec.Vec.deref bs,0⟩ = i := same at_
  unfold plan_chained_loop at run
  refine PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := bs.val)
    (pack := fun i (s : alloc.vec.Vec Import × Numbers × alloc.vec.Vec Fixup) => (i,s.1,s.2.1,s.2.2))
    (fun rest s => ∃ pre, bs.val = pre++rest ∧ List.Forall₂ (Asks (segments layout text base) s.1.val) pre s.2.2.val ∧
      (∀ m ∈ s.1.val, ∃ b ∈ bs.val, m = ⟨b.name,b.dylib_ordinal,b.weak⟩) ∧
      ∀ k i, (s.2.1.entries.find? fun e => decide (k = e.1)).map Prod.snd = some i → ∃ m, s.1.val[i.val]? = some m ∧ m.name.val = k.val)
    (fun r => ∀ p, r = .Ok p → p.rebases = rs ∧ List.Forall₂ (Asks (segments layout text base) p.imports.val) bs.val p.binds.val ∧
      (∀ m ∈ p.imports.val, ∃ b ∈ bs.val, m = ⟨b.name,b.dylib_ordinal,b.weak⟩) ∧ bs.val.length+rs.val.length < 2^32 ∧
      ∃ os ms, p.order.val.Perm (os++ms) ∧ Listed p.binds.val os ∧ List.Forall₂ (Moves (segments layout text base)) (rs.val.zipIdx bs.val.length) ms)
    ?_ ?_ (each_yields bs) (s := (alloc.vec.Vec.new _,⟨[]⟩,alloc.vec.Vec.with_capacity _ (alloc.vec.Vec.len bs)))
    ⟨[],rfl,by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp⟩ run p rfl
  · rintro i j b rest ⟨imports,numbers,fixups⟩ r next ⟨pre,parts,each,from_,has⟩ h
    have h : plan_chained_loop.body par rs layout text base i imports numbers fixups = ok r := h
    have parts' : bs.val = (pre++[b])++rest := by rw [parts]; simp
    have mem : b ∈ bs.val := by rw [parts]; simp
    obtain ⟨d,past,at_,room,place⟩ := whole_place (binds b mem)
    have there := List.mem_of_getElem? at_
    have e1 := rising.ends d there
    have e2 := rising.start d there
    have max : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
    obtain ⟨z,checked,wraps,vz⟩ := Straight.plus64 d.vmaddr b.seg_off (by omega)
    obtain ⟨o,checked',wraps',vo⟩ := Straight.minus64 z base (by simp only [segments] at e2; omega)
    have asks (l : List Import) (n : bald_macho_chain_encoding.ImportId) (m : Import) (there : l[n.val]? = some m) (called : m.name = b.name) :
        Asks (segments layout text base) l b ⟨o,.Bind n b.addend,b.auth⟩ :=
      ⟨by rw [place]; simp only [segments]; simp only [segments] at e2; omega,rfl,n,m,rfl,there,called⟩
    unfold plan_chained_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair,bald_macho_chain_encoding.ImportId.new,alloc.vec.Vec.as_slice] at h
    generalize keyed : alloc.vec.Vec.deref b.name = key at h
    have key_ : key.val = b.name.val := by rw [← keyed]; exact deref_is _
    obtain ⟨e,enter,which⟩ := entered numbers key
    rw [enter] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    rw [show segment_address layout text b.seg = _ from address_is past at_] at h
    rcases which with ⟨rfl,new⟩ | ⟨n,v,rfl,here,old⟩
    · -- A new name.
      simp only at h
      obtain ⟨t,tried,h⟩ := bound h
      rcases narrowed tried with ⟨v,rfl,vn⟩ | rfl
      swap
      · obtain ⟨c,branch,h⟩ := bound h
        cases same branch
        simp only at h
        obtain ⟨_,bad,h⟩ := bound h
        cases same h
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at bad
        exact .inr ⟨_,rfl,fun p is => by subst is; simp only at bad; obtain ⟨_,_,bad⟩ := bound bad; cases same bad⟩
      have size : v.val = imports.val.length := by rw [vn]; simp
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,std.collections.hash.map.VacantEntry.insert,uncurry_apply_pair,checked,wraps,checked',wraps',lift] at h
      obtain ⟨w,copied,h⟩ := bound h
      cases copy_is copied
      obtain ⟨imports',grown,h⟩ := bound h
      obtain ⟨fixups',push,h⟩ := bound h
      have is := pushed _ push
      have more := pushed _ grown
      cases same h
      have here : imports'.val[v.val]? = some ⟨b.name,b.dylib_ordinal,b.weak⟩ := by rw [more,size]; simp
      refine .inl ⟨(imports',_,fixups'),rfl,pre++[b],parts',?_,?_,?_⟩
      · simp only [is]
        exact snoc (each.imp fun _ _ h => by rw [more]; exact h.more _) (asks _ _ _ here rfl)
      · intro x mx
        simp only [more,List.mem_append,List.mem_singleton] at mx
        rcases mx with mx | rfl
        · exact from_ x mx
        · exact ⟨b,mem,rfl⟩
      · intro k i at_i
        simp only [std.collections.hash.map.Entry.entries,List.find?_cons] at at_i
        split at at_i
        · rename_i e
          cases at_i
          exact ⟨_,here,by rw [of_decide_eq_true e]; exact key_.symm⟩
        · obtain ⟨m,at_,n⟩ := has _ _ at_i
          refine ⟨m,?_,n⟩
          simp only [more]
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_
    · simp only [std.collections.hash.map.OccupiedEntry.get,here,bind_ok,uncurry_apply_pair,checked,wraps,checked',wraps',lift] at h
      obtain ⟨fixups',push,h⟩ := bound h
      have is := pushed _ push
      cases same h
      obtain ⟨m,at',is'⟩ := has key v (by rw [old]; rfl)
      exact .inl ⟨(imports,numbers,fixups'),rfl,pre++[b],parts',by simp only [is]; exact snoc each (asks _ _ _ at' (alloc.vec.Vec.eq_iff _ _ |>.mpr (is'.trans key_))),from_,has⟩
  · rintro i j ⟨imports,numbers,fixups⟩ r next ⟨pre,parts,each,from_,_⟩ h
    have h : plan_chained_loop.body par rs layout text base i imports numbers fixups = ok r := h
    rw [List.append_nil] at parts
    subst parts
    unfold plan_chained_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    have count : bs.val.length = fixups.val.length := each.length_eq
    obtain ⟨c,sum,wraps,vc⟩ := Straight.plusSize (alloc.vec.Vec.len fixups) (alloc.vec.Vec.len rs) (by
      have e1 : (alloc.vec.Vec.len fixups).val = fixups.val.length := by simp
      have e2 : (alloc.vec.Vec.len rs).val = rs.val.length := by simp
      omega)
    simp only [sum,wraps,lift,bind_ok] at h
    obtain ⟨t,tried,h⟩ := bound h
    obtain ⟨t',told,h⟩ := bound h
    cases same told
    rcases narrowed tried with ⟨n,rfl,vn⟩ | rfl
    swap
    · obtain ⟨c,branch,h⟩ := bound h
      cases same branch
      simp only at h
      obtain ⟨_,bad,h⟩ := bound h
      cases same h
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at bad
      exact ⟨_,rfl,fun p is => by subst is; simp only at bad; obtain ⟨_,_,bad⟩ := bound bad; cases same bad⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨i1,at_,h⟩ := bound h
    obtain rfl : ⟨alloc.vec.Vec.deref rs,0⟩ = i1 := same at_
    obtain ⟨i2,at_,h⟩ := bound h
    obtain rfl : ⟨⟨alloc.vec.Vec.deref rs,0⟩,(layout,text,base)⟩ = i2 := same at_
    obtain ⟨i3,at_,h⟩ := bound h
    obtain rfl : ⟨alloc.vec.Vec.deref fixups,0⟩ = i3 := same at_
    obtain ⟨i4,at_,h⟩ := bound h
    obtain rfl : ⟨⟨alloc.vec.Vec.deref fixups,0⟩,()⟩ = i4 := same at_
    obtain ⟨i5,at_,h⟩ := bound h
    obtain rfl : ⟨some ⟨⟨alloc.vec.Vec.deref fixups,0⟩,()⟩,⟨⟨alloc.vec.Vec.deref rs,0⟩,(layout,text,base)⟩⟩ = i5 := same (by simpa [core.iter.traits.iterator.Iterator.chain.default,core.iter.traits.collect.IntoIterator.Blanket,core.iter.traits.collect.IntoIterator.Blanket.into_iter] using at_)
    obtain ⟨i6,at_,h⟩ := bound h
    obtain rfl : ⟨⟨some ⟨⟨alloc.vec.Vec.deref fixups,0⟩,()⟩,⟨⟨alloc.vec.Vec.deref rs,0⟩,(layout,text,base)⟩⟩,⟨0#u32,n⟩⟩ = i6 := same (by simpa [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,core.iter.traits.collect.IntoIterator.Blanket,core.iter.traits.collect.IntoIterator.Blanket.into_iter] using at_)
    obtain ⟨order,collected,h⟩ := bound h
    have size : n.val = fixups.val.length+rs.val.length := by rw [vn,vc]; simp
    obtain ⟨os,ms,is,listed,moves⟩ := ordered rising rebases size collected
    obtain ⟨out,sorted,h⟩ := bound h
    have perm := order_perm sorted
    cases same h
    refine ⟨_,rfl,?_⟩
    rintro p ⟨⟩
    have low : n.val < 2^32 := n.bv.isLt
    refine ⟨rfl,each,from_,by omega,os,ms,?_,listed,by rw [count]; exact moves⟩
    rw [← is]
    have e (v : Slice (Std.U64 × Std.U32)) : (⟨v⟩ : alloc.vec.Vec (Std.U64 × Std.U32)).val = v.val := by simp [alloc.vec.Vec.val]
    exact (List.Perm.of_eq (e _)).trans (perm.trans (List.Perm.of_eq (e order.slice).symm))
#print axioms planned_is

/-! ## What the image holds -/

/-- The fixup of a rebase: its target is what the image holds at the place, from the start of the image. -/
structure Slid (s : SlotSegments) (now : Nat → Int) (r : Rebase) (f : Fixup) : Prop where
  place : f.offset.val+s.base.val = placeOf s r.seg r.seg_off
  sign : f.auth = r.auth
  aim : ∃ t, f.kind = .Rebase t ∧ (t.val+s.base.val)%2^64 = (now (placeOf s r.seg r.seg_off)%2^64).toNat

end MachoSlotFixups
