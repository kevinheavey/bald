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

theorem binds_loop {bs : alloc.vec.Vec Bind} {imports : alloc.vec.Vec Import} {fixups : alloc.vec.Vec Fixup} {order : alloc.vec.Vec (Std.U64 × Std.U32)}
    (rising : Rising (segments layout text base)) (whole : ∀ b ∈ bs.val, Whole (segments layout text base) b.seg.val b.seg_off.val) (few : bs.val.length < 2^32) {c d}
    (run : plan_chained_loop ⟨alloc.vec.Vec.deref bs,0⟩ layout text base (alloc.vec.Vec.new _) ⟨[]⟩ (alloc.vec.Vec.with_capacity _ c) (alloc.vec.Vec.with_capacity _ d) =
      ok (imports,fixups,order)) :
    List.Forall₂ (Asks (segments layout text base) imports.val) bs.val fixups.val ∧ Listed fixups.val order.val ∧
      ∀ m ∈ imports.val, ∃ b ∈ bs.val, m = ⟨b.name,b.dylib_ordinal,b.weak⟩ := by
  unfold plan_chained_loop at run
  refine PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := bs.val)
    (pack := fun i (s : alloc.vec.Vec Import × Numbers × alloc.vec.Vec Fixup × alloc.vec.Vec (Std.U64 × Std.U32)) => (i,s.1,s.2.1,s.2.2.1,s.2.2.2))
    (fun rest s => ∃ pre, bs.val = pre++rest ∧ List.Forall₂ (Asks (segments layout text base) s.1.val) pre s.2.2.1.val ∧ Listed s.2.2.1.val s.2.2.2.val ∧
      (∀ m ∈ s.1.val, ∃ b ∈ bs.val, m = ⟨b.name,b.dylib_ordinal,b.weak⟩) ∧ s.1.val.length ≤ pre.length ∧
      ∀ k i, (s.2.1.entries.find? fun e => decide (k = e.1)).map Prod.snd = some i → ∃ m, s.1.val[i.val]? = some m ∧ m.name.val = k.val)
    (fun r => List.Forall₂ (Asks (segments layout text base) r.1.val) bs.val r.2.1.val ∧ Listed r.2.1.val r.2.2.val ∧
      ∀ m ∈ r.1.val, ∃ b ∈ bs.val, m = ⟨b.name,b.dylib_ordinal,b.weak⟩)
    ?_ ?_ (each_yields bs)
    (s := (alloc.vec.Vec.new _,⟨[]⟩,alloc.vec.Vec.with_capacity _ c,alloc.vec.Vec.with_capacity _ d))
    ⟨[],rfl,by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],by simp [Listed,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp⟩ run
  · rintro i j b rest ⟨imports,numbers,fixups,order⟩ r next ⟨pre,parts,each,listed,from_,less,has⟩ h
    have h : plan_chained_loop.body layout text base i imports numbers fixups order = ok r := h
    have parts' : bs.val = (pre++[b])++rest := by rw [parts]; simp
    have mem : b ∈ bs.val := by rw [parts]; simp
    have shorter : pre.length < 2^32 := by rw [parts] at few; simp at few; omega
    obtain ⟨d,past,at_,room,place⟩ := whole_place (whole b mem)
    have there := List.mem_of_getElem? at_
    have e1 := rising.ends d there
    have e2 := rising.start d there
    have max : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
    obtain ⟨z,checked,wraps,vz⟩ := Straight.plus64 d.vmaddr b.seg_off (by omega)
    obtain ⟨o,checked',wraps',vo⟩ := Straight.minus64 z base (by simp only [segments] at e2; omega)
    unfold plan_chained_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair,bald_macho_chain_encoding.ImportId.new,bald_macho_chain_encoding.ImportId.index,lift] at h
    generalize keyed : alloc.vec.Vec.deref b.name = key at h
    have key_ : key.val = b.name.val := by rw [← keyed]; exact deref_is _
    obtain ⟨e,put,enter,own,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec _ numbers key (UScalar.cast .U32 (alloc.vec.Vec.len imports) : Std.U32) (compares key)
    have size : (alloc.vec.Vec.len imports).val = imports.val.length := by simp
    have less : imports.val.length ≤ pre.length := less
    have small : (UScalar.cast .U32 (alloc.vec.Vec.len imports) : Std.U32).val = imports.val.length := by rw [narrow (by omega),size]
    simp only [enter,bind_ok,uncurry_apply_pair,own] at h
    generalize num_ : ((numbers.entries.find? fun e => decide (key = e.1)).map Prod.snd).getD (UScalar.cast .U32 (alloc.vec.Vec.len imports) : Std.U32) = number at h
    obtain ⟨imports',grown,h⟩ := bound h
    -- The number is of an import with the name, and the others stay.
    have which : (∃ l, imports'.val = imports.val++l ∧ ∀ m ∈ l, m = ⟨b.name,b.dylib_ordinal,b.weak⟩) ∧ imports'.val.length ≤ pre.length+1 ∧ ∃ m, imports'.val[number.val]? = some m ∧ m.name = b.name := by
      have old : number.val = imports.val.length ∧ (numbers.entries.find? fun e => decide (key = e.1)) = none ∨ ∃ m, imports.val[number.val]? = some m ∧ m.name = b.name := by
        cases there : numbers.entries.find? fun e => decide (key = e.1) with
        | none => rw [there] at num_; exact .inl ⟨by rw [← num_]; exact small,rfl⟩
        | some e =>
          rw [there] at num_
          obtain ⟨m,at_,is⟩ := has key number (by rw [there]; exact congrArg some num_)
          exact .inr ⟨m,at_,alloc.vec.Vec.eq_iff _ _ |>.mpr (is.trans key_)⟩
      split at grown
      · rename_i fresh
        have fresh : number.val = imports.val.length := by rw [← size,← fresh]; exact (wide number).symm
        obtain ⟨w,copied,grown⟩ := bound grown
        cases copy_is copied
        have is := pushed _ grown
        exact ⟨⟨[_],is,fun m h => List.mem_singleton.mp h⟩,by rw [is]; simp; omega,⟨b.name,b.dylib_ordinal,b.weak⟩,by rw [is,fresh]; simp,rfl⟩
      · rename_i kept
        cases same grown
        refine ⟨⟨[],by simp,by simp⟩,by omega,old.resolve_left fun h => kept (UScalar.eq_of_val_eq (by rw [size,← h.1]; exact wide number))⟩
    obtain ⟨⟨l,is,new⟩,less',m,at_',called⟩ := which
    rw [show segment_address layout text b.seg = _ from address_is past at_] at h
    simp only [bind_ok,uncurry_apply_pair,checked,wraps,checked',wraps'] at h
    obtain ⟨order',push,h⟩ := bound h
    obtain ⟨fixups',push',h⟩ := bound h
    have is1 := pushed _ push
    have is2 := pushed _ push'
    cases same h
    have count := each.length_eq
    have count' : order.val.length = fixups.val.length := by have := congrArg List.length listed; simpa using this
    refine ⟨(imports',_,fixups',order'),rfl,pre++[b],parts',?_,?_,?_,by simpa using less',?_⟩ |> .inl
    · simp only [is2]
      refine snoc (each.imp fun _ _ h => by rw [is]; exact h.more l) ⟨?_,rfl,number,m,rfl,at_',called⟩
      rw [place]; simp only [segments]; simp only [segments] at e2; omega
    · have listed : order.val.map (fun o => (o.1,o.2.val)) = fixups.val.zipIdx.map fun x => (x.1.offset,x.2) := listed
      have : (alloc.vec.Vec.len order).val = fixups.val.length := by rw [← count']; simp
      simp only [Listed,is1,is2,List.map_append,List.zipIdx_append,listed]
      simp only [List.map_cons,List.map_nil,List.zipIdx_cons,List.zipIdx_nil,Nat.zero_add]
      rw [narrow (by simp only at count; omega),this]
    · intro x mx
      simp only [is,List.mem_append] at mx
      rcases mx with mx | mx
      · exact from_ x mx
      · exact ⟨b,mem,new x mx⟩
    · intro k i at_i
      have := after number k
      simp only at at_i this
      rw [this] at at_i
      split at at_i
      · rename_i e; cases at_i; exact ⟨m,at_',by rw [called,e,key_]⟩
      · obtain ⟨m,at_,n⟩ := has _ _ at_i
        refine ⟨m,?_,n⟩
        simp only [is]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_
  · rintro i j ⟨imports,numbers,fixups,order⟩ r next ⟨pre,parts,each,listed,from_,_⟩ h
    have h : plan_chained_loop.body layout text base i imports numbers fixups order = ok r := h
    unfold plan_chained_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    exact ⟨_,(same h).symm,by rw [parts]; simpa using each,listed,from_⟩
#print axioms binds_loop

/-! ## Rebases -/

/-- The place of a rebase, with its number. -/
def Moves (s : SlotSegments) (x : Rebase × Nat) (o : Std.U64 × Std.U32) : Prop := o.1.val+s.base.val = placeOf s x.1.seg x.1.seg_off ∧ o.2.val = x.2

abbrev Placing (σ : Type) [Foreign σ] [Calls σ] := plan_chained.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2RebasePairU64U32 (σ := σ)
abbrev Counted := core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Rebase)

/-- The place of one rebase. Its number counts from the binds. -/
theorem placed {bs : alloc.vec.Vec Bind} {n : Std.Usize} {r : Rebase} (rising : Rising (segments layout text base))
    (whole : Whole (segments layout text base) r.seg.val r.seg_off.val) (few : bs.val.length+n.val < 2^32) :
    ∃ o, (Placing σ).call_mut (layout,text,base,bs) (n,r) = ok (o,(layout,text,base,bs)) ∧ Moves (segments layout text base) (r,bs.val.length+n.val) o := by
  obtain ⟨d,past,at_,room,place⟩ := whole_place whole
  have there := List.mem_of_getElem? at_
  have e1 := rising.ends d there
  have e2 := rising.start d there
  have max : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
  have size : (alloc.vec.Vec.len bs).val = bs.val.length := by simp
  obtain ⟨z,checked,wraps,vz⟩ := Straight.plus64 d.vmaddr r.seg_off (by omega)
  obtain ⟨o,checked',wraps',vo⟩ := Straight.minus64 z base (by simp only [segments] at e2; omega)
  obtain ⟨k,checked2,wraps2,vk⟩ := Straight.plusSize (alloc.vec.Vec.len bs) n (by
    rw [size]; have : 2^32-1 ≤ Std.Usize.max := by scalar_tac
    omega)
  refine ⟨(o,UScalar.cast .U32 k),?_,?_,?_⟩
  · dsimp only [Placing]
    unfold plan_chained.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2RebasePairU64U32.call_mut
    simp only [show segment_address layout text r.seg = _ from address_is past at_,bind_ok,uncurry_apply_pair,checked,wraps,checked',wraps',checked2,wraps2,lift]
    rfl
  · simp only [place]; simp only [segments]; simp only [segments] at e2; omega
  · simp only []
    rw [narrow (by rw [vk,size]; exact few),vk,size]

/-- The rebases' places are added behind those of the binds. -/
theorem rebases_added {bs : alloc.vec.Vec Bind} {rs : alloc.vec.Vec Rebase} {before order : alloc.vec.Vec (Std.U64 × Std.U32)}
    (rising : Rising (segments layout text base)) (whole : ∀ r ∈ rs.val, Whole (segments layout text base) r.seg.val r.seg_off.val)
    (few : bs.val.length+rs.val.length < 2^32) (size : before.val.length = bs.val.length)
    (run : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorMap Counted (Placing σ)))
      before ⟨⟨⟨alloc.vec.Vec.deref rs,0⟩,0#usize⟩,(layout,text,base,bs)⟩ = ok order) :
    ∃ l, order.val = before.val++l ∧ List.Forall₂ (Moves (segments layout text base)) (rs.val.zipIdx bs.val.length) l := by
  obtain ⟨xs,each,items,numbers⟩ := PartialPicks.numbered (alloc.vec.Vec.deref rs) 0#usize rs.val (by rw [deref_is]; rfl)
  have count : xs.length = rs.val.length := by rw [← items,List.length_map]
  have one : ∀ p ∈ xs, ∃ o, (Placing σ).call_mut (layout,text,base,bs) p = ok (o,(layout,text,base,bs)) ∧
      Moves (segments layout text base) (p.2,bs.val.length+p.1.val) o := by
    intro p m
    have here : p.2 ∈ rs.val := by rw [← items]; exact List.mem_map_of_mem m
    have less : p.1.val ∈ List.range' (0#usize : Std.Usize).val rs.val.length := by rw [← numbers]; exact List.mem_map_of_mem (f := fun p : Std.Usize × Rebase => p.1.val) m
    have less : p.1.val < rs.val.length := by simpa using less
    exact placed rising (whole _ here) (by omega)
  classical
  let place (p : Std.Usize × Rebase) : Std.U64 × Std.U32 := if m : p ∈ xs then (one p m).choose else (0#u64,0#u32)
  have is_ (p) (m : p ∈ xs) : place p = (one p m).choose := by simp only [place,dite_eq_left m]
  have mapped := core.iter.traits.iterator.Iterator.Yields.map (Placing σ) (layout,text,base,bs) place each (by
    intro p m
    rw [is_ p m]; exact (one p m).choose_spec.1)
  have fits : (before.val++xs.map place).length ≤ Std.Usize.max := by
    have : 2^32-1 ≤ Std.Usize.max := by scalar_tac
    rw [List.length_append,List.length_map]; omega
  have is := alloc.vec.Vec.extend_eq (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorMap Counted (Placing σ)))
    before _ rfl mapped fits
  cases same (run.symm.trans is)
  refine ⟨xs.map place,alloc.vec.Vec.from_val _ _,?_⟩
  have pairs : rs.val.zipIdx bs.val.length = xs.map fun p => (p.2,bs.val.length+p.1.val) := by
    rw [List.zipIdx_eq_zip_range']
    have : List.range' bs.val.length rs.val.length = xs.map fun p => bs.val.length+p.1.val := by
      have := congrArg (List.map (bs.val.length+·)) numbers
      rw [List.map_map,List.map_add_range'] at this
      simpa [Function.comp_def] using this.symm
    rw [this]; conv_lhs => rw [← items]
    rw [List.zip_map']
  rw [pairs,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro p m
  rw [is_ p m]; exact (one p m).choose_spec.2
#print axioms rebases_added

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
  obtain ⟨c,checked,wraps,count⟩ := Straight.plusSize (alloc.vec.Vec.len bs) (alloc.vec.Vec.len rs) (by simpa using fits)
  simp only [checked,wraps,lift,bind_ok] at run
  obtain ⟨t,tried,_,large⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec c)
  obtain ⟨t',tried',run⟩ := bound run
  cases same (tried'.symm.trans tried)
  obtain ⟨b,failed,run⟩ := bound run
  split at run
  · obtain ⟨_,_,run⟩ := bound run; cases same run
  rename_i went
  have few : bs.val.length+rs.val.length < 2^32 := by
    by_contra big
    have max : Std.U32.max = 2^32-1 := by simp [Std.U32.max,Std.U32.numBits]
    have e1 : (alloc.vec.Vec.len bs).val = bs.val.length := by simp
    have e2 : (alloc.vec.Vec.len rs).val = rs.val.length := by simp
    rw [large (by omega)] at failed
    exact went (same failed).symm
  obtain ⟨m,made,run⟩ := bound run
  obtain rfl : ⟨[]⟩ = m := same made
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨alloc.vec.Vec.deref bs,0⟩ = i := same at_
  obtain ⟨⟨imports,fixups,first⟩,h1,run⟩ := bound run
  obtain ⟨each,listed,from_⟩ := binds_loop rising binds (by omega) h1
  simp only [uncurry_apply_pair] at run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨alloc.vec.Vec.deref rs,0⟩ = i := same at_
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨⟨alloc.vec.Vec.deref rs,0⟩,0#usize⟩ = i := same at_
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨⟨⟨alloc.vec.Vec.deref rs,0⟩,0#usize⟩,(layout,text,base,bs)⟩ = i := same at_
  have size : first.val.length = bs.val.length := by
    have := congrArg List.length listed
    simp only [List.length_map,List.length_zipIdx] at this
    rw [this,each.length_eq]
  obtain ⟨order,h2,run⟩ := bound run
  obtain ⟨ms,is,moved⟩ := rebases_added rising rebases few size h2
  obtain ⟨out,sorted,run⟩ := bound run
  have perm := order_perm sorted
  cases same run
  refine ⟨rfl,each,from_,few,first.val,ms,?_,listed,moved⟩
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
