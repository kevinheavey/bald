import OrderedRows

/-! Reading ordered rows back. Every byte string either is the rows of some valid list, and then it is read as that list, or is refused. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_incr_ordered_state
open SnapshotCursor OrderedRows
namespace OrderedDecode
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem peel32 {a b : Std.U32} {s t : List Std.U8} (h : le32 a ++ s = le32 b ++ t) : a = b ∧ s = t := by
  obtain ⟨e,r⟩ := List.append_inj h (by rw [le32_length,le32_length])
  refine ⟨UScalar.eq_of_val_eq ?_,r⟩
  have := congrArg Stub.unsigned e
  unfold le32 at this
  rwa [LeFields.value32,LeFields.value32] at this
theorem peel64 {a b : Std.U64} {s t : List Std.U8} (h : le64 a ++ s = le64 b ++ t) : a = b ∧ s = t := by
  obtain ⟨e,r⟩ := List.append_inj h (by rw [le64_length,le64_length])
  refine ⟨UScalar.eq_of_val_eq ?_,r⟩
  have := congrArg Stub.unsigned e
  unfold le64 at this
  rwa [LeFields.value64,LeFields.value64] at this
theorem peel128 {a b : Std.U128} {s t : List Std.U8} (h : le128 a ++ s = le128 b ++ t) : a = b ∧ s = t := by
  obtain ⟨e,r⟩ := List.append_inj h (by rw [le128_length,le128_length])
  refine ⟨UScalar.eq_of_val_eq ?_,r⟩
  have := congrArg Stub.unsigned e
  rwa [value128,value128] at this
theorem peelLength {a b : Nat} {s t : List Std.U8} (ha : a ≤ Std.Usize.max) (hb : b ≤ Std.Usize.max) (h : lengthBytes a ++ s = lengthBytes b ++ t) : a = b ∧ s = t := by
  obtain ⟨e,r⟩ := List.append_inj h (by rw [lengthBytes_length,lengthBytes_length])
  have := congrArg Stub.unsigned e
  rw [lengthBytes_value ha,lengthBytes_value hb] at this
  exact ⟨this,r⟩
theorem peelBlob {a b s t : List Std.U8} (ha : a.length ≤ Std.Usize.max) (hb : b.length ≤ Std.Usize.max) (h : blob a ++ s = blob b ++ t) : a = b ∧ s = t := by
  unfold blob at h
  rw [List.append_assoc,List.append_assoc] at h
  obtain ⟨len,r⟩ := peelLength ha hb h
  exact List.append_inj r len
theorem peelDefinitions : ∀ {a b : List Definition} {s t : List Std.U8}, a.length = b.length → a.flatMap definitionBytes ++ s = b.flatMap definitionBytes ++ t → a = b ∧ s = t := by
  intro a
  induction a with
  | nil => intro b s t len h; obtain rfl := List.eq_nil_of_length_eq_zero len.symm; exact ⟨rfl,by simpa using h⟩
  | cons x a ih =>
    intro b s t len h
    cases b with
    | nil => simp at len
    | cons y b =>
      simp only [List.flatMap_cons,definitionBytes,List.append_assoc] at h
      obtain ⟨e1,h⟩ := peel128 h
      obtain ⟨e2,h⟩ := peel32 h
      obtain ⟨rfl,r⟩ := ih (by simpa using len) h
      exact ⟨by rw [show x = y from Prod.ext e1 e2],r⟩

/-- A step either splits off a word or finds too few bytes. -/
theorem word32 (c : Cursor) (good : Good c) : ∃ o c', bald_cache_codec.Cursor.array 4#usize c = ok (o,c') ∧
    ((∃ a, o = some a ∧ Good c' ∧ left c = le32 (core.num.U32.from_le_bytes a) ++ left c') ∨ o = none ∧ (left c).length < 4) := by
  obtain ⟨o,c',run,is⟩ := array_run c good 4#usize
  refine ⟨o,c',run,?_⟩
  split_ifs at is with room
  · obtain ⟨⟨a,rfl,av⟩,g,l⟩ := is
    exact .inl ⟨a,rfl,g,by rw [read32,av,l]; exact (List.take_append_drop ..).symm⟩
  · exact .inr ⟨is,by simpa using room⟩
theorem word64 (c : Cursor) (good : Good c) : ∃ o c', bald_cache_codec.Cursor.array 8#usize c = ok (o,c') ∧
    ((∃ a, o = some a ∧ Good c' ∧ left c = le64 (core.num.U64.from_le_bytes a) ++ left c') ∨ o = none ∧ (left c).length < 8) := by
  obtain ⟨o,c',run,is⟩ := array_run c good 8#usize
  refine ⟨o,c',run,?_⟩
  split_ifs at is with room
  · obtain ⟨⟨a,rfl,av⟩,g,l⟩ := is
    exact .inl ⟨a,rfl,g,by rw [read64,av,l]; exact (List.take_append_drop ..).symm⟩
  · exact .inr ⟨is,by simpa using room⟩
theorem word128 (c : Cursor) (good : Good c) : ∃ o c', bald_cache_codec.Cursor.array 16#usize c = ok (o,c') ∧
    ((∃ a, o = some a ∧ Good c' ∧ left c = le128 (core.num.U128.from_le_bytes a) ++ left c') ∨ o = none ∧ (left c).length < 16) := by
  obtain ⟨o,c',run,is⟩ := array_run c good 16#usize
  refine ⟨o,c',run,?_⟩
  split_ifs at is with room
  · obtain ⟨⟨a,rfl,av⟩,g,l⟩ := is
    exact .inl ⟨a,rfl,g,by rw [read128,av,l]; exact (List.take_append_drop ..).symm⟩
  · exact .inr ⟨is,by simpa using room⟩

/-- The eight bytes of a length are those of its value. -/
private theorem length_read {l : List Std.U8} (long : 8 ≤ l.length) (fits : Stub.unsigned (l.take 8) ≤ Std.Usize.max) : lengthBytes (Stub.unsigned (l.take 8)) = l.take 8 :=
  unsigned_inj (by rw [lengthBytes_length]; simp; omega) (lengthBytes_value fits)

private theorem left_max (c : Cursor) : (left c).length ≤ Std.Usize.max := by
  have := c.bytes.property
  rw [left_length]; exact (Nat.sub_le _ _).trans this

theorem bytes_read (c : Cursor) (good : Good c) : ∃ o c', bald_cache_codec.Cursor.blob c = ok (o,c') ∧
    ((∃ p : Slice Std.U8, o = some p ∧ Good c' ∧ left c = blob p.val ++ left c') ∨ o = none ∧ ∀ l rest, l.length ≤ Std.Usize.max → left c ≠ blob l ++ rest) := by
  have most := left_max c
  obtain ⟨o,c',run,is⟩ := blob_run c good
  refine ⟨o,c',run,?_⟩
  split_ifs at is with room
  · obtain ⟨⟨p,rfl,pv⟩,g,l⟩ := is
    refine .inl ⟨p,rfl,g,?_⟩
    have len : p.val.length = Stub.unsigned ((left c).take 8) := by rw [pv]; simp; omega
    unfold blob
    rw [len,length_read (by omega) (by omega),pv,l,List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]
  · refine .inr ⟨is,fun l rest fits e => room ?_⟩
    have first : (left c).take 8 = lengthBytes l.length := by
      rw [e,blob,List.append_assoc,List.take_append_of_le_length (by rw [lengthBytes_length]),List.take_of_length_le (by rw [lengthBytes_length])]
    rw [first,lengthBytes_value fits,e]
    simp only [blob,List.length_append,lengthBytes_length]; omega

theorem number_read (c : Cursor) (good : Good c) (width : Std.Usize) (pos : 0 < width.val) : ∃ o c', bald_cache_codec.Cursor.count width c = ok (o,c') ∧
    ((∃ n : Std.Usize, o = some n ∧ Good c' ∧ left c = lengthBytes n.val ++ left c' ∧ n.val * width.val ≤ (left c').length) ∨
      o = none ∧ ∀ n rest, n ≤ Std.Usize.max → left c = lengthBytes n ++ rest → rest.length < n * width.val) := by
  have most := left_max c
  obtain ⟨o,c',run,is⟩ := count_run c good width pos
  have grow : Stub.unsigned ((left c).take 8) ≤ Stub.unsigned ((left c).take 8) * width.val := Nat.le_mul_of_pos_right _ pos
  refine ⟨o,c',run,?_⟩
  split_ifs at is with room
  · obtain ⟨⟨n,rfl,nv⟩,g,l⟩ := is
    refine .inl ⟨n,rfl,g,?_,?_⟩
    · rw [nv,length_read (by omega) (by omega),l,List.take_append_drop]
    · rw [nv,l,List.length_drop]; omega
  · refine .inr ⟨is,fun n rest fits e => ?_⟩
    have first : (left c).take 8 = lengthBytes n := by
      rw [e,List.take_append_of_le_length (by rw [lengthBytes_length]),List.take_of_length_le (by rw [lengthBytes_length])]
    rw [first,lengthBytes_value fits,e,List.length_append,lengthBytes_length] at room
    omega

private theorem same_kind (id : OrderedGroup) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption OrderedGroup.Insts.CoreCmpPartialEqOrderedGroup) (some id) (some id) = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  cases id <;> simp [core.option.PartialEqOption.eq,OrderedGroup.Insts.CoreCmpPartialEqOrderedGroup.eq,Discriminant.read_discriminant]

private theorem other_kind (a : Option OrderedGroup) (id : OrderedGroup) (other : a ≠ some id) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption OrderedGroup.Insts.CoreCmpPartialEqOrderedGroup) a (some id) = ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  cases a with
  | none => cases id <;> simp [core.option.PartialEqOption.eq,OrderedGroup.Insts.CoreCmpPartialEqOrderedGroup.eq,Discriminant.read_discriminant]
  | some a => cases a <;> cases id <;> first | exact (other rfl).elim | (simp [core.option.PartialEqOption.eq,OrderedGroup.Insts.CoreCmpPartialEqOrderedGroup.eq,Discriminant.read_discriminant]; decide)

private theorem top_bit : ∃ top : Std.U32, (1#u32 <<< 31#i32 : Result Std.U32) = ok top ∧ Std.U32.wrapping_shl 1#u32 (IScalar.hcast .U32 31#i32) = top ∧ top.val = 2147483648 :=
  ⟨_,Straight.shl 1#u32 31#i32 (by decide),Straight.shlU32 1#u32 31#i32 (by decide),by decide⟩

/-- What the checks after the last definition answer. -/
theorem finish_run (id : OrderedGroup) (rows : alloc.vec.Vec Entry) (r : Entry) (iter : core.ops.range.Range Std.Usize) (c : Cursor) (over : iter.end.val ≤ iter.start.val)
    (few : rows.val.length < Std.Usize.max) :
    ∃ rows' o, decode_rows_loop0_loop0.body id rows r.owner r.ordinal r.output r.alignment r.offset r.len r.key r.name iter c r.definitions = ok (done (c,rows',o,true)) ∧
      ((Valid id r ∧ o = none ∧ rows'.val = rows.val ++ [r]) ∨ (¬ Valid id r ∧ o = some none)) := by
  obtain ⟨⟨_,_⟩,nx,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_none_spec iter over)
  obtain ⟨top,shift,shift',topv⟩ := top_bit
  have names : (alloc.vec.Vec.deref r.name).val = r.name.val := by simp [alloc.vec.Vec.deref]
  have most : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX,U32.rMax]
  simp only [decode_rows_loop0_loop0.body,nx,checked_run,bind_ok,bind_tc_ok,uncurry,lift,shift,shift',core.num.U32.is_power_of_two,UScalar.is_power_of_two,
    alloc.vec.Vec.is_empty,group_run,names]
  by_cases h1 : r.definitions.val.Pairwise fun a b => a.1.val < b.1.val
  swap
  · refine ⟨rows,some none,?_,.inr ⟨fun v => h1 v.2.2.2.2.2.2.2,rfl⟩⟩
    rw [ite_eq_right h1]
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
  rw [ite_eq_left h1]
  simp only [core.option.Try.branch,bind_ok,bind_tc_ok]
  by_cases h2 : r.owner = core.num.U32.MAX
  · rw [ite_eq_left h2]; exact ⟨_,_,rfl,.inr ⟨fun v => v.1 (by rw [h2]; exact most),rfl⟩⟩
  rw [ite_eq_right h2]
  have h2 : r.owner.val ≠ 2^32 - 1 := fun e => h2 (UScalar.eq_of_val_eq (e.trans most.symm))
  by_cases h3 : r.output ≥ top
  · rw [ite_eq_left h3]; exact ⟨_,_,rfl,.inr ⟨fun v => by have := v.2.1; have h3 : top.val ≤ r.output.val := h3; omega,rfl⟩⟩
  rw [ite_eq_right h3]
  have h3 : r.output.val < 2^31 := by have h3 : ¬ top.val ≤ r.output.val := h3; omega
  by_cases h4 : r.alignment.val.isPowerOfTwo
  swap
  · refine ⟨rows,some none,?_,.inr ⟨fun v => h4 v.2.2.1,rfl⟩⟩
    simp only [h4,decide_false,Bool.false_eq_true,ite_false]
  simp only [h4,decide_true,ite_true]
  by_cases h5 : r.alignment > 8192#u32
  · rw [ite_eq_left h5]; exact ⟨_,_,rfl,.inr ⟨fun v => by have := v.2.2.2.1; have h5 : 8192 < r.alignment.val := h5; omega,rfl⟩⟩
  rw [ite_eq_right h5]
  have h5 : r.alignment.val ≤ 8192 := by have h5 : ¬ 8192 < r.alignment.val := h5; omega
  have spec := U64.checked_add_bv_spec r.offset r.len
  cases sum : U64.checked_add r.offset r.len with
  | none =>
    rw [sum] at spec
    refine ⟨rows,some none,?_,.inr ⟨fun v => by have := v.2.2.2.2.1; dsimp only at spec; scalar_tac,rfl⟩⟩
    simp only [core.option.Option.is_none,Option.isNone,ite_true]
  | some e =>
    rw [sum] at spec
    have h6 : r.offset.val + r.len.val < 2^64 := by have := spec.1; scalar_tac
    simp only [core.option.Option.is_none,Option.isNone,Bool.false_eq_true,ite_false]
    by_cases h7 : r.key.val = []
    · refine ⟨rows,some none,?_,.inr ⟨fun v => v.2.2.2.2.2.1 h7,rfl⟩⟩
      simp [alloc.vec.Vec.length,h7]
    have h7' : ¬ r.key.length = 0 := fun e => h7 (List.eq_nil_of_length_eq_zero e)
    simp only [h7',decide_false,Bool.false_eq_true,ite_false]
    by_cases h8 : kind r.name.val = some id
    swap
    · refine ⟨rows,some none,?_,.inr ⟨fun v => h8 v.2.2.2.2.2.2.1,rfl⟩⟩
      simp only [other_kind _ _ h8,bind_ok,ite_true]
    obtain ⟨rows',push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec rows r few)
    refine ⟨rows',none,?_,.inl ⟨⟨h2,h3,h4,h5,h6,h7,h8,h1⟩,rfl,pv⟩⟩
    simp only [h8,same_kind,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,push]

/-- The definitions of a row, whose number is known to fit, and then the checks. -/
theorem definitions_run (id : OrderedGroup) (rows : alloc.vec.Vec Entry) (few : rows.val.length < Std.Usize.max) (n : Nat) :
    ∀ (r : Entry) (iter : core.ops.range.Range Std.Usize) (c : Cursor), Good c → iter.end.val - iter.start.val = n → 20 * n ≤ (left c).length →
      r.definitions.val.length + n ≤ Std.Usize.max →
      ∃ c' rows' o ds more, decode_rows_loop0_loop0 iter id c rows r.owner r.ordinal r.output r.alignment r.offset r.len r.key r.name r.definitions = ok (c',rows',o,true) ∧
        ds.val = r.definitions.val ++ more ∧ more.length = n ∧ Good c' ∧ left c = more.flatMap definitionBytes ++ left c' ∧
        ((Valid id { r with definitions := ds } ∧ o = none ∧ rows'.val = rows.val ++ [{ r with definitions := ds }]) ∨ (¬ Valid id { r with definitions := ds } ∧ o = some none)) := by
  induction n with
  | zero =>
    intro r iter c good size _ _
    obtain ⟨rows',o,run,is⟩ := finish_run id rows r iter c (by omega) few
    refine ⟨c,rows',o,r.definitions,[],?_,by simp,rfl,good,rfl,is⟩
    unfold decode_rows_loop0_loop0
    rw [loop.eq_def]
    simp only [run,bind_ok]
  | succ n ih =>
    intro r iter c good size room fits
    obtain ⟨⟨_,j,last⟩,nx,rfl,jv,lastv⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec iter (by omega))
    simp only at jv lastv
    obtain ⟨o1,c1,run1,⟨a1,rfl,g1,l1⟩ | ⟨_,short⟩⟩ := word128 c good
    swap
    · omega
    have s1 : (left c).length = 16 + (left c1).length := by rw [l1,List.length_append,le128_length]
    obtain ⟨o2,c2,run2,⟨a2,rfl,g2,l2⟩ | ⟨_,short⟩⟩ := word32 c1 g1
    swap
    · omega
    have s2 : (left c1).length = 4 + (left c2).length := by rw [l2,List.length_append,le32_length]
    obtain ⟨v,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec r.definitions (core.num.U128.from_le_bytes a1,core.num.U32.from_le_bytes a2) (by omega))
    have step : decode_rows_loop0_loop0.body id rows r.owner r.ordinal r.output r.alignment r.offset r.len r.key r.name iter c r.definitions = ok (cont (⟨j,last⟩,c2,v)) := by
      simp only [decode_rows_loop0_loop0.body,nx,run1,run2,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,push]
    have lv : v.val.length = r.definitions.val.length + 1 := by rw [pv]; simp
    obtain ⟨c',rows',o,ds,more,go,pre,len,g',l',is⟩ := ih { r with definitions := v } ⟨j,last⟩ c2 g2 (by simp only; rw [lastv,jv]; omega) (by omega) (by simp only; omega)
    simp only at go pre is
    refine ⟨c',rows',o,ds,(core.num.U128.from_le_bytes a1,core.num.U32.from_le_bytes a2) :: more,?_,by rw [pre,pv,List.append_assoc]; rfl,by simp [len],g',?_,is⟩
    · unfold decode_rows_loop0_loop0 at go ⊢
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact go
    · rw [l1,l2,l',List.flatMap_cons,definitionBytes]
      simp only [List.append_assoc]

/-- Rows of the same bytes are the same. -/
theorem row_peel {a b : Entry} {s t : List Std.U8} (h : rowBytes a ++ s = rowBytes b ++ t) : a = b ∧ s = t := by
  simp only [rowBytes,List.append_assoc] at h
  obtain ⟨e1,h⟩ := peel32 h
  obtain ⟨e2,h⟩ := peel32 h
  obtain ⟨e3,h⟩ := peel32 h
  obtain ⟨e4,h⟩ := peel32 h
  obtain ⟨e5,h⟩ := peel64 h
  obtain ⟨e6,h⟩ := peel64 h
  obtain ⟨e7,h⟩ := peelBlob a.key.property b.key.property h
  obtain ⟨e8,h⟩ := peelBlob a.name.property b.name.property h
  obtain ⟨n,h⟩ := peelLength a.definitions.property b.definitions.property h
  obtain ⟨e9,tail⟩ := peelDefinitions n h
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := b
  simp only at e1 e2 e3 e4 e5 e6 e7 e8 e9
  subst e1 e2 e3 e4 e5 e6
  obtain rfl := alloc.vec.Vec.ext _ _ e7
  obtain rfl := alloc.vec.Vec.ext _ _ e8
  obtain rfl := alloc.vec.Vec.ext _ _ e9
  exact ⟨rfl,tail⟩

private theorem copy_run (p : Slice Std.U8) : ∃ v, alloc.slice.Slice.to_vec core.clone.CloneU8 p = ok v ∧ v.val = p.val := by
  obtain ⟨v,run,e⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 p (fun _ _ => rfl))
  exact ⟨v,run,by rw [e]; rfl⟩

/-- One row: the bytes start with a valid one, or no valid row starts them. -/
theorem row_run (id : OrderedGroup) (iter : core.ops.range.Range Std.Usize) (c : Cursor) (good : Good c) (rows : alloc.vec.Vec Entry) (few : rows.val.length < Std.Usize.max)
    (more : iter.start.val < iter.end.val) :
    ∃ step, decode_rows_loop0.body id iter c rows = ok step ∧
      ((∃ iter' c' rows' r, step = cont (iter',c',rows') ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end ∧ Valid id r ∧ rows'.val = rows.val ++ [r] ∧
          Good c' ∧ left c = rowBytes r ++ left c') ∨
        (step = done none ∧ ∀ r rest, Valid id r → left c ≠ rowBytes r ++ rest)) := by
  obtain ⟨⟨_,j,last⟩,nx,rfl,jv,lastv⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec iter more)
  simp only at jv lastv
  obtain ⟨o1,c1,run1,⟨a1,rfl,g1,l1⟩ | ⟨rfl,short⟩⟩ := word32 c good
  swap
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨rfl,fun r rest _ e => ?_⟩⟩
    simp only [rowBytes,List.append_assoc] at e
    have := congrArg List.length e
    rw [List.length_append,le32_length] at this; omega
  obtain ⟨o2,c2,run2,⟨a2,rfl,g2,l2⟩ | ⟨rfl,short⟩⟩ := word32 c1 g1
  swap
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨rfl,fun r rest _ e => ?_⟩⟩
    simp only [rowBytes,List.append_assoc] at e
    rw [l1] at e; replace e := (peel32 e).2
    have := congrArg List.length e
    rw [List.length_append,le32_length] at this; omega
  obtain ⟨o3,c3,run3,⟨a3,rfl,g3,l3⟩ | ⟨rfl,short⟩⟩ := word32 c2 g2
  swap
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,run3,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨rfl,fun r rest _ e => ?_⟩⟩
    simp only [rowBytes,List.append_assoc] at e
    rw [l1] at e; replace e := (peel32 e).2
    rw [l2] at e; replace e := (peel32 e).2
    have := congrArg List.length e
    rw [List.length_append,le32_length] at this; omega
  obtain ⟨o4,c4,run4,⟨a4,rfl,g4,l4⟩ | ⟨rfl,short⟩⟩ := word32 c3 g3
  swap
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,run3,run4,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨rfl,fun r rest _ e => ?_⟩⟩
    simp only [rowBytes,List.append_assoc] at e
    rw [l1] at e; replace e := (peel32 e).2
    rw [l2] at e; replace e := (peel32 e).2
    rw [l3] at e; replace e := (peel32 e).2
    have := congrArg List.length e
    rw [List.length_append,le32_length] at this; omega
  obtain ⟨o5,c5,run5,⟨a5,rfl,g5,l5⟩ | ⟨rfl,short⟩⟩ := word64 c4 g4
  swap
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,run3,run4,run5,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨rfl,fun r rest _ e => ?_⟩⟩
    simp only [rowBytes,List.append_assoc] at e
    rw [l1] at e; replace e := (peel32 e).2
    rw [l2] at e; replace e := (peel32 e).2
    rw [l3] at e; replace e := (peel32 e).2
    rw [l4] at e; replace e := (peel32 e).2
    have := congrArg List.length e
    rw [List.length_append,le64_length] at this; omega
  obtain ⟨o6,c6,run6,⟨a6,rfl,g6,l6⟩ | ⟨rfl,short⟩⟩ := word64 c5 g5
  swap
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,run3,run4,run5,run6,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨rfl,fun r rest _ e => ?_⟩⟩
    simp only [rowBytes,List.append_assoc] at e
    rw [l1] at e; replace e := (peel32 e).2
    rw [l2] at e; replace e := (peel32 e).2
    rw [l3] at e; replace e := (peel32 e).2
    rw [l4] at e; replace e := (peel32 e).2
    rw [l5] at e; replace e := (peel64 e).2
    have := congrArg List.length e
    rw [List.length_append,le64_length] at this; omega
  obtain ⟨o7,c7,run7,⟨p7,rfl,g7,l7⟩ | ⟨rfl,short⟩⟩ := bytes_read c6 g6
  swap
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,run3,run4,run5,run6,run7,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨rfl,fun r rest _ e => ?_⟩⟩
    simp only [rowBytes,List.append_assoc] at e
    rw [l1] at e; replace e := (peel32 e).2
    rw [l2] at e; replace e := (peel32 e).2
    rw [l3] at e; replace e := (peel32 e).2
    rw [l4] at e; replace e := (peel32 e).2
    rw [l5] at e; replace e := (peel64 e).2
    rw [l6] at e; replace e := (peel64 e).2
    exact short _ _ r.key.property e
  obtain ⟨v7,copy7,cv7⟩ := copy_run p7
  obtain ⟨o8,c8,run8,⟨p8,rfl,g8,l8⟩ | ⟨rfl,short⟩⟩ := bytes_read c7 g7
  swap
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,run3,run4,run5,run6,run7,copy7,run8,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨rfl,fun r rest _ e => ?_⟩⟩
    simp only [rowBytes,List.append_assoc] at e
    rw [l1] at e; replace e := (peel32 e).2
    rw [l2] at e; replace e := (peel32 e).2
    rw [l3] at e; replace e := (peel32 e).2
    rw [l4] at e; replace e := (peel32 e).2
    rw [l5] at e; replace e := (peel64 e).2
    rw [l6] at e; replace e := (peel64 e).2
    rw [l7] at e; replace e := (peelBlob p7.property r.key.property e).2
    exact short _ _ r.name.property e
  obtain ⟨v8,copy8,cv8⟩ := copy_run p8
  obtain ⟨o9,c9,run9,⟨n,rfl,g9,l9,fits⟩ | ⟨rfl,short⟩⟩ := number_read c8 g8 20#usize (by decide)
  swap
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,run3,run4,run5,run6,run7,copy7,run8,copy8,run9,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨rfl,fun r rest _ e => ?_⟩⟩
    simp only [rowBytes,List.append_assoc] at e
    rw [l1] at e; replace e := (peel32 e).2
    rw [l2] at e; replace e := (peel32 e).2
    rw [l3] at e; replace e := (peel32 e).2
    rw [l4] at e; replace e := (peel32 e).2
    rw [l5] at e; replace e := (peel64 e).2
    rw [l6] at e; replace e := (peel64 e).2
    rw [l7] at e; replace e := (peelBlob p7.property r.key.property e).2
    rw [l8] at e; replace e := (peelBlob p8.property r.name.property e).2
    have lt := short _ _ r.definitions.property e
    rw [List.length_append,flat_length,show (20#usize : Std.Usize).val = 20 from rfl] at lt
    omega
  have twenty : (20#usize : Std.Usize).val = 20 := rfl
  rw [twenty] at fits
  let r : Entry := { owner := core.num.U32.from_le_bytes a1, ordinal := core.num.U32.from_le_bytes a2, output := core.num.U32.from_le_bytes a3, alignment := core.num.U32.from_le_bytes a4, offset := core.num.U64.from_le_bytes a5, len := core.num.U64.from_le_bytes a6, key := v7, «name» := v8, definitions := alloc.vec.Vec.with_capacity Definition n }
  have empty : r.definitions.val = [] := rfl
  obtain ⟨c10,rows',o,ds,more,go,pre,len,g10,l10,is⟩ := definitions_run id rows few n.val r ⟨0#usize,n⟩ c9 g9 (by simp) (by omega) (by rw [empty]; simp only [List.length_nil]; scalar_tac)
  simp only [r] at go is
  rw [empty,List.nil_append] at pre
  have all : left c = rowBytes { r with definitions := ds } ++ left c10 := by
    simp only [rowBytes,List.append_assoc,r]
    rw [l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,cv7,cv8,pre,len]
  rcases is with ⟨valid,rfl,rv⟩ | ⟨bad,rfl⟩
  · exact ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,run3,run4,run5,run6,run7,copy7,run8,copy8,run9,go,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual]; rfl,.inl ⟨_,c10,rows',_,rfl,jv,lastv,valid,rv,g10,all⟩⟩
  · refine ⟨_,by simp only [decode_rows_loop0.body,nx,run1,run2,run3,run4,run5,run6,run7,copy7,run8,copy8,run9,go,lift,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual]; rfl,.inr ⟨rfl,fun q rest vq e => bad ?_⟩⟩
    rw [all] at e
    obtain ⟨same,_⟩ := row_peel e
    simp only [r] at same
    rw [same]; exact vq

theorem row_least (r : Entry) : 48 ≤ (rowBytes r).length := by
  simp only [rowBytes,List.length_append,le32_length,le64_length,blob,lengthBytes_length]; omega

theorem rows_least (l : List Entry) : 48 * l.length ≤ (l.flatMap rowBytes).length := by
  induction l with
  | nil => simp
  | cons r l ih => have := row_least r; rw [List.flatMap_cons,List.length_append,List.length_cons]; omega

theorem rows_peel : ∀ {a b : List Entry}, a.length = b.length → a.flatMap rowBytes = b.flatMap rowBytes → a = b := by
  intro a
  induction a with
  | nil => intro b len _; exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x a ih =>
    intro b len h
    cases b with
    | nil => simp at len
    | cons y b =>
      obtain ⟨rfl,tail⟩ := row_peel (by simpa only [List.flatMap_cons] using h)
      rw [ih (by simpa using len) tail]

private theorem done_run (c : Cursor) (good : Good c) : bald_cache_codec.Cursor.is_done c = ok (decide (left c = [])) := by
  unfold bald_cache_codec.Cursor.is_done bald_binary_read.Cursor.is_done
  have iff : c.position = Slice.len c.bytes ↔ left c = [] := by
    rw [← List.length_eq_zero_iff,left_length]
    have len : (Slice.len c.bytes).val = c.bytes.val.length := by simp
    constructor
    · intro e; rw [e,len]; omega
    · intro e; exact UScalar.eq_of_val_eq (by rw [len]; have : c.position.val ≤ c.bytes.val.length := good; omega)
  simp only [iff]

/-- A number of rows, and then the end of the bytes. -/
theorem rows_run (id : OrderedGroup) (n : Nat) : ∀ (iter : core.ops.range.Range Std.Usize) (c : Cursor) (rows : alloc.vec.Vec Entry), Good c → iter.end.val - iter.start.val = n →
    rows.val.length + n ≤ Std.Usize.max →
    ∃ o, decode_rows_loop0 iter id c rows = ok o ∧
      ((∃ rows' new, o = some rows' ∧ rows'.val = rows.val ++ new ∧ new.length = n ∧ (∀ r ∈ new, Valid id r) ∧ left c = new.flatMap rowBytes) ∨
        (o = none ∧ ∀ new : List Entry, new.length = n → (∀ r ∈ new, Valid id r) → left c ≠ new.flatMap rowBytes)) := by
  induction n with
  | zero =>
    intro iter c rows good size _
    obtain ⟨⟨_,_⟩,nx,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    refine ⟨if left c = [] then some rows else none,?_,?_⟩
    · unfold decode_rows_loop0
      rw [loop.eq_def]
      simp only [decode_rows_loop0.body,nx,done_run c good,core.bool.Bool.then_some,lift,uncurry,bind_ok,bind_tc_ok,decide_eq_true_eq]
    · by_cases e : left c = []
      · rw [ite_eq_left e]; exact .inl ⟨rows,[],rfl,by simp,rfl,by simp,by rw [e]; rfl⟩
      · rw [ite_eq_right e]; exact .inr ⟨rfl,fun new len _ h => e (by rw [h,List.eq_nil_of_length_eq_zero len]; rfl)⟩
  | succ n ih =>
    intro iter c rows good size fits
    obtain ⟨step,run,⟨iter',c',rows',r,rfl,at1,last,valid,rv,g',l'⟩ | ⟨rfl,no⟩⟩ := row_run id iter c good rows (by omega) (by omega)
    · obtain ⟨o,go,is⟩ := ih iter' c' rows' g' (by rw [last,at1]; omega) (by rw [rv]; simp only [List.length_append,List.length_singleton]; omega)
      refine ⟨o,?_,?_⟩
      · unfold decode_rows_loop0 at go ⊢
        rw [loop.eq_def]
        simp only [run,bind_ok]
        exact go
      · rcases is with ⟨rows2,new,rfl,nv,len,all,l2⟩ | ⟨rfl,no⟩
        · exact .inl ⟨rows2,r :: new,rfl,by rw [nv,rv,List.append_assoc]; rfl,by simp [len],by simpa using ⟨valid,all⟩,by rw [l',l2,List.flatMap_cons]⟩
        · refine .inr ⟨rfl,fun new len all e => ?_⟩
          cases new with
          | nil => simp at len
          | cons x new =>
            rw [l',List.flatMap_cons] at e
            exact no new (by simpa using len) (fun r m => all r (List.mem_cons_of_mem _ m)) (row_peel e).2
    · refine ⟨none,?_,.inr ⟨rfl,fun new len all e => ?_⟩⟩
      · unfold decode_rows_loop0
        rw [loop.eq_def]
        simp only [run,bind_ok]
      · cases new with
        | nil => simp at len
        | cons x new => exact no x _ (all x List.mem_cons_self) (by rw [e,List.flatMap_cons])

private theorem usize_max (n : Std.Usize) : n.val ≤ Std.Usize.max := by scalar_tac

/-- Any bytes: the reader accepts exactly the number and the bytes of valid rows, and then returns those rows. -/
theorem decode_exact (bytes : Slice Std.U8) (id : OrderedGroup) :
    ∃ o, decode_rows bytes id = ok o ∧
      ∀ rows : alloc.vec.Vec Entry, o = some rows ↔ (∀ r ∈ rows.val, Valid id r) ∧ bytes.val = lengthBytes rows.val.length ++ rows.val.flatMap rowBytes := by
  have good : Good ⟨bytes,0#usize⟩ := Nat.zero_le _
  have whole : left ⟨bytes,0#usize⟩ = bytes.val := rfl
  have wide : (48#usize : Std.Usize).val = 48 := rfl
  obtain ⟨o,c,run,⟨n,rfl,g,l,fits⟩ | ⟨rfl,short⟩⟩ := number_read ⟨bytes,0#usize⟩ good 48#usize (by decide)
  · rw [whole] at l
    obtain ⟨o,go,is⟩ := rows_run id n.val ⟨0#usize,n⟩ c (alloc.vec.Vec.new Entry) g (by simp) (by change 0 + _ ≤ _; scalar_tac)
    refine ⟨o,?_,fun rows => ?_⟩
    · simp only [decode_rows,bald_cache_codec.Cursor.new,bald_binary_read.Cursor.new,bind_ok,bind_tc_ok,uncurry,run,core.option.Try.branch,go]
    · rcases is with ⟨rows',new,rfl,nv,len,all,l2⟩ | ⟨rfl,no⟩
      · have nv : rows'.val = new := by rw [nv]; rfl
        constructor
        · intro e
          obtain rfl := Option.some.inj e
          exact ⟨by rw [nv]; exact all,by rw [nv,l,len,l2]⟩
        · rintro ⟨_,e⟩
          rw [l] at e
          obtain ⟨len',e⟩ := peelLength (usize_max n) rows.property e
          exact congrArg some (alloc.vec.Vec.ext _ _ (by rw [nv]; exact rows_peel (by omega) (by rw [← l2,e])))
      · refine ⟨fun e => (by cases e),?_⟩
        rintro ⟨all,e⟩
        rw [l] at e
        obtain ⟨len',e⟩ := peelLength (usize_max n) rows.property e
        exact (no _ len'.symm all e).elim
  · refine ⟨none,?_,fun rows => ⟨fun e => (by cases e),?_⟩⟩
    · simp only [decode_rows,bald_cache_codec.Cursor.new,bald_binary_read.Cursor.new,bind_ok,bind_tc_ok,uncurry,run,core.option.Try.branch,core.option.FromResidual.from_residual]
    · rintro ⟨_,e⟩
      have lt := short _ _ rows.property e
      have := rows_least rows.val
      rw [wide] at lt
      omega

#print axioms finish_run
#print axioms rows_run
#print axioms decode_exact
end OrderedDecode
