import Straight
import LeFields
import ElfIncrRoute

/-! Deferred edits of RELA records rebuild the new records, for any number of them. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_incr_route
namespace ScalarEdits

set_option linter.unusedSimpArgs false

abbrev Record := Std.Array Std.U8 24#usize

/-- The type, symbol and both halves of the addend. -/
def word (r : List Std.U8) (i : Nat) : List Std.U8 := (r.drop (8 + 4 * i)).take 4

def kind (r : Record) : Nat := Stub.unsigned (word r.val 0)

def mask (old new : List Std.U8) : Nat :=
  (if word new 0 = word old 0 then 0 else 1) + (if word new 1 = word old 1 then 0 else 2) +
  (if word new 2 = word old 2 then 0 else 4) + (if word new 3 = word old 3 then 0 else 8)

/-- An edit: which record, its new words and which of them differ. -/
structure Edit where
  ordinal : Nat
  words : List (List Std.U8)
  mask : Nat

def view (c : ScalarChange) : Edit := ⟨c.ordinal.val,c.words.val.map fun w => (core.num.U32.to_le_bytes w).val,c.mask.val⟩

def edit (k : Nat) (old new : Record) : Edit := ⟨k,(List.range 4).map (word new.val),mask old.val new.val⟩

def Known (k : Nat) : Prop := k ∈ [0,1,2,4,10,11,24]

/-- A PC32 field may become a PLT32 field and back. Every other type must stay, and NONE has no field. -/
def Field (a b : Nat) : Prop := (a ∈ [2,4] ∧ b ∈ [2,4]) ∨ (a ∈ [1,10,11,24] ∧ b = a)

instance (k : Nat) : Decidable (Known k) := inferInstanceAs (Decidable (_ ∈ _))
instance (a b : Nat) : Decidable (Field a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- Whether the record can be kept or edited. -/
def Fine (old new : Record) : Prop :=
  Known (kind old) ∧ (old = new ∨ old.val.take 8 = new.val.take 8 ∧ Field (kind old) (kind new))

instance (old new : Record) : Decidable (Fine old new) := inferInstanceAs (Decidable (_ ∧ _))

/-- The edits of the records from the `k`th, unless one cannot be edited or its number does not fit. -/
def edits (k : Nat) : List (Record × Record) → Option (List Edit)
  | [] => some []
  | (old,new) :: rows =>
    if ¬ Fine old new then none
    else if old = new then edits (k + 1) rows
    else if 2 ^ 32 ≤ k then none
    else (edits (k + 1) rows).map (edit k old new :: ·)

/-- Write the marked words into a record. -/
def Edit.replay (e : Edit) (old : List Std.U8) : List Std.U8 :=
  old.take 8 ++ (List.range 4).flatMap fun i => if e.mask.testBit i then e.words[i]?.getD [] else word old i

theorem pieces (r : List Std.U8) (h : r.length = 24) : r.take 8 ++ (word r 0 ++ (word r 1 ++ (word r 2 ++ word r 3))) = r := by
  have step (n : Nat) : (r.drop n).take 4 ++ r.drop (n + 4) = r.drop n := by rw [← List.drop_drop,List.take_append_drop]
  have last : word r 3 = r.drop 20 := by rw [word,List.take_of_length_le (by simp; omega)]
  rw [last]
  change _ ++ ((r.drop 8).take 4 ++ ((r.drop 12).take 4 ++ ((r.drop 16).take 4 ++ r.drop (16 + 4)))) = r
  rw [step 16,step 12,step 8,List.take_append_drop]

/-- An edit turns the old record into the new one. -/
theorem replay_edit (k : Nat) (old new : Record) (fine : Fine old new) (differ : old ≠ new) :
    (edit k old new).replay old.val = new.val := by
  have front : old.val.take 8 = new.val.take 8 := (fine.2.resolve_left differ).1
  rw [Edit.replay,front]
  conv_rhs => rw [← pieces new.val new.property]
  congr 1
  simp only [edit,mask]
  by_cases h0 : word new.val 0 = word old.val 0 <;> by_cases h1 : word new.val 1 = word old.val 1 <;>
    by_cases h2 : word new.val 2 = word old.val 2 <;> by_cases h3 : word new.val 3 = word old.val 3 <;>
    simp [h0,h1,h2,h3,List.range_succ,Nat.testBit]

theorem ordinals (k : Nat) (rows : List (Record × Record)) (es : List Edit) (h : edits k rows = some es) : ∀ e ∈ es, k ≤ e.ordinal := by
  induction rows generalizing k es with
  | nil => cases h; simp
  | cons row rows ih =>
    obtain ⟨old,new⟩ := row
    rw [edits] at h
    split at h
    · cases h
    split at h
    · exact fun e m => Nat.le_of_succ_le (ih _ _ h e m)
    split at h
    · cases h
    · obtain ⟨tail,run,rfl⟩ := Option.map_eq_some_iff.mp h
      intro e m
      rcases List.mem_cons.mp m with rfl | m
      · exact Nat.le_refl k
      · exact Nat.le_of_succ_le (ih _ _ run e m)

/-- Replaying each edit at its own number gives every new record, and the others are already equal. -/
theorem replay_all (k : Nat) (rows : List (Record × Record)) (es : List Edit) (h : edits k rows = some es)
    (j : Nat) (old new : Record) (at_ : rows[j]? = some (old,new)) :
    (match es.find? (·.ordinal == k + j) with | none => old.val | some e => e.replay old.val) = new.val := by
  induction rows generalizing k es j with
  | nil => simp at at_
  | cons row rows ih =>
    obtain ⟨a,b⟩ := row
    have shift : k + (j - 1 + 1) = k + 1 + (j - 1) := by omega
    rw [edits] at h
    split at h
    · cases h
    rename_i fine
    have fine := Classical.not_not.mp fine
    split at h
    · rename_i same
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at at_
        have none_ : es.find? (·.ordinal == k + 0) = none := List.find?_eq_none.mpr fun e m => by
          have := ordinals _ _ _ h e m
          simp; omega
        rw [none_,← at_.1,← at_.2,same]
      | succ j =>
        have := ih (k + 1) es h j (by simpa using at_)
        rwa [show k + 1 + j = k + (j + 1) by omega] at this
    split at h
    · cases h
    rename_i differ _
    obtain ⟨tail,run,rfl⟩ := Option.map_eq_some_iff.mp h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at at_
      rw [List.find?_cons_of_pos (by simp [edit]),← at_.1,← at_.2]
      exact replay_edit k a b fine differ
    | succ j =>
      have := ih (k + 1) tail run j (by simpa using at_)
      rw [List.find?_cons_of_neg (by simp [edit])]
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

/-! ## The code -/

private theorem same_bytes {a b : List Std.U8} : a.map UScalar.val = b.map UScalar.val ↔ a = b :=
  (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

theorem slices_ne (a b : Slice Std.U8) :
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (decide (a.val ≠ b.val)) := by
  have eq : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
    rw [core.slice.cmp.PartialEqSlice.eq_u8,beq_eq_decide,decide_eq_decide.mpr same_bytes]
  simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,eq,bind_ok,bind_tc_ok,decide_not,Bool.decide_eq_true]

theorem array_slice_ne {n : Std.Usize} (a : Std.Array Std.U8 n) (b : Slice Std.U8) (len : a.val.length = b.val.length) :
    core.array.equality.ArraySlice.ne core.cmp.PartialEqU8 a b = ok (decide (a.val ≠ b.val)) := by
  have eq := core.slice.cmp.PartialEqSlice.eq_u8 a.to_slice b
  rw [core.slice.cmp.PartialEqSlice.eq,ite_eq_left (by simpa [Slice.length] using len)] at eq
  have eq : core.array.equality.ArraySlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
    rw [core.array.equality.ArraySlice.eq,ite_eq_left len]
    rw [Array.val_to_slice,beq_eq_decide,decide_eq_decide.mpr same_bytes] at eq
    refine Eq.trans ?_ eq
    congr 1
    funext x
    simp [liftFun2,core.cmp.impls.PartialEqU8.ne,core.cmp.impls.PartialEqU8.eq,bne]
    exact UScalar.eq_equiv _ _
  simp only [core.array.equality.ArraySlice.ne,eq,bind_ok,bind_tc_ok,decide_not]

theorem records_eq (a b : Record) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have eq := core.slice.cmp.PartialEqSlice.eq_u8 a.to_slice b.to_slice
  simp only [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,Array.val_to_slice,Array.length_to_slice,ite_true] at eq ⊢
  rw [ite_eq_left (show a.length = b.length from a.property.trans b.property.symm)]
  refine eq.trans ?_
  rw [beq_eq_decide,decide_eq_decide.mpr (same_bytes.trans (Array.eq_iff _ _).symm)]

theorem front (r : Record) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) r ⟨8#usize⟩ = ok s ∧
      s.val = r.val.take 8 := by
  have len : r.val.length = 24 := r.property
  refine ⟨Slice.from (r.val.take 8) (by simp; scalar_tac),?_,Slice.from_val _ _⟩
  simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,Array.val_to_slice]
  exact ite_eq_left (show 8 ≤ r.to_slice.val.length by rw [Array.val_to_slice]; omega)

theorem known_exact (v : Std.U32) : (match v with
      | 0#uscalar => ok true
      | 1#uscalar => ok true
      | 10#uscalar => ok true
      | 11#uscalar => ok true
      | 2#uscalar => ok true
      | 4#uscalar => ok true
      | 24#uscalar => ok true
      | _ => ok false) = ok (decide (Known v.val)) := by
  split <;> first
    | rfl
    | (rename_i h0 h1 h10 h11 h2 h4 h24
       refine congrArg ok (decide_eq_false ?_).symm
       intro k
       simp only [Known,List.mem_cons,List.not_mem_nil,or_false] at k
       rcases k with k | k | k | k | k | k | k
       · exact h0 (UScalar.eq_of_val_eq k)
       · exact h1 (UScalar.eq_of_val_eq k)
       · exact h2 (UScalar.eq_of_val_eq k)
       · exact h4 (UScalar.eq_of_val_eq k)
       · exact h10 (UScalar.eq_of_val_eq k)
       · exact h11 (UScalar.eq_of_val_eq k)
       · exact h24 (UScalar.eq_of_val_eq k))

theorem part (r : Record) (a b : Std.Usize) (i : Nat) (h : i < 4) (ha : a.val = 8 + 4 * i) (hb : b.val = 12 + 4 * i) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) r ⟨a,b⟩ = ok s ∧
      s.val = word r.val i := by
  have len : r.val.length = 24 := r.property
  refine ⟨Slice.from (r.val.slice a.val b.val) (by simp [List.slice]; scalar_tac),?_,?_⟩
  · have fits : a.val ≤ b.val ∧ b.val ≤ r.val.length := by omega
    simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,Array.val_to_slice]
    exact ite_eq_left ⟨show a.val ≤ b.val from fits.1,by simpa using fits.2⟩
  · rw [Slice.from_val,List.slice,ha,hb,word]
    congr 1; omega

theorem from_ (s : Slice Std.U8) (h : s.val.length = 4) : ∃ a : Std.Array Std.U8 4#usize,
    core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s = ok (.Ok a) ∧ a.val = s.val := by
  have h' : s.length = 4#usize := by simp [Slice.length,h]
  refine ⟨.from s.val (by simp [h]),?_,by simp⟩
  unfold core.array.TryFromArrayCopySlice.try_from
  exact dite_eq_left h'

theorem unsigned_inj (a b : List Std.U8) (len : a.length = b.length) (h : Stub.unsigned a = Stub.unsigned b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x a ih =>
    cases b with
    | nil => cases len
    | cons y b =>
      have hx : x.val < 256 := x.bv.isLt
      have hy : y.val < 256 := y.bv.isLt
      simp only [Stub.unsigned] at h
      rw [UScalar.eq_of_val_eq (show x.val = y.val by omega),ih b (by simpa using len) (by omega)]

theorem back (a : Std.Array Std.U8 4#usize) : (core.num.U32.to_le_bytes (core.num.U32.from_le_bytes a)).val = a.val := by
  have e : ∀ b : BitVec 8, (UScalar.mk (ty := .U8) b).val = b.toNat := fun _ => rfl
  have len : (core.num.U32.to_le_bytes (core.num.U32.from_le_bytes a)).val.length = a.val.length := by simp
  exact unsigned_inj _ _ len (by rw [LeFields.value32,Stub.word32])

theorem word_length (r : Record) (i : Nat) (h : i < 4) : (word r.val i).length = 4 := by
  have : r.val.length = 24 := r.property
  rw [word,List.length_take,List.length_drop]; omega

/-- Reading the type. -/
theorem kind_read (r : Record) : ∃ v, scalar_changes.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU824U32.call () r = ok v ∧ v.val = kind r := by
  obtain ⟨s,cut,is⟩ := part r 8#usize 12#usize 0 (by decide) rfl rfl
  obtain ⟨a,try_,ia⟩ := from_ s (by rw [is]; exact word_length r 0 (by decide))
  refine ⟨core.num.U32.from_le_bytes a,?_,by rw [Stub.word32,ia,is]; rfl⟩
  simp only [scalar_changes.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU824U32.call,cut,try_,core.result.Result.expect,bind_ok,bind_tc_ok]

theorem word_read (r : Record) (i : Std.Usize) (h : i.val < 4) :
    ∃ v, scalar_changes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut r i = ok (v,r) ∧ (core.num.U32.to_le_bytes v).val = word r.val i.val := by
  have big : 32 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨m,mul,wmul,im⟩ := Straight.timesSize i 4#usize (by change i.val * 4 ≤ _; scalar_tac)
  have im : m.val = i.val * 4 := im
  obtain ⟨a,add,wadd,ia⟩ := Straight.plusSize 8#usize m (by change 8 + m.val ≤ _; scalar_tac)
  obtain ⟨b,bdd,wbdd,ib⟩ := Straight.plusSize 12#usize m (by change 12 + m.val ≤ _; scalar_tac)
  obtain ⟨s,cut,is⟩ := part r a b i.val h (by rw [ia]; change 8 + m.val = _; omega) (by rw [ib]; change 12 + m.val = _; omega)
  obtain ⟨x,try_,ix⟩ := from_ s (by rw [is]; exact word_length r _ h)
  refine ⟨core.num.U32.from_le_bytes x,?_,by rw [back,ix,is]⟩
  simp only [scalar_changes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut,lift,mul,wmul,add,wadd,bdd,wbdd,cut,try_,
    core.result.Result.expect,bind_ok,bind_tc_ok]

/-- The four words. -/
theorem words_read (r : Record) : ∃ ws : Std.Array Std.U32 4#usize, core.array.from_fn 4#usize scalar_changes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32 r = ok ws ∧
    ws.val.map (fun w => (core.num.U32.to_le_bytes w).val) = (List.range 4).map (word r.val) := by
  obtain ⟨ws,run,all⟩ := Straight.result (core.array.from_fn.spec 4#usize
    scalar_changes.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32 r (fun _ g => g = r)
    (fun i v => (core.num.U32.to_le_bytes v).val = word r.val i) rfl (by
      rintro i g h rfl
      obtain ⟨v,read,is⟩ := word_read g i h
      simp only [read,WP.spec_ok,WP.uncurry']
      exact ⟨is,trivial⟩))
  have len : ws.val.length = 4 := ws.property
  refine ⟨ws,run,List.ext_getElem (by simp [len]) fun i h _ => ?_⟩
  rw [List.getElem_map,all i (by simpa using h),List.getElem_map,List.getElem_range]

theorem same_exact (a b : Std.U32) : same_field a b = ok (decide (Field a.val b.val)) := by
  have num (x n : Std.U32) : x = n ↔ x.val = n.val := UScalar.eq_equiv x n
  have pc (x : Std.U32) : (match x with
      | 2#uscalar => ok true
      | 4#uscalar => ok true
      | _ => ok false) = ok (decide (x.val ∈ [2,4])) := by
    split <;> first
      | rfl
      | (rename_i h2 h4
         exact congrArg ok (decide_eq_false (by simpa using ⟨fun h => h2 ((num _ _).mpr h),fun h => h4 ((num _ _).mpr h)⟩)).symm)
  unfold same_field
  split
  · exact (pc b).trans (congrArg ok (decide_eq_decide.mpr (show b.val ∈ [2,4] ↔ Field 2 b.val by simp [Field])))
  · exact (pc b).trans (congrArg ok (decide_eq_decide.mpr (show b.val ∈ [2,4] ↔ Field 4 b.val by simp [Field])))
  · exact congrArg ok (decide_eq_decide.mpr ((num _ _).trans (show b.val = 1 ↔ Field 1 b.val by simp [Field])))
  · exact congrArg ok (decide_eq_decide.mpr ((num _ _).trans (show b.val = 10 ↔ Field 10 b.val by simp [Field])))
  · exact congrArg ok (decide_eq_decide.mpr ((num _ _).trans (show b.val = 11 ↔ Field 11 b.val by simp [Field])))
  · exact congrArg ok (decide_eq_decide.mpr ((num _ _).trans (show b.val = 24 ↔ Field 24 b.val by simp [Field])))
  · rename_i h2 h4 h1 h10 h11 h24
    refine congrArg ok (decide_eq_false ?_).symm
    have n1 := mt (num a 1#u32).mpr h1; have n2 := mt (num a 2#u32).mpr h2; have n4 := mt (num a 4#u32).mpr h4
    have n10 := mt (num a 10#u32).mpr h10; have n11 := mt (num a 11#u32).mpr h11; have n24 := mt (num a 24#u32).mpr h24
    simp only [Field,List.mem_cons,List.not_mem_nil,or_false]
    change ¬ a.val = 1 at n1; change ¬ a.val = 2 at n2; change ¬ a.val = 4 at n4
    change ¬ a.val = 10 at n10; change ¬ a.val = 11 at n11; change ¬ a.val = 24 at n24
    omega

theorem marks (old new : Record) (ws : Std.Array Std.U32 4#usize)
    (hw : ws.val.map (fun w => (core.num.U32.to_le_bytes w).val) = (List.range 4).map (word new.val)) :
    ∃ m, scalar_changes_loop0_loop0 ⟨⟨ws.to_slice,0⟩,0#usize⟩ old 0#u8 = ok m ∧ m.val = mask old.val new.val := by
  obtain ⟨w0,w1,w2,w3,is⟩ : ∃ a b c d, ws.val = [a,b,c,d] := by
    have : ws.val.length = 4 := ws.property
    match h : ws.val, this with
    | [a,b,c,d], _ => exact ⟨a,b,c,d,rfl⟩
  have big : 32 ≤ Std.Usize.max := by scalar_tac
  have one (i : Std.Usize) (m : Std.U8) (h : i.val < 4) (w : Std.U32) (atw : ws.val[i.val]? = some w) (hword : (core.num.U32.to_le_bytes w).val = word new.val i.val) :
      ∃ (j : Std.Usize) (m' : Std.U8), j.val = i.val + 1 ∧ m'.val = m.val ||| (if word new.val i.val = word old.val i.val then 0 else 2 ^ i.val) ∧
        scalar_changes_loop0_loop0.body old ⟨⟨ws.to_slice,i.val⟩,i⟩ m = ok (cont (⟨⟨ws.to_slice,j.val⟩,j⟩,m')) := by
    obtain ⟨p,mul,wmul,ip⟩ := Straight.timesSize i 4#usize (by change i.val * 4 ≤ _; omega)
    have ip : p.val = i.val * 4 := ip
    obtain ⟨a,add,wadd,ia⟩ := Straight.plusSize 8#usize p (by change 8 + p.val ≤ _; omega)
    obtain ⟨b,bdd,wbdd,ib⟩ := Straight.plusSize 12#usize p (by change 12 + p.val ≤ _; omega)
    obtain ⟨j,inc,_,ij⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
    obtain ⟨s,cut,is⟩ := part old a b i.val h (by rw [ia]; change 8 + p.val = _; omega) (by rw [ib]; change 12 + p.val = _; omega)
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U32) ⟨⟨ws.to_slice,i.val⟩,i⟩ =
        ok (some (i,w),⟨⟨ws.to_slice,j.val⟩,j⟩) := by
      have in_ : i.val < ws.to_slice.val.length := by rw [Array.val_to_slice]; exact (List.getElem?_eq_some_iff.mp atw).1
      have at_ : ws.to_slice.val[i.val]'in_ = w := by
        simp only [Array.val_to_slice]; exact (List.getElem?_eq_some_iff.mp atw).2
      have inner : core.slice.iter.IteratorSliceIter.next ⟨ws.to_slice,i.val⟩ = ok (some w,⟨ws.to_slice,j.val⟩) := by
        rw [ij,← at_]; exact dite_eq_left in_
      simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,inner,inc,uncurry,bind_ok,bind_tc_ok]
    have ne : core.array.equality.ArraySlice.ne core.cmp.PartialEqU8 (core.num.U32.to_le_bytes w) s = ok (decide (word new.val i.val ≠ word old.val i.val)) := by
      rw [array_slice_ne _ _ (by rw [hword,is,word_length new _ h,word_length old _ h]),hword,is]
    obtain ⟨bit,shl,wshl,ibit⟩ : ∃ bit : Std.U8, 1#u8 <<< i = ok bit ∧ Std.U8.wrapping_shl 1#u8 (UScalar.cast .U32 i) = bit ∧ bit.val = 2 ^ i.val := by
      have cast : (UScalar.cast .U32 i : Std.U32).val = i.val := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 i (by simp; omega)
      refine ⟨⟨1#8 <<< i.val⟩,?_,?_,?_⟩
      · change UScalar.shiftLeft 1#u8 i.val = _
        exact ite_eq_left (show i.val < 8 by omega)
      · refine (UScalar.eq_equiv_bv_eq _ _).mpr ?_
        change (1#8).shiftLeft ((UScalar.cast .U32 i : Std.U32).val % 8) = _
        rw [cast,Nat.mod_eq_of_lt (show i.val < 8 by omega)]; rfl
      · have all : ∀ n < 4, (1#8 <<< n).toNat = 2 ^ n := by decide
        exact all _ h
    simp only [scalar_changes_loop0_loop0.body,uncurry,next,lift,mul,wmul,add,wadd,bdd,wbdd,cut,ne,shl,wshl,bind_ok,bind_tc_ok]
    by_cases same : word new.val i.val = word old.val i.val
    · exact ⟨j,m,ij,by simp [same],by simp [same]⟩
    · exact ⟨j,m ||| bit,ij,by simp [same,ibit],by simp [same]⟩
  have at_ (i : Nat) (h : i < 4) (w : Std.U32) (hw' : ws.val[i]? = some w) : (core.num.U32.to_le_bytes w).val = word new.val i := by
    have := congrArg (·[i]?) hw
    simp only [List.getElem?_map,hw',Option.map_some,List.getElem?_range h] at this
    exact Option.some.inj this
  obtain ⟨j1,m1,i1,v1,r1⟩ := one 0#usize 0#u8 (by decide) w0 (by rw [is]; rfl) (at_ 0 (by decide) w0 (by rw [is]; rfl))
  have i1 : j1.val = 1 := i1
  obtain ⟨j2,m2,i2,v2,r2⟩ := one j1 m1 (by omega) w1 (by rw [is,i1]; rfl) (by rw [i1]; exact at_ 1 (by decide) w1 (by rw [is]; rfl))
  obtain ⟨j3,m3,i3,v3,r3⟩ := one j2 m2 (by omega) w2 (by rw [is,i2,i1]; rfl) (by rw [i2,i1]; exact at_ 2 (by decide) w2 (by rw [is]; rfl))
  obtain ⟨j4,m4,i4,v4,r4⟩ := one j3 m3 (by omega) w3 (by rw [is,i3,i2,i1]; rfl) (by rw [i3,i2,i1]; exact at_ 3 (by decide) w3 (by rw [is]; rfl))
  have stop : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U32) ⟨⟨ws.to_slice,j4.val⟩,j4⟩ =
      ok (none,⟨⟨ws.to_slice,j4.val⟩,j4⟩) := by
    have out : ¬ j4.val < ws.to_slice.val.length := by rw [Array.val_to_slice,is]; change ¬ j4.val < 4; omega
    have inner : core.slice.iter.IteratorSliceIter.next ⟨ws.to_slice,j4.val⟩ = ok (none,⟨ws.to_slice,j4.val⟩) := dite_eq_right out
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,inner,uncurry,bind_ok,bind_tc_ok]
  have last : scalar_changes_loop0_loop0.body old ⟨⟨ws.to_slice,j4.val⟩,j4⟩ m4 = ok (done m4) := by
    simp only [scalar_changes_loop0_loop0.body,stop,uncurry,bind_ok,bind_tc_ok]
  refine ⟨m4,?_,?_⟩
  · have r1 : scalar_changes_loop0_loop0.body old ⟨⟨ws.to_slice,0⟩,0#usize⟩ 0#u8 = _ := r1
    rw [scalar_changes_loop0_loop0,loop.eq_1]; simp only [r1,bind_ok,bind_tc_ok]
    rw [loop.eq_1]; simp only [r2,bind_ok,bind_tc_ok]
    rw [loop.eq_1]; simp only [r3,bind_ok,bind_tc_ok]
    rw [loop.eq_1]; simp only [r4,bind_ok,bind_tc_ok]
    rw [loop.eq_1]; simp only [last,bind_ok,bind_tc_ok]
  · rw [v4,v3,v2,v1,i3,i2,i1]
    simp only [mask]
    clear * -
    change (((0 ||| (if word new.val 0 = word old.val 0 then 0 else 1)) ||| (if word new.val 1 = word old.val 1 then 0 else 2)) |||
      (if word new.val 2 = word old.val 2 then 0 else 4)) ||| (if word new.val 3 = word old.val 3 then 0 else 8) = _
    split <;> split <;> split <;> split <;> rfl


abbrev Rows := core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip (core.slice.iter.Iter Record) (core.slice.iter.Iter Record))

def at_ (olds news : Slice Record) (k : Std.Usize) : Rows := ⟨⟨⟨olds,k.val⟩,⟨news,k.val⟩⟩,k⟩

abbrev rowNext := core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
  (core.iter.traits.iterator.IteratorSliceIter Record) (core.iter.traits.iterator.IteratorSliceIter Record))

theorem next_row (olds news : Slice Record) (k : Std.Usize) (ho : k.val < olds.val.length) (hn : k.val < news.val.length) :
    ∃ j, j.val = k.val + 1 ∧ rowNext (at_ olds news k) = ok (some (k,(olds.val[k.val],news.val[k.val])),at_ olds news j) := by
  have cap := olds.property
  obtain ⟨j,inc,_,ij⟩ := Straight.plusSize k 1#usize (by change k.val + 1 ≤ _; scalar_tac)
  have ij : j.val = k.val + 1 := ij
  have a : core.slice.iter.IteratorSliceIter.next ⟨olds,k.val⟩ = ok (some olds.val[k.val],⟨olds,j.val⟩) := by rw [ij]; exact dite_eq_left ho
  have b : core.slice.iter.IteratorSliceIter.next ⟨news,k.val⟩ = ok (some news.val[k.val],⟨news,j.val⟩) := by rw [ij]; exact dite_eq_left hn
  refine ⟨j,ij,?_⟩
  simp only [rowNext,at_,core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    a,b,inc,uncurry,bind_ok,bind_tc_ok]

theorem next_end (olds news : Slice Record) (k : Std.Usize) (ho : ¬ k.val < olds.val.length) :
    rowNext (at_ olds news k) = ok (none,at_ olds news k) := by
  have a : core.slice.iter.IteratorSliceIter.next ⟨olds,k.val⟩ = ok (none,⟨olds,k.val⟩) := dite_eq_right ho
  simp only [rowNext,at_,core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    a,uncurry,bind_ok,bind_tc_ok]

/-- One record. -/
theorem row_step (olds news : Slice Record) (k : Std.Usize) (c : alloc.vec.Vec ScalarChange) (ho : k.val < olds.val.length)
    (hn : k.val < news.val.length) (room : c.val.length ≤ k.val) :
    ∃ j, j.val = k.val + 1 ∧
      if ¬ Fine olds.val[k.val] news.val[k.val] then scalar_changes_loop0.body (at_ olds news k) c = ok (done none)
      else if olds.val[k.val] = news.val[k.val] then scalar_changes_loop0.body (at_ olds news k) c = ok (cont (at_ olds news j,c))
      else if 2 ^ 32 ≤ k.val then scalar_changes_loop0.body (at_ olds news k) c = ok (done none)
      else ∃ c' : alloc.vec.Vec ScalarChange, c'.val.length = c.val.length + 1 ∧
        c'.val.map view = c.val.map view ++ [edit k.val olds.val[k.val] news.val[k.val]] ∧
        scalar_changes_loop0.body (at_ olds news k) c = ok (cont (at_ olds news j,c')) := by
  obtain ⟨j,ij,next⟩ := next_row olds news k ho hn
  refine ⟨j,ij,?_⟩
  generalize olds.val[k.val] = old at next ⊢
  generalize news.val[k.val] = new at next ⊢
  obtain ⟨t,read,it⟩ := kind_read old
  obtain ⟨u,read',iu⟩ := kind_read new
  obtain ⟨s,cut,is⟩ := front old
  obtain ⟨s',cut',is'⟩ := front new
  obtain ⟨ws,words,iw⟩ := words_read new
  obtain ⟨m,marked,im⟩ := marks old new ws iw
  have known := known_exact t
  rw [it] at known
  by_cases k1 : Known (kind old)
  swap
  · have bad : ¬ Fine old new := fun f => k1 f.1
    rw [ite_eq_left bad,scalar_changes_loop0.body]
    simp only [next,uncurry,read,bind_ok,bind_tc_ok]
    refine (Straight.pass known _).trans ?_
    simp only [k1,decide_false,Bool.false_eq_true,ite_false]
  by_cases same : old = new
  · have fine : Fine old new := ⟨k1,.inl same⟩
    rw [ite_eq_right (not_not.mpr fine),ite_eq_left same,scalar_changes_loop0.body]
    simp only [next,uncurry,read,bind_ok,bind_tc_ok]
    refine (Straight.pass known _).trans ?_
    simp only [k1,decide_true,ite_true,records_eq,bind_ok,bind_tc_ok]
    rw [ite_eq_left (decide_eq_true same)]
  by_cases p : old.val.take 8 = new.val.take 8
  swap
  · have bad : ¬ Fine old new := fun f => p (f.2.resolve_left same).1
    rw [ite_eq_left bad,scalar_changes_loop0.body]
    simp only [next,uncurry,read,bind_ok,bind_tc_ok]
    refine (Straight.pass known _).trans ?_
    simp only [k1,records_eq,cut,cut',slices_ne,is,is',same,p,ne_eq,not_false_iff,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,
      bind_ok,bind_tc_ok]
  by_cases f : Field (kind old) (kind new)
  swap
  · have bad : ¬ Fine old new := fun x => f (x.2.resolve_left same).2
    rw [ite_eq_left bad,scalar_changes_loop0.body]
    simp only [next,uncurry,read,bind_ok,bind_tc_ok]
    refine (Straight.pass known _).trans ?_
    simp only [k1,records_eq,cut,cut',slices_ne,is,is',same,p,ne_eq,not_true,read',same_exact,it,iu,f,decide_true,decide_false,
      Bool.false_eq_true,ite_true,ite_false,bind_ok,bind_tc_ok]
  have fine : Fine old new := ⟨k1,.inr ⟨p,f⟩⟩
  have start : core.slice.Slice.iter ws.to_slice = ok ⟨ws.to_slice,0⟩ := rfl
  have pass : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Std.U32) ⟨ws.to_slice,0⟩ =
      ok ⟨⟨ws.to_slice,0⟩,0#usize⟩ := rfl
  rw [ite_eq_right (not_not.mpr fine),ite_eq_right same]
  by_cases big : 2 ^ 32 ≤ k.val
  · rw [ite_eq_left big,scalar_changes_loop0.body]
    have wide : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from k = ok (.Err ()) := by
      have large : ¬ k.val ≤ UScalar.max .U32 := by scalar_tac
      rw [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar,ite_eq_right large]
    simp only [next,uncurry,read,bind_ok,bind_tc_ok]
    refine (Straight.pass known _).trans ?_
    simp only [k1,records_eq,cut,cut',slices_ne,is,is',same,p,ne_eq,not_true,read',same_exact,it,iu,f,decide_true,decide_false,
      Bool.false_eq_true,ite_true,ite_false,words,lift,start,pass,marked,wide,core.result.Result.ok,core.option.Try.branch,
      core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
  · rw [ite_eq_right big]
    obtain ⟨n,narrow,isn⟩ : ∃ n, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from k = ok (.Ok n) ∧ n.val = k.val := by
      have small : k.val ≤ UScalar.max .U32 := by scalar_tac
      refine ⟨UScalar.cast .U32 k,?_,?_⟩
      · rw [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar,ite_eq_left small]
      · rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using big)
    have cap := olds.property
    obtain ⟨c',push,ic⟩ := Straight.result (alloc.vec.Vec.push_spec c ⟨n,ws,m⟩ (by scalar_tac))
    refine ⟨c',by rw [ic]; simp,by rw [ic]; simp [view,edit,isn,iw,im],?_⟩
    rw [scalar_changes_loop0.body]
    simp only [next,uncurry,read,bind_ok,bind_tc_ok]
    refine (Straight.pass known _).trans ?_
    simp only [k1,records_eq,cut,cut',slices_ne,is,is',same,p,ne_eq,not_true,read',same_exact,it,iu,f,decide_true,decide_false,
      Bool.false_eq_true,ite_true,ite_false,words,lift,start,pass,marked,narrow,core.result.Result.ok,core.option.Try.branch,push,bind_ok,bind_tc_ok]

/-- What the loop returns: the edits so far with those of the remaining records, or nothing. -/
def answer (before : List Edit) : Option (List Edit) → Option (List Edit)
  | none => none
  | some es => if before ++ es = [] then none else some (before ++ es)

theorem rows_loop (olds news : Slice Record) (same : olds.val.length = news.val.length) (k : Std.Usize) (c : alloc.vec.Vec ScalarChange)
    (room : c.val.length ≤ k.val) (upto : k.val ≤ olds.val.length) :
    ∃ r, scalar_changes_loop0 (at_ olds news k) c = ok r ∧
      r.map (·.val.map view) = answer (c.val.map view) (edits k.val ((olds.val.zip news.val).drop k.val)) := by
  generalize left : olds.val.length - k.val = n
  induction n generalizing k c with
  | zero =>
    have out : ¬ k.val < olds.val.length := by omega
    have none_ : (olds.val.zip news.val).drop k.val = [] := List.drop_eq_nil_of_le (by simp; omega)
    have last := next_end olds news k out
    refine ⟨if c.val = [] then none else some c,?_,?_⟩
    · have empty : alloc.vec.Vec.is_empty c = ok (decide (c.val = [])) := by
        exact congrArg ok (decide_eq_decide.mpr List.length_eq_zero_iff)
      rw [scalar_changes_loop0,loop.eq_1]
      simp only [scalar_changes_loop0.body,last,uncurry,empty,bind_ok,bind_tc_ok]
      by_cases e : c.val = [] <;> simp [e,core.bool.Bool.then_some]
    · rw [none_]
      by_cases e : c.val = [] <;> simp [e,edits,answer]
  | succ n ih =>
    have ho : k.val < olds.val.length := by omega
    have hn : k.val < news.val.length := by omega
    have rows : (olds.val.zip news.val).drop k.val = (olds.val[k.val],news.val[k.val]) :: (olds.val.zip news.val).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega),List.getElem_zip]
    obtain ⟨j,ij,step⟩ := row_step olds news k c ho hn room
    rw [rows,edits]
    by_cases fine : Fine olds.val[k.val] news.val[k.val]
    swap
    · rw [ite_eq_left fine] at step ⊢
      refine ⟨none,?_,rfl⟩
      rw [scalar_changes_loop0,loop.eq_1]; simp only [step,bind_ok,bind_tc_ok]
    rw [ite_eq_right (not_not.mpr fine)] at step ⊢
    by_cases eq : olds.val[k.val] = news.val[k.val]
    · rw [ite_eq_left eq] at step ⊢
      obtain ⟨r,run,is⟩ := ih j c (by omega) (by omega) (by omega)
      refine ⟨r,?_,by rw [is,ij]⟩
      rw [scalar_changes_loop0,loop.eq_1]; simp only [step,bind_ok,bind_tc_ok]; exact run
    rw [ite_eq_right eq] at step ⊢
    by_cases big : 2 ^ 32 ≤ k.val
    · rw [ite_eq_left big] at step ⊢
      refine ⟨none,?_,rfl⟩
      rw [scalar_changes_loop0,loop.eq_1]; simp only [step,bind_ok,bind_tc_ok]
    · rw [ite_eq_right big] at step ⊢
      obtain ⟨c',len,ic,step⟩ := step
      obtain ⟨r,run,is⟩ := ih j c' (by omega) (by omega) (by omega)
      refine ⟨r,?_,?_⟩
      · rw [scalar_changes_loop0,loop.eq_1]; simp only [step,bind_ok,bind_tc_ok]; exact run
      · rw [is,ic,ij]
        cases edits (k.val + 1) ((olds.val.zip news.val).drop (k.val + 1)) <;> simp [answer]

theorem arch_ne (a : bald_elf_types.Arch) :
    core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch a .X86_64 = ok (!(match a with | .X86_64 => true | _ => false)) := by
  cases a <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,
    Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]

/-- For tables of any size, x86-64 edits are exactly the differing records, each with its number, new words and mask.
There is no answer if any record cannot be edited, if none differs, or if a number does not fit. -/
theorem changes_exact (old new : Slice Std.U8) (olds news : Slice Record) (ho : old.val = olds.val.flatMap (·.val))
    (hn : new.val = news.val.flatMap (·.val)) (same : olds.val.length = news.val.length) :
    ∃ r, scalar_changes .X86_64 old new = ok r ∧ r.map (·.val.map view) = answer [] (edits 0 (olds.val.zip news.val)) := by
  have length (xs : List Record) : (xs.flatMap (·.val)).length = 24 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have : x.val.length = 24 := x.property
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,this]; omega
  have lo : old.val.length = 24 * olds.val.length := by rw [ho,length]
  have ln : new.val.length = 24 * news.val.length := by rw [hn,length]
  obtain ⟨r,run,is⟩ := rows_loop olds news same 0#usize (alloc.vec.Vec.new ScalarChange) (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨r,?_,is⟩
  have arch : core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch .X86_64 .X86_64 = ok false := (arch_ne _).trans rfl
  have lens : (Slice.len old != Slice.len new) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; change old.val.length = new.val.length; omega
  have whole : core.num.Usize.is_multiple_of (Slice.len old) 24#usize = ok true := by
    change ok (old.val.length % 24 == 0) = _; rw [lo]; simp
  rw [scalar_changes]
  have iter : core.slice.Slice.iter olds = ok ⟨olds,0⟩ := rfl
  have zip : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter Record)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Record) ⟨olds,0⟩ news = ok ⟨⟨olds,0⟩,⟨news,0⟩⟩ := by
    simp [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  have count : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.traits.iterator.IteratorSliceIter Record) (core.iter.traits.iterator.IteratorSliceIter Record)) ⟨⟨olds,0⟩,⟨news,0⟩⟩ =
      ok (at_ olds news 0#usize) := rfl
  simp only [arch,lens,whole,iter,zip,count,Bool.false_eq_true,ite_false,ite_true,core.slice.Slice.as_chunks.exact 24#usize old olds (by decide) ho,
    core.slice.Slice.as_chunks.exact 24#usize new news (by decide) hn,uncurry,bind_ok,bind_tc_ok]
  exact run

/-- Anything else than two x86-64 tables of the same whole number of records has no answer. -/
theorem changes_refused (arch : bald_elf_types.Arch) (old new : Slice Std.U8)
    (bad : arch ≠ .X86_64 ∨ old.val.length ≠ new.val.length ∨ old.val.length % 24 ≠ 0) : scalar_changes arch old new = ok none := by
  rw [scalar_changes]
  by_cases a : arch = .X86_64
  swap
  · have ne : core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch arch .X86_64 = ok true := by
      rw [arch_ne]; cases arch <;> first | rfl | exact absurd rfl a
    simp only [ne,ite_true,bind_ok,bind_tc_ok]
  subst a
  have bad := bad.resolve_left (fun h => h rfl)
  have arch : core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch .X86_64 .X86_64 = ok false := (arch_ne _).trans rfl
  simp only [arch,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  by_cases l : old.val.length = new.val.length
  swap
  · have lens : (Slice.len old != Slice.len new) = true := bne_iff_ne.mpr fun h => l (congrArg UScalar.val h)
    simp only [lens,ite_true]
  · have lens : (Slice.len old != Slice.len new) = false := by
      rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq l
    have whole : core.num.Usize.is_multiple_of (Slice.len old) 24#usize = ok false := by
      change ok (old.val.length % 24 == 0) = _
      rw [beq_eq_false_iff_ne.mpr (bad.resolve_left (fun h => h l))]
    simp only [lens,whole,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]

#print axioms changes_exact
#print axioms changes_refused
#print axioms replay_all

end ScalarEdits
