import InputCacheWriter
import Straight
import LeFields

/-! A merge-scan blob holds a count, a width tag and then each section's tables, padded to four bytes. The encoder
writes exactly those fields into a buffer of the planned length and touches no other byte. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_input_cache_writer bald_input_cache_writer.bald_input_cache_merge_scan
namespace MergeScanBlob
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Sec := bald_input_cache_format.MergeScanSec

/-- Four little-endian bytes. -/
def word (n : Nat) : List Std.U8 := (core.num.U32.to_le_bytes ⟨BitVec.ofNat 32 n⟩).val

theorem word_length (n : Nat) : (word n).length = 4 := (core.num.U32.to_le_bytes _).property

theorem word_reads (n : Nat) (small : n < 2 ^ 32) : Stub.unsigned (word n) = n := by
  unfold word
  rw [LeFields.value32]
  exact Nat.mod_eq_of_lt small

private theorem word_of (x : Std.U32) : (core.num.U32.to_le_bytes x).to_slice.val = word x.val := by
  have : (⟨BitVec.ofNat 32 x.val⟩ : Std.U32) = x := (UScalar.eq_equiv _ _).mpr (Nat.mod_eq_of_lt x.hBounds)
  unfold word
  rw [this,Array.val_to_slice]

def flat {n : Std.Usize} (s : Slice (Array Std.U8 n)) : List Std.U8 := s.val.flatMap (·.val)

theorem flat_length {n : Std.Usize} (s : Slice (Array Std.U8 n)) : (flat s).length = n.val * s.val.length := by
  unfold flat
  induction s.val with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.length_append,ih,a.property,List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- The fields of one section. -/
def body (s : Sec) : List Std.U8 :=
  word s.shndx.val ++ word s.frags.val.length ++ word s.long.val.length ++ s.offsets.val ++ flat s.long ++ flat s.order ++ flat s.frags

/-- The tables exist in memory, as those of any Rust slice do. -/
def Real (s : Sec) : Prop :=
  (flat s.long).length ≤ Usize.max ∧ (flat s.order).length ≤ Usize.max ∧ (flat s.frags).length ≤ Usize.max

/-- A section that the format can hold, with an offset table of `width` bytes. -/
def Valid (width : Nat) (s : Sec) : Prop :=
  s.frags.val.length < 2 ^ 32 ∧ s.long.val.length < 2 ^ 32 ∧ s.offsets.val.length = width ∧ width % 4 = 0 ∧
    s.order.val.length = s.frags.val.length ∧ s.offsets.val.take 4 = word 0 ∧ s.offsets.val.drop (width - 4) = word s.frags.val.length

def up (n : Nat) : Nat := (n + 3) / 4 * 4

def put (b : List Std.U8) (at_ : Nat) (bytes : List Std.U8) : List Std.U8 := b.take at_ ++ bytes ++ b.drop (at_ + bytes.length)

theorem put_length (b : List Std.U8) (a : Nat) (x : List Std.U8) (h : a + x.length ≤ b.length) : (put b a x).length = b.length := by
  simp only [put,List.length_append,List.length_take,List.length_drop]; omega

private theorem put_put (b : List Std.U8) (a : Nat) (x y : List Std.U8) (h : a + x.length + y.length ≤ b.length) :
    put (put b a x) (a + x.length) y = put b a (x ++ y) := by
  have la : (b.take a ++ x).length = a + x.length := by rw [List.length_append,List.length_take]; omega
  have t : (put b a x).take (a + x.length) = b.take a ++ x := by unfold put; exact List.take_left' la
  have d : (put b a x).drop (a + x.length + y.length) = b.drop (a + (x ++ y).length) := by
    rw [← List.drop_drop]
    unfold put
    rw [List.drop_left' la,List.drop_drop,List.length_append,Nat.add_assoc]
  rw [show put (put b a x) (a + x.length) y = (put b a x).take (a + x.length) ++ y ++ (put b a x).drop (a + x.length + y.length) from rfl,t,d]
  simp [put,List.append_assoc]

theorem put_get (b : List Std.U8) (a : Nat) (x : List Std.U8) (h : a + x.length ≤ b.length) (i : Nat) :
    (put b a x)[i]? = if a ≤ i ∧ i < a + x.length then x[i - a]? else b[i]? := by
  have la : (b.take a).length = a := by rw [List.length_take]; omega
  have lb : (b.take a ++ x).length = a + x.length := by rw [List.length_append,la]
  unfold put
  by_cases c : i < a + x.length
  · rw [List.getElem?_append_left (by omega)]
    by_cases d : a ≤ i
    · rw [List.getElem?_append_right (by omega),la,ite_eq_left ⟨d,c⟩]
    · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt (by omega),ite_eq_right (by omega)]
  · rw [List.getElem?_append_right (by omega),lb,List.getElem?_drop,ite_eq_right (by omega)]
    congr 1; omega

private theorem add_exact (x y : Std.Usize) : match Usize.checked_add x y with
    | some z => z.val = x.val + y.val ∧ x.val + y.val ≤ Usize.max
    | none => Usize.max < x.val + y.val := by
  have h := Usize.checked_add_bv_spec x y
  cases e : Usize.checked_add x y <;> rw [e] at h <;> scalar_tac

/-- One field goes in whole, or the buffer stays as it was. -/
theorem write_exact (b : Slice Std.U8) (a : Std.Usize) (bytes : Slice Std.U8) :
    ∃ r after, bald_input_cache_merge_scan.write b a bytes = ok (r,after) ∧
      if a.val + bytes.val.length ≤ b.val.length then (∃ e, r = some e ∧ e.val = a.val + bytes.val.length) ∧ after.val = put b.val a.val bytes.val
      else r = none ∧ after = b := by
  have cap := b.property
  have len : bytes.len.val = bytes.val.length := rfl
  have p := add_exact a bytes.len
  unfold bald_input_cache_merge_scan.write
  cases e : Usize.checked_add a bytes.len with
  | none =>
    rw [e] at p
    refine ⟨none,b,?_,?_⟩
    · simp only [e,lift,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry,bind_ok,bind_tc_ok]
    · rw [ite_eq_right (by omega)]; exact ⟨rfl,rfl⟩
  | some z =>
    rw [e] at p
    obtain ⟨ez,_⟩ := p
    by_cases h : a.val + bytes.val.length ≤ b.val.length
    · have inside : a ≤ z ∧ z ≤ b.length := ⟨show a.val ≤ z.val by omega,show z.val ≤ b.val.length by omega⟩
      have full : (b.val.slice a.val z.val).length = z.val - a.val := by simp [List.slice]; omega
      have piece := Slice.from_val (b.val.slice a.val z.val) (by rw [full]; omega)
      have same : (Slice.from (b.val.slice a.val z.val) (by rw [full]; omega)).len = bytes.len :=
        UScalar.eq_of_val_eq (by rw [Slice.len_val,Slice.length,piece,full,len]; omega)
      have back : bytes.length = z.val - a.val := by change bytes.val.length = _; omega
      refine ⟨some z,Slice.from (b.val.setSlice! a.val bytes.val) (by rw [List.length_setSlice!]; exact cap),?_,?_⟩
      · simp only [e,lift,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
          inside,and_self,ite_true,core.option.Try.branch,core.option.Try.branch_mut,core.slice.Slice.copy_from_slice,same,back,_root_.dite_true,
          uncurry,bind_ok,bind_tc_ok]
      · rw [ite_eq_left h,Slice.from_val]
        refine ⟨⟨z,rfl,ez⟩,?_⟩
        have fits : min bytes.val.length (b.val.length - a.val) = bytes.val.length := by omega
        simp only [List.setSlice!,fits,List.take_length,put]
    · refine ⟨none,b,?_,?_⟩
      · have outside : ¬ (a ≤ z ∧ z ≤ b.length) := fun k => h (by have : z.val ≤ b.val.length := k.2; omega)
        simp only [e,lift,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
          outside,core.option.Try.branch,core.option.Try.branch_mut,core.option.FromResidual.from_residual,uncurry,ite_false,bind_ok,bind_tc_ok]
      · rw [ite_eq_right h]; exact ⟨rfl,rfl⟩

private theorem flattened {n : Std.Usize} (s : Slice (Array Std.U8 n)) (real : (flat s).length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s = ok (Slice.from (flat s) real) := by
  unfold core.slice.SliceArray.as_flattened
  exact dite_eq_left real

private theorem rounded (x : Std.Usize) : match Usize.checked_next_multiple_of x 4#usize with
    | some n => n.val = up x.val ∧ up x.val ≤ Usize.max
    | none => Usize.max < up x.val := by
  have h := UScalar.checked_next_multiple_of_spec x 4#usize
  have e : UScalar.roundUp x.val (4#usize).val = up x.val := by
    unfold UScalar.roundUp up
    change 4 * ((x.val + 4 - 1) / 4) = _
    omega
  rw [e] at h
  change match UScalar.checked_next_multiple_of x 4#usize with | some n => _ | none => _
  cases c : UScalar.checked_next_multiple_of x 4#usize with
  | none => rw [c] at h; rcases h with h | h; · cases h
            · have : UScalar.max .Usize = Usize.max := by scalar_tac
              rw [this] at h; exact h
  | some n => rw [c] at h; exact ⟨h.2,by rw [← h.2]; exact Nat.le_of_lt_succ (by have := n.hBounds; scalar_tac)⟩

/-- One section goes in whole at its aligned place. -/
theorem section_written (b : Slice Std.U8) (a : Std.Usize) (s : Sec) (real : Real s) (small : s.frags.val.length < 2 ^ 32 ∧ s.long.val.length < 2 ^ 32)
    (room : up (a.val + (body s).length) ≤ b.val.length) :
    ∃ e after, write_section b a s = ok (some e,after) ∧ e.val = up (a.val + (body s).length) ∧ after.val = put b.val a.val (body s) := by
  obtain ⟨r1,r2,r3⟩ := real
  have top := b.property
  have grow : ∀ n, n ≤ up n := fun n => by unfold up; omega
  have total : (body s).length = 12 + s.offsets.val.length + (flat s.long).length + (flat s.order).length + (flat s.frags).length := by
    simp only [body,List.length_append,word_length]
  have room' := (grow _).trans room
  rw [total] at room'
  have cast (n : Std.Usize) (h : n.val < 2 ^ 32) : (core.num.U32.to_le_bytes (UScalar.cast .U32 n)).to_slice.val = word n.val := by
    rw [word_of]
    congr 1
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  have go (b' : Slice Std.U8) (at_ : Std.Usize) (x : Slice Std.U8) (l : b'.val.length = b.val.length) (h : at_.val + x.val.length ≤ b.val.length) :
      ∃ e after, bald_input_cache_merge_scan.write b' at_ x = ok (some e,after) ∧ e.val = at_.val + x.val.length ∧ after.val = put b'.val at_.val x.val ∧
        after.val.length = b.val.length := by
    obtain ⟨r,after,run,spec⟩ := write_exact b' at_ x
    rw [ite_eq_left (by omega)] at spec
    obtain ⟨⟨e,rfl,ee⟩,ea⟩ := spec
    exact ⟨e,after,run,ee,ea,by rw [ea,put_length _ _ _ (by omega),l]⟩
  have next (k : Std.Usize) (h : a.val + k.val ≤ b.val.length) : ∃ z, Usize.checked_add a k = some z ∧ z.val = a.val + k.val := by
    have := add_exact a k
    cases e : Usize.checked_add a k with
    | none => rw [e] at this; dsimp only at this; omega
    | some z => rw [e] at this; exact ⟨z,rfl,this.1⟩
  have w1 : (core.num.U32.to_le_bytes s.shndx).to_slice.val = word s.shndx.val := word_of _
  have w2 := cast s.frags.len small.1
  have w3 := cast s.long.len small.2
  have l1 := word_length s.shndx.val
  have l2 := word_length s.frags.len.val
  have l3 := word_length s.long.len.val
  obtain ⟨a4,n4,e4⟩ := next 4#usize (by change a.val + 4 ≤ _; omega)
  obtain ⟨a8,n8,e8⟩ := next 8#usize (by change a.val + 8 ≤ _; omega)
  change a4.val = a.val + 4 at e4
  change a8.val = a.val + 8 at e8
  obtain ⟨x1,b1,g1,_,p1,c1⟩ := go b a (core.num.U32.to_le_bytes s.shndx).to_slice rfl (by rw [w1,l1]; omega)
  obtain ⟨x2,b2,g2,_,p2,c2⟩ := go b1 a4 (core.num.U32.to_le_bytes (UScalar.cast .U32 s.frags.len)).to_slice c1 (by rw [w2,l2]; omega)
  obtain ⟨x3,b3,g3,h3,p3,c3⟩ := go b2 a8 (core.num.U32.to_le_bytes (UScalar.cast .U32 s.long.len)).to_slice c2 (by rw [w3,l3]; omega)
  rw [w3,l3] at h3
  obtain ⟨x4,b4,g4,h4,p4,c4⟩ := go b3 x3 s.offsets c3 (by omega)
  obtain ⟨x5,b5,g5,h5,p5,c5⟩ := go b4 x4 (Slice.from (flat s.long) r1) c4 (by rw [Slice.from_val]; omega)
  rw [Slice.from_val] at h5 p5
  obtain ⟨x6,b6,g6,h6,p6,c6⟩ := go b5 x5 (Slice.from (flat s.order) r2) c5 (by rw [Slice.from_val]; omega)
  rw [Slice.from_val] at h6 p6
  obtain ⟨x7,b7,g7,h7,p7,c7⟩ := go b6 x6 (Slice.from (flat s.frags) r3) c6 (by rw [Slice.from_val]; omega)
  rw [Slice.from_val] at h7 p7
  have fin := rounded x7
  have ex : x7.val = a.val + (body s).length := by omega
  rw [ex] at fin
  cases c : Usize.checked_next_multiple_of x7 4#usize with
  | none => rw [c] at fin; dsimp only at fin; omega
  | some e =>
    rw [c] at fin
    refine ⟨e,b7,?_,fin.1,?_⟩
    · unfold write_section
      simp only [bald_input_types.SectionId.get,lift,g1,n4,g2,n8,g3,g4,flattened _ r1,g5,flattened _ r2,g6,flattened _ r3,g7,c,
        core.option.Try.branch,uncurry,bind_ok,bind_tc_ok]
    · rw [w1] at p1
      rw [w2,p1,show a4.val = a.val + (word s.shndx.val).length by omega,put_put _ _ _ _ (by omega)] at p2
      rw [w3,p2,show a8.val = a.val + (word s.shndx.val ++ word s.frags.len.val).length by rw [List.length_append]; omega,
        put_put _ _ _ _ (by rw [List.length_append]; omega)] at p3
      rw [p3,show x3.val = a.val + (word s.shndx.val ++ word s.frags.len.val ++ word s.long.len.val).length by simp only [List.length_append]; omega,
        put_put _ _ _ _ (by simp only [List.length_append]; omega)] at p4
      rw [p4,show x4.val = a.val + (word s.shndx.val ++ word s.frags.len.val ++ word s.long.len.val ++ s.offsets.val).length by
        simp only [List.length_append]; omega,put_put _ _ _ _ (by simp only [List.length_append]; omega)] at p5
      rw [p5,show x5.val = a.val + (word s.shndx.val ++ word s.frags.len.val ++ word s.long.len.val ++ s.offsets.val ++ flat s.long).length by
        simp only [List.length_append]; omega,put_put _ _ _ _ (by simp only [List.length_append]; omega)] at p6
      rw [p6,show x6.val = a.val + (word s.shndx.val ++ word s.frags.len.val ++ word s.long.len.val ++ s.offsets.val ++ flat s.long ++ flat s.order).length by
        simp only [List.length_append]; omega,put_put _ _ _ _ (by simp only [List.length_append]; omega)] at p7
      exact p7

private theorem all_equal : ∀ a b : List Std.U8, a.length = b.length →
    List.allM (fun (x,y) => do let b ← core.cmp.PartialEqU8.ne x y; ok (!b)) (List.zip a b) = ok (decide (a = b))
  | [],[],_ => rfl
  | x :: a,y :: b,h => by
    have rest := all_equal a b (by simpa using h)
    have head : (do let b ← core.cmp.PartialEqU8.ne x y; ok (!b) : Result Bool) = ok (decide (x = y)) := by
      by_cases e : x = y
      · subst e; simp [core.cmp.PartialEqU8]
      · have : ¬ x.val = y.val := fun k => e (UScalar.eq_of_val_eq k)
        simp [core.cmp.PartialEqU8,e,this]
    rw [List.zip_cons_cons,List.allM]
    refine (Straight.pass head _).trans ?_
    by_cases e : x = y
    · simp only [e,decide_true]; exact rest.trans (by simp)
    · simp [e]; rfl
  | [],_ :: _,h => by simp at h
  | _ :: _,[],h => by simp at h

private theorem options_differ (x : Option (Std.Array Std.U8 4#usize)) (y : Std.Array Std.U8 4#usize) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (Array.Insts.CoreCmpPartialEqArray 4#usize core.cmp.PartialEqU8)) x (some y) =
      ok (decide (x.map (·.val) ≠ some y.val)) := by
  cases x with
  | none => simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.cmp.PartialEqOption,core.option.PartialEqOption.eq]
  | some x =>
    have len : x.val.length = y.val.length := by rw [x.property,y.property]
    have eq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x y = ok (decide (x.val = y.val)) := by
      unfold core.array.equality.PartialEqArray.eq
      rw [ite_eq_left (show x.length = y.length from len)]
      simpa using all_equal x.val y.val len
    simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.cmp.PartialEqOption,core.option.PartialEqOption.eq,
      Array.Insts.CoreCmpPartialEqArray,eq,bind_ok,bind_tc_ok,Option.map_some]
    by_cases h : x.val = y.val <;> simp [h]

private theorem copied (x : Option (Std.Array Std.U8 4#usize)) :
    core.option.Option.copied (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU8) x = ok x := by
  cases x <;> simp [core.option.Option.copied]

/-- The first and last words of a table, and the bytes left over. -/
private theorem edges (t : Slice Std.U8) : ∃ (words : Slice (Std.Array Std.U8 4#usize)) (rest : Slice Std.U8), core.slice.Slice.as_chunks 4#usize t = ok (words,rest) ∧
    rest.val.length = t.val.length % 4 ∧
    words.val.head?.map (·.val) = (if 4 ≤ t.val.length then some (t.val.take 4) else none) ∧
    words.val.getLast?.map (·.val) = (if 4 ≤ t.val.length then some ((t.val.drop ((t.val.length / 4 - 1) * 4)).take 4) else none) := by
  obtain ⟨⟨⟨words,rest⟩,back⟩,run,l1,l2,each,_⟩ := Straight.result (core.slice.Slice.as_chunks_mut.spec 4#usize t (by decide))
  dsimp only at l1 l2 each
  change words.val.length = t.val.length / 4 at l1
  change rest.val.length = t.val.length % 4 at l2
  refine ⟨words,rest,?_,l2,?_,?_⟩
  · unfold core.slice.Slice.as_chunks_mut at run
    obtain ⟨v,c⟩ : ∃ v, core.slice.Slice.as_chunks 4#usize t = ok v := by
      unfold core.slice.Slice.as_chunks
      rw [ite_eq_right (by decide)]
      exact ⟨_,rfl⟩
    rw [c] at run
    simp at run
    rw [c,run.1]
  · by_cases h : 4 ≤ t.val.length
    · have k : 0 < words.val.length := by omega
      rw [ite_eq_left h,List.head?_eq_getElem?,List.getElem?_eq_getElem k,Option.map_some,each 0 k]; simp
    · rw [ite_eq_right h,List.eq_nil_of_length_eq_zero (by omega : words.val.length = 0)]; rfl
  · by_cases h : 4 ≤ t.val.length
    · have k : words.val.length - 1 < words.val.length := by omega
      rw [ite_eq_left h,List.getLast?_eq_getElem?,List.getElem?_eq_getElem k,Option.map_some,each _ k,l1]; rfl
    · rw [ite_eq_right h,List.eq_nil_of_length_eq_zero (by omega : words.val.length = 0)]; rfl

private theorem narrowed (n : Std.Usize) : ∃ r : core.result.Result Std.U32 Unit, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok r ∧
    if n.val < 2 ^ 32 then ∃ x, r = .Ok x ∧ x.val = n.val else r = .Err () := by
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  by_cases h : n.val < 2 ^ 32
  · have h' : n.val ≤ UScalar.max .U32 := by scalar_tac
    refine ⟨.Ok (UScalar.cast .U32 n),ite_eq_left h',?_⟩
    rw [ite_eq_left h]
    exact ⟨_,rfl,by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h⟩
  · have h' : ¬ n.val ≤ UScalar.max .U32 := by scalar_tac
    exact ⟨.Err (),ite_eq_right h',by rw [ite_eq_right h]⟩

private theorem zeros : word 0 = (Array.repeat 4#usize 0#u8).val := by
  have : word 0 = [0#u8,0#u8,0#u8,0#u8] := by decide +kernel
  rw [this]; rfl

private theorem refused {c p q : Prop} [Decidable c] (h : ¬ c) (e : q) : if c then p else q := by rw [ite_eq_right h]; exact e

open Classical in
/-- A plan admits a section exactly when the format can hold it and its end fits. -/
theorem section_end_exact (a : Std.Usize) (s : Sec) (width : Std.Usize) (real : Real s) :
    ∃ r, section_end a s width = ok r ∧
      if Valid width.val s ∧ up (a.val + (body s).length) ≤ Usize.max then ∃ e, r = some e ∧ e.val = up (a.val + (body s).length) else r = none := by
  obtain ⟨r1,r2,r3⟩ := real
  have grow : ∀ n, n ≤ up n := fun n => by unfold up; omega
  have total : (body s).length = 12 + s.offsets.val.length + (flat s.long).length + (flat s.order).length + (flat s.frags).length := by
    simp only [body,List.length_append,word_length]
  have most := grow (a.val + (body s).length)
  obtain ⟨n,cn,sn⟩ := narrowed s.frags.len
  obtain ⟨m,cm,sm⟩ := narrowed s.long.len
  change if s.frags.val.length < 2 ^ 32 then _ else _ at sn
  change if s.long.val.length < 2 ^ 32 then _ else _ at sm
  obtain ⟨words,rest,cut,left,first,last⟩ := edges s.offsets
  have F : core.slice.Slice.first words = ok words.val.head? := rfl
  have L : core.slice.Slice.last words = ok words.val.getLast? := rfl
  unfold section_end
  by_cases h1 : s.frags.val.length < 2 ^ 32
  swap
  · rw [ite_eq_right h1] at sn; subst sn
    refine ⟨none,?_,refused (fun h => h1 h.1.1) rfl⟩
    simp only [cn,core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
  rw [ite_eq_left h1] at sn
  obtain ⟨n,rfl,en⟩ := sn
  by_cases h2 : s.long.val.length < 2 ^ 32
  swap
  · rw [ite_eq_right h2] at sm; subst sm
    refine ⟨none,?_,refused (fun h => h2 h.1.2.1) rfl⟩
    simp only [cn,cm,core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
  rw [ite_eq_left h2] at sm
  obtain ⟨m,rfl,_⟩ := sm
  simp only [cn,cm,cut,F,L,copied,options_differ,core.result.Result.ok,core.option.Try.branch,uncurry,lift,bind_ok,bind_tc_ok]
  by_cases h3 : s.offsets.len = width
  swap
  · refine ⟨none,by simp only [bne_iff_ne,ne_eq,h3,not_false_eq_true,ite_true],refused (fun h => h3 (UScalar.eq_of_val_eq h.1.2.2.1)) rfl⟩
  have h3v : s.offsets.val.length = width.val := congrArg UScalar.val h3
  simp only [h3,bne_self_eq_false,Bool.false_eq_true,ite_false]
  have empty : core.slice.Slice.is_empty rest = ok (decide (width.val % 4 = 0)) := by
    unfold core.slice.Slice.is_empty
    rw [← h3v,← left]
  rw [empty,bind_ok]
  by_cases h4 : width.val % 4 = 0
  swap
  · refine ⟨none,by simp only [h4,decide_false,Bool.false_eq_true,ite_false],refused (fun h => h4 h.1.2.2.2.1) rfl⟩
  simp only [h4,decide_true,ite_true]
  by_cases h5 : s.order.len = s.frags.len
  swap
  · refine ⟨none,by simp only [bne_iff_ne,ne_eq,h5,not_false_eq_true,ite_true],refused (fun h => h5 (UScalar.eq_of_val_eq h.1.2.2.2.2.1)) rfl⟩
  simp only [h5,bne_self_eq_false,Bool.false_eq_true,ite_false]
  rw [first,last,← zeros]
  have nw : (core.num.U32.to_le_bytes n).val = word s.frags.val.length := by
    have := word_of n
    rw [Array.val_to_slice] at this
    rw [this,en]; rfl
  rw [nw]
  by_cases h6 : 4 ≤ s.offsets.val.length ∧ s.offsets.val.take 4 = word 0
  swap
  · refine ⟨none,?_,refused (fun h => h6 ⟨?_,h.1.2.2.2.2.2.1⟩) rfl⟩
    · by_cases k : 4 ≤ s.offsets.val.length
      · have : s.offsets.val.take 4 ≠ word 0 := fun e => h6 ⟨k,e⟩
        simp [k,this]
      · simp [k]
    · have := congrArg List.length h.1.2.2.2.2.2.1
      rw [word_length,List.length_take] at this; omega
  have spot : (s.offsets.val.drop ((s.offsets.val.length / 4 - 1) * 4)).take 4 = s.offsets.val.drop (width.val - 4) := by
    rw [show (s.offsets.val.length / 4 - 1) * 4 = width.val - 4 by omega,List.take_of_length_le (by rw [List.length_drop]; omega)]
  rw [spot]
  simp only [h6.1,h6.2,ite_true,ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false]
  by_cases h7 : s.offsets.val.drop (width.val - 4) = word s.frags.val.length
  swap
  · refine ⟨none,by simp [h7],refused (fun h => h7 h.1.2.2.2.2.2.2) rfl⟩
  have valid : Valid width.val s := ⟨h1,h2,h3v,h4,congrArg UScalar.val h5,h6.2,h7⟩
  simp only [h7,not_true,decide_false,Bool.false_eq_true,ite_false,flattened _ r1,flattened _ r2,flattened _ r3,valid,true_and,bind_ok,bind_tc_ok]
  have s1 := add_exact a 12#usize
  change match Usize.checked_add a 12#usize with | some z => z.val = a.val + 12 ∧ a.val + 12 ≤ _ | none => _ < a.val + 12 at s1
  cases c1 : Usize.checked_add a 12#usize with
  | none => rw [c1] at s1; exact ⟨none,by simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],refused (by dsimp only at s1; omega) rfl⟩
  | some x1 =>
  rw [c1] at s1
  have s2 := add_exact x1 width
  simp only [bind_ok,bind_tc_ok]
  cases c2 : Usize.checked_add x1 width with
  | none => rw [c2] at s2; exact ⟨none,by simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],refused (by dsimp only at s1 s2; omega) rfl⟩
  | some x2 =>
  rw [c2] at s2
  have v1 : (Slice.from (flat s.long) r1).len.val = (flat s.long).length := by rw [Slice.len_val,Slice.length,Slice.from_val]
  have v2 : (Slice.from (flat s.order) r2).len.val = (flat s.order).length := by rw [Slice.len_val,Slice.length,Slice.from_val]
  have v3 : (Slice.from (flat s.frags) r3).len.val = (flat s.frags).length := by rw [Slice.len_val,Slice.length,Slice.from_val]
  have s3 := add_exact x2 (Slice.from (flat s.long) r1).len
  rw [v1] at s3
  simp only [bind_ok,bind_tc_ok]
  cases c3 : Usize.checked_add x2 (Slice.from (flat s.long) r1).len with
  | none => rw [c3] at s3; exact ⟨none,by simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],refused (by dsimp only at s1 s2 s3; omega) rfl⟩
  | some x3 =>
  rw [c3] at s3
  have s4 := add_exact x3 (Slice.from (flat s.order) r2).len
  rw [v2] at s4
  simp only [bind_ok,bind_tc_ok]
  cases c4 : Usize.checked_add x3 (Slice.from (flat s.order) r2).len with
  | none => rw [c4] at s4; exact ⟨none,by simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],refused (by dsimp only at s1 s2 s3 s4; omega) rfl⟩
  | some x4 =>
  rw [c4] at s4
  have s5 := add_exact x4 (Slice.from (flat s.frags) r3).len
  rw [v3] at s5
  simp only [bind_ok,bind_tc_ok]
  cases c5 : Usize.checked_add x4 (Slice.from (flat s.frags) r3).len with
  | none => rw [c5] at s5; exact ⟨none,by simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],refused (by dsimp only at s1 s2 s3 s4 s5; omega) rfl⟩
  | some x5 =>
  rw [c5] at s5
  dsimp only at s1 s2 s3 s4 s5
  have fin := rounded x5
  rw [show x5.val = a.val + (body s).length by omega] at fin
  refine ⟨Usize.checked_next_multiple_of x5 4#usize,by simp only [bind_ok,bind_tc_ok],?_⟩
  cases c6 : Usize.checked_next_multiple_of x5 4#usize with
  | none => rw [c6] at fin; exact refused (by dsimp only at fin; omega) rfl
  | some e => rw [c6] at fin; rw [ite_eq_left fin.2]; exact ⟨e,rfl,fin.1⟩

/-- Where the blob ends when its next section starts at `a`. -/
def ends (a : Nat) : List Sec → Nat
  | [] => a
  | s :: ss => ends (up (a + (body s).length)) ss

/-- Each section's place and bytes. -/
def places (a : Nat) : List Sec → List (Nat × List Std.U8)
  | [] => []
  | s :: ss => (a,body s) :: places (up (a + (body s).length)) ss

def paint (b : List Std.U8) (ps : List (Nat × List Std.U8)) : List Std.U8 := ps.foldl (fun b p => put b p.1 p.2) b

theorem ends_ge (ss : List Sec) (a : Nat) : a ≤ ends a ss := by
  induction ss generalizing a with
  | nil => exact Nat.le_refl _
  | cons s ss ih => exact (show a ≤ up (a + (body s).length) by unfold up; omega).trans (ih _)

private theorem unroll_end (width : Std.Usize) (it : core.slice.iter.Iter Sec) (a : Std.Usize) :
    sections_end_loop it width a = (do
      let r ← sections_end_loop.body width it a
      match r with
      | cont x => sections_end_loop x.1 width x.2
      | done r => ok r) := by
  unfold sections_end_loop
  rw [loop.eq_def]
  refine congrArg (sections_end_loop.body width it a >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem advance (secs : Slice Sec) (k : Nat) (s : Sec) (ss : List Sec) (h : secs.val.drop k = s :: ss) :
    core.slice.iter.IteratorSliceIter.next (⟨secs,k⟩ : core.slice.iter.Iter Sec) = ok (some s,⟨secs,k + 1⟩) ∧ secs.val.drop (k + 1) = ss := by
  have lt : k < secs.val.length := by
    by_contra c; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons lt] at h
  obtain ⟨e1,e2⟩ := List.cons.inj h
  refine ⟨?_,e2⟩
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (show k < secs.len.val from lt)]
  exact congrArg (fun x => ok (some x,_)) e1

private theorem finished (secs : Slice Sec) (k : Nat) (h : secs.val.drop k = []) :
    core.slice.iter.IteratorSliceIter.next (⟨secs,k⟩ : core.slice.iter.Iter Sec) = ok (none,⟨secs,k⟩) := by
  have le := List.drop_eq_nil_iff.mp h
  unfold core.slice.iter.IteratorSliceIter.next
  exact dite_eq_right (show ¬ k < secs.len.val from Nat.not_lt.mpr le)

open Classical in
private theorem ends_loop (secs : Slice Sec) (width : Std.Usize) (ss : List Sec) (real : ∀ s ∈ ss, Real s) : ∀ (k : Nat) (a : Std.Usize),
    secs.val.drop k = ss → ∃ r, sections_end_loop ⟨secs,k⟩ width a = ok r ∧
      if (∀ s ∈ ss, Valid width.val s) ∧ ends a.val ss ≤ Usize.max then ∃ e, r = some e ∧ e.val = ends a.val ss else r = none := by
  induction ss with
  | nil =>
    intro k a h
    refine ⟨some a,?_,?_⟩
    · rw [unroll_end]
      simp only [sections_end_loop.body,finished secs k h,uncurry,bind_ok,bind_tc_ok]
    · rw [ite_eq_left ⟨by simp,by unfold ends; scalar_tac⟩]; exact ⟨a,rfl,rfl⟩
  | cons s ss ih =>
    intro k a h
    obtain ⟨step,h'⟩ := advance secs k s ss h
    obtain ⟨r,run,spec⟩ := section_end_exact a s width (real s (by simp))
    rw [unroll_end]
    simp only [sections_end_loop.body,step,run,uncurry,bind_ok,bind_tc_ok]
    by_cases c : Valid width.val s ∧ up (a.val + (body s).length) ≤ Usize.max
    · rw [ite_eq_left c] at spec
      obtain ⟨e,rfl,ee⟩ := spec
      obtain ⟨r,go,spec⟩ := ih (fun x hx => real x (by simp [hx])) (k + 1) e h'
      refine ⟨r,by simp only [core.option.Try.branch,bind_ok,bind_tc_ok]; exact go,?_⟩
      rw [ee] at spec
      simpa [ends,c.1] using spec
    · rw [ite_eq_right c] at spec
      subst spec
      refine ⟨none,by simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],refused (fun h => c ⟨h.1 s (by simp),?_⟩) rfl⟩
      exact (ends_ge ss _).trans h.2

private theorem top : MERGE_SCAN_HASHED2 = ok 2147483648#u32 := by
  unfold MERGE_SCAN_HASHED2
  exact (Straight.shl 1#u32 31#i32 (by decide)).trans (congrArg ok ((UScalar.eq_equiv _ _).mpr (by decide +kernel)))

private theorem andNat (a b : BitVec 32) : (a &&& b).toNat = a.toNat &&& b.toNat := BitVec.toNat_and ..

private theorem orNat (a b : BitVec 32) : (a ||| b).toNat = a.toNat ||| b.toNat := BitVec.toNat_or ..

private theorem marked (v : Std.U32) : (v &&& 2147483648#u32) = 0#u32 ↔ v.val < 2 ^ 31 := by
  have b : v.val < 2 ^ 32 := v.hBounds
  have e : (v &&& 2147483648#u32).val = v.val &&& 2 ^ 31 := andNat v.bv 2147483648#32
  rw [UScalar.eq_equiv,e,Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
  change _ = 0 ↔ _
  by_cases h : v.val / 2 ^ 31 % 2 = 1 <;> simp [h] <;> omega

private theorem joined (v : Std.U32) (small : v.val < 2 ^ 31) : (v ||| 2147483648#u32).val = v.val + 2 ^ 31 := by
  have e : (v ||| 2147483648#u32).val = v.val ||| 2 ^ 31 := orNat v.bv 2147483648#32
  rw [e,Nat.or_comm,Nat.add_comm]
  have := Nat.two_pow_add_eq_or_of_lt (i := 31) (b := v.val) small 1
  rw [Nat.mul_one] at this
  exact this.symm

open Classical in
/-- The plan is refused exactly when a count, the table width or the blob does not fit, or when a section is malformed. -/
theorem new_exact (secs : Slice Sec) (real : ∀ s ∈ secs.val, Real s) :
    ∃ r, MergeScanEncodePlan.new secs = ok r ∧ match secs.val with
      | [] => r = some ⟨secs,0#u32,0#u32,0#usize⟩
      | s :: _ =>
        if secs.val.length < 2 ^ 32 ∧ s.offsets.val.length < 2 ^ 31 ∧ (∀ x ∈ secs.val, Valid s.offsets.val.length x) ∧ ends 8 secs.val ≤ Usize.max
        then ∃ n o e, r = some ⟨secs,n,o,e⟩ ∧ n.val = secs.val.length ∧ o.val = s.offsets.val.length ∧ e.val = ends 8 secs.val
        else r = none := by
  unfold MergeScanEncodePlan.new core.slice.Slice.is_empty
  cases h : secs.val with
  | nil =>
    have : secs.length = 0 := by rw [Slice.length,h]; rfl
    exact ⟨_,by simp only [this,decide_true,ite_true,bind_ok,bind_tc_ok],rfl⟩
  | cons s ss =>
    have : ¬ secs.length = 0 := by rw [Slice.length,h]; simp
    have F : core.slice.Slice.first secs = ok (some s) := by unfold core.slice.Slice.first; rw [h]; rfl
    dsimp only
    rw [← h]
    obtain ⟨n,cn,sn⟩ := narrowed secs.len
    obtain ⟨m,cm,sm⟩ := narrowed s.offsets.len
    change if secs.val.length < 2 ^ 32 then _ else _ at sn
    change if s.offsets.val.length < 2 ^ 32 then _ else _ at sm
    simp only [this,decide_false,Bool.false_eq_true,ite_false,cn,bind_ok,bind_tc_ok]
    by_cases h1 : secs.val.length < 2 ^ 32
    swap
    · rw [ite_eq_right h1] at sn; subst sn
      refine ⟨none,?_,refused (fun h => h1 h.1) rfl⟩
      simp only [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
    rw [ite_eq_left h1] at sn
    obtain ⟨n,rfl,en⟩ := sn
    simp only [F,cm,core.result.Result.ok,core.option.Try.branch,bind_ok,bind_tc_ok]
    by_cases h2 : s.offsets.val.length < 2 ^ 32
    swap
    · rw [ite_eq_right h2] at sm; subst sm
      refine ⟨none,?_,refused (fun h => h2 (by omega)) rfl⟩
      simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
    rw [ite_eq_left h2] at sm
    obtain ⟨m,rfl,em⟩ := sm
    change m.val = s.offsets.val.length at em
    simp only [top,lift,bind_ok,bind_tc_ok]
    by_cases h3 : m.val < 2 ^ 31
    swap
    · have : ¬ (m &&& 2147483648#u32) = 0#u32 := fun h => h3 ((marked m).mp h)
      have this : ((m &&& 2147483648#u32) != 0#u32) = true := bne_iff_ne.mpr this
      refine ⟨none,by simp only [this,ite_true],refused (fun h => h3 (by omega)) rfl⟩
    rw [(marked m).mpr h3]
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
    obtain ⟨r,run,spec⟩ := ends_loop secs s.offsets.len secs.val real 0 8#usize (List.drop_zero)
    change if (∀ x ∈ secs.val, Valid s.offsets.val.length x) ∧ ends 8 secs.val ≤ Usize.max then _ else _ at spec
    have go : sections_end secs s.offsets.len = ok r := (Straight.pass rfl _).trans run
    rw [go]
    by_cases c : (∀ x ∈ secs.val, Valid s.offsets.val.length x) ∧ ends 8 secs.val ≤ Usize.max
    · rw [ite_eq_left c] at spec
      obtain ⟨e,rfl,ee⟩ := spec
      refine ⟨_,by simp only [bind_ok,bind_tc_ok]; rfl,?_⟩
      rw [ite_eq_left ⟨h1,by omega,c⟩]
      exact ⟨n,m,e,rfl,en,em,ee⟩
    · rw [ite_eq_right c] at spec
      subst spec
      exact ⟨none,by simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],refused (fun h => c h.2.2) rfl⟩

private theorem unroll_encode (e : Std.Usize) (it : core.slice.iter.Iter Sec) (b : Slice Std.U8) (a : Std.Usize) :
    MergeScanEncodePlan.encode_into_loop it e b a = (do
      let r ← MergeScanEncodePlan.encode_into_loop.body e it b a
      match r with
      | cont x => MergeScanEncodePlan.encode_into_loop x.1 e x.2.1 x.2.2
      | done r => ok r) := by
  unfold MergeScanEncodePlan.encode_into_loop
  rw [loop.eq_def]
  refine congrArg (MergeScanEncodePlan.encode_into_loop.body e it b a >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem encode_loop (secs : Slice Sec) (width : Nat) (e : Std.Usize) (ss : List Sec) (real : ∀ s ∈ ss, Real s) (valid : ∀ s ∈ ss, Valid width s) :
    ∀ (k : Nat) (a : Std.Usize) (b : Slice Std.U8), secs.val.drop k = ss → e.val = ends a.val ss → b.val.length = e.val →
      ∃ after, MergeScanEncodePlan.encode_into_loop ⟨secs,k⟩ e b a = ok (.Ok (),after) ∧ after.val = paint b.val (places a.val ss) := by
  induction ss with
  | nil =>
    intro k a b h he _
    have : a = e := UScalar.eq_of_val_eq he.symm
    refine ⟨b,?_,rfl⟩
    rw [unroll_encode]
    simp only [MergeScanEncodePlan.encode_into_loop.body,finished secs k h,core.bool.Bool.then_some,core.option.Option.ok_or,this,decide_true,ite_true,uncurry,bind_ok,bind_tc_ok]
  | cons s ss ih =>
    intro k a b h he hb
    obtain ⟨step,h'⟩ := advance secs k s ss h
    have v := valid s (by simp)
    have room : up (a.val + (body s).length) ≤ b.val.length := by rw [hb,he]; exact ends_ge ss _
    obtain ⟨a',b',run,ea,eb⟩ := section_written b a s (real s (by simp)) ⟨v.1,v.2.1⟩ room
    have fits : a.val + (body s).length ≤ b.val.length := (show _ ≤ up _ by unfold up; omega).trans room
    obtain ⟨after,go,e'⟩ := ih (fun x hx => real x (by simp [hx])) (fun x hx => valid x (by simp [hx])) (k + 1) a' b' h' (by rw [ea,he]; rfl)
      (by rw [eb,put_length _ _ _ fits,hb])
    refine ⟨after,?_,by rw [e',ea,eb]; rfl⟩
    rw [unroll_encode]
    simp only [MergeScanEncodePlan.encode_into_loop.body,step,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok]
    exact go

/-- The table width, with the top bit set when every section carries second hashes. -/
def tag (width : Nat) (ss : List Sec) : Nat := width + if ss.all (·.hashed2) then 2 ^ 31 else 0

/-- A buffer of another length stays as it was. -/
theorem wrong_length (p : MergeScanEncodePlan) (b : Slice Std.U8) (h : b.val.length ≠ p.encoded_len.val) :
    MergeScanEncodePlan.encode_into p b = ok (.Err .DoesNotFit,b) := by
  have : (b.len != p.encoded_len) = true := bne_iff_ne.mpr fun e => h (congrArg UScalar.val e)
  unfold MergeScanEncodePlan.encode_into
  simp only [this,ite_true]

/-- The encoder stores the head and then every section of the plan. -/
theorem encode_exact (secs : Slice Sec) (n o : Std.U32) (e : Std.Usize) (b : Slice Std.U8) (some_ : secs.val ≠ []) (real : ∀ s ∈ secs.val, Real s)
    (valid : ∀ s ∈ secs.val, Valid o.val s) (small : o.val < 2 ^ 31) (fits : e.val = ends 8 secs.val) (size : b.val.length = e.val) :
    ∃ after, MergeScanEncodePlan.encode_into ⟨secs,n,o,e⟩ b = ok (.Ok (),after) ∧
      after.val = paint (put b.val 0 (word n.val ++ word (tag o.val secs.val))) (places 8 secs.val) := by
  have room := ends_ge secs.val 8
  have l1 := word_length n.val
  have l2 := word_length (tag o.val secs.val)
  have same : b.len = e := UScalar.eq_of_val_eq size
  have full : ¬ secs.length = 0 := by rw [Slice.length]; simpa using some_
  obtain ⟨t,wt,et⟩ : ∃ t, MergeScanEncodePlan.width_tag ⟨secs,n,o,e⟩ = ok t ∧ t.val = tag o.val secs.val := by
    unfold MergeScanEncodePlan.width_tag tag
    have all := core.slice.iter.IteratorSliceIter.all_eq
      MergeScanEncodePlan.width_tag.closure.Insts.CoreOpsFunctionFnMutTupleShared0MergeScanSecBool () (·.hashed2) (fun _ => rfl) secs 0
    rw [List.drop_zero] at all
    simp only [core.slice.Slice.iter,all,uncurry,bind_ok,bind_tc_ok]
    by_cases h : secs.val.all (·.hashed2) = true
    · exact ⟨o ||| 2147483648#u32,by simp only [h,ite_true,top,bind_ok,bind_tc_ok],by rw [ite_eq_left h]; exact joined o small⟩
    · exact ⟨o,by simp only [h,ite_false,Bool.false_eq_true],by rw [ite_eq_right h]; rfl⟩
  obtain ⟨r,b1,run1,spec1⟩ := write_exact b 0#usize (core.num.U32.to_le_bytes n).to_slice
  rw [word_of,l1,ite_eq_left (by change 0 + 4 ≤ _; omega)] at spec1
  obtain ⟨⟨_,rfl,_⟩,e1⟩ := spec1
  have c1 : b1.val.length = b.val.length := by rw [e1,put_length _ _ _ (by change 0 + _ ≤ _; omega)]
  obtain ⟨r,b2,run2,spec2⟩ := write_exact b1 4#usize (core.num.U32.to_le_bytes t).to_slice
  rw [word_of,et,l2,ite_eq_left (by change 4 + 4 ≤ _; omega)] at spec2
  obtain ⟨⟨_,rfl,_⟩,e2⟩ := spec2
  have joined : b2.val = put b.val 0 (word n.val ++ word (tag o.val secs.val)) := by
    rw [e2,e1]
    have := put_put b.val 0 (word n.val) (word (tag o.val secs.val)) (by omega)
    rw [l1] at this
    exact this
  obtain ⟨after,go,ea⟩ := encode_loop secs o.val e secs.val real valid 0 8#usize b2 (List.drop_zero) fits
    (by rw [joined,put_length _ _ _ (by rw [List.length_append]; omega),size])
  refine ⟨after,?_,by rw [ea,joined]; rfl⟩
  unfold MergeScanEncodePlan.encode_into core.slice.Slice.is_empty
  simp only [same,bne_self_eq_false,Bool.false_eq_true,ite_false,full,decide_false,lift,run1,wt,run2,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,uncurry,bind_ok,bind_tc_ok]
  exact go

/-- Every field can be read back from its place, and the padding keeps its old bytes. -/
theorem read_back (ss : List Sec) (a : Nat) (b : List Std.U8) (room : ends a ss ≤ b.length) :
    (paint b (places a ss)).length = b.length ∧
    (∀ p ∈ places a ss, a ≤ p.1 ∧ ∀ j < p.2.length, (paint b (places a ss))[p.1 + j]? = p.2[j]?) ∧
    ∀ i, (∀ p ∈ places a ss, i < p.1 ∨ p.1 + p.2.length ≤ i) → (paint b (places a ss))[i]? = b[i]? := by
  induction ss generalizing a b with
  | nil => exact ⟨rfl,by simp [places],fun _ _ => rfl⟩
  | cons s ss ih =>
    have next : a + (body s).length ≤ up (a + (body s).length) := by unfold up; omega
    have fits : a + (body s).length ≤ b.length := next.trans ((ends_ge ss _).trans room)
    obtain ⟨len,inside,outside⟩ := ih (up (a + (body s).length)) (put b a (body s)) (by rw [put_length _ _ _ fits]; exact room)
    change (paint (put b a (body s)) _).length = _ ∧ _
    refine ⟨len.trans (put_length _ _ _ fits),?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨Nat.le_refl _,fun j hj => ?_⟩
        change j < (body s).length at hj
        change (paint (put b a (body s)) (places (up (a + (body s).length)) ss))[a + j]? = _
        rw [outside (a + j) (fun p hp => .inl (by have := (inside p hp).1; omega)),put_get _ _ _ fits,ite_eq_left ⟨by omega,by omega⟩,Nat.add_sub_cancel_left]
      · obtain ⟨lo,read⟩ := inside p hp
        exact ⟨by omega,read⟩
    · intro i away
      change (paint (put b a (body s)) (places (up (a + (body s).length)) ss))[i]? = _
      have here := away (a,body s) (by simp [places])
      dsimp only at here
      rw [outside i (fun p hp => away p (by simp [places,hp])),put_get _ _ _ fits,ite_eq_right (by omega)]

#print axioms write_exact
#print axioms section_written
#print axioms section_end_exact
#print axioms new_exact
#print axioms wrong_length
#print axioms encode_exact
#print axioms read_back
end MergeScanBlob
