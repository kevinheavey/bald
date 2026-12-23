import CieFields

/-! Making the pointers of a CIE relative, for any valid record that says how they are encoded. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_rewrite CfiLeb CfiWalk CieFields
set_option linter.unusedSimpArgs false
namespace CieConvert

private theorem index {bytes : Slice Std.U8} {a : Std.Usize} {b : Std.U8} (h : bytes.val[a.val]? = some b) : Slice.index_usize bytes a = ok b := by
  simp [Slice.index_usize,h]

private theorem step (a hi : Std.Usize) (lt : a.val < hi.val) :
    ∃ n : Std.Usize, core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a,hi⟩ = ok (some a,⟨n,hi⟩) ∧ n.val = a.val + 1 := by
  have small : a.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]
    omega
  refine ⟨UScalar.ofNatCore (ty := .Usize) (a.val + 1) (by have := hi.bv.isLt; exact Nat.lt_of_le_of_lt lt this),?_,rfl⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,lt,small]

private theorem terminator_at (bytes : Slice Std.U8) (r : Bytes) : ∀ (letters : Bytes) (a : Std.Usize),
    bytes.val.drop a.val = letters ++ 0#u8 :: r → (∀ x ∈ letters, x ≠ 0#u8) →
    ∃ z, terminator_loop ⟨a,Slice.len bytes⟩ bytes = ok (.Ok z) ∧ z.val = a.val + letters.length := by
  intro letters
  induction letters with
  | nil =>
    intro a there _
    have len := here_len (ds := [0#u8]) ⟨_,there⟩
    simp only [List.length_singleton] at len
    obtain ⟨n,next,_⟩ := step a (Slice.len bytes) (by rw [Slice.len_val]; change _ < bytes.val.length; omega)
    have here : bytes.val[a.val]? = some 0#u8 := by rw [← List.head?_drop,there]; rfl
    refine ⟨a,?_,rfl⟩
    rw [terminator_loop,loop.eq_def]
    simp only [terminator_loop.body,next,bind_ok,uncurry,index here,ite_true]
  | cons x letters ih =>
    intro a there nz
    have len := here_len (ds := x :: letters) ⟨_,there⟩
    simp only [List.length_cons] at len
    obtain ⟨n,next,isn⟩ := step a (Slice.len bytes) (by rw [Slice.len_val]; change _ < bytes.val.length; omega)
    have here : bytes.val[a.val]? = some x := by rw [← List.head?_drop,there]; rfl
    have no : ¬ x = 0#u8 := nz x List.mem_cons_self
    obtain ⟨z,run,isz⟩ := ih n (by rw [isn,← List.drop_drop,there]; rfl) (fun y hy => nz y (List.mem_cons_of_mem _ hy))
    refine ⟨z,?_,by simp only [List.length_cons]; omega⟩
    rw [terminator_loop,again (y := ⟨n,Slice.len bytes⟩) (by simp only [terminator_loop.body,next,bind_ok,uncurry,index here,no,ite_false])]
    exact run

/-- Version 4 says how wide addresses and segments are. -/
private theorem layout_at (bytes : Slice Std.U8) (a word : Std.Usize) (v : Std.U8) (sizes r : Bytes) (there : bytes.val.drop a.val = sizes ++ r)
    (many : sizes.length = if v = 4#u8 then 2 else 0) :
    ∃ o, address_layout bytes a v word = ok (.Ok o) ∧
      if v = 4#u8 ∧ sizes.map (·.val) ≠ [word.val,0] then o = none else ∃ z, o = some z ∧ z.val = a.val + sizes.length := by
  have top := bytes.property
  have len := here_len (ds := sizes) ⟨_,there⟩
  unfold address_layout
  by_cases four : v = 4#u8
  · rw [ite_eq_left four] at many
    match sizes,many with
    | [x,y],_ =>
    simp only [List.length_cons,List.length_nil] at len
    obtain ⟨z,run,isz⟩ := skip_at bytes a 2#usize (by change a.val + 2 ≤ _; omega)
    have isz : z.val = a.val + 2 := isz
    obtain ⟨q,add,wadd,isq⟩ := Straight.plusSize a 1#usize (by change a.val + 1 ≤ _; omega)
    have isq : q.val = a.val + 1 := isq
    have first : bytes.val[a.val]? = some x := by rw [← List.head?_drop,there]; rfl
    have second : bytes.val[q.val]? = some y := by rw [← List.head?_drop,isq,← List.drop_drop,there]; rfl
    have isx : (core.convert.num.FromUsizeU8.from x).val = x.val := by simp
    have same : core.convert.num.FromUsizeU8.from x = word ↔ x.val = word.val := by rw [← isx]; exact ⟨fun h => by rw [h],UScalar.eq_of_val_eq⟩
    have zero : y = 0#u8 ↔ y.val = 0 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    simp only [four,run,add,wadd,lift,bind_ok,goes,index first,index second,bne_self_eq_false,Bool.false_eq_true,ite_false,bne_iff_ne,ne_eq,same,zero,
      List.map_cons,List.map_nil,List.cons.injEq,and_true,true_and]
    by_cases e : x.val = word.val
    · by_cases f : y.val = 0
      · exact ⟨some z,by simp [e,f],by simp only [e,f,and_self,not_true,ite_false]; exact ⟨z,rfl,isz⟩⟩
      · exact ⟨none,by simp [e,f],by simp [e,f]⟩
    · exact ⟨none,by simp [e],by simp [e]⟩
  · rw [ite_eq_right four] at many
    obtain rfl := List.length_eq_zero_iff.mp many
    refine ⟨some a,by simp [four],?_⟩
    rw [ite_eq_right (by simp [four])]
    exact ⟨a,rfl,rfl⟩

/-- How wide a pointer is that can be made relative. -/
def width (word : Nat) (e : Std.U8) : Option Nat :=
  if e.val / 16 % 8 ≠ 0 then none
  else match e.val % 16 with
    | 0 | 8 => some word
    | 2 | 10 => some 2
    | 3 | 11 => some 4
    | 4 | 12 => some 8
    | _ => none

/-- The same encoding for a pointer from its own address. A pointer the size of a word becomes a signed one of a known size. -/
def relative (word : Nat) (e : Std.U8) : Nat := if e.val % 128 = 0 then e.val + (if word = 8 then 0x1c else 0x1b) else e.val + 16

private theorem masks : ∀ b : BitVec 8, ((b &&& 112#8 = 0#8) ↔ b.toNat / 16 % 8 = 0) ∧ ((b &&& 127#8 = 0#8) ↔ b.toNat % 128 = 0) ∧
    (b.toNat / 16 % 8 = 0 → b ≠ 255#8 ∧ (b ||| 16#8).toNat = b.toNat + 16) ∧
    (b.toNat % 128 = 0 → (b &&& 128#8 ||| 16#8 ||| 12#8).toNat = b.toNat + 28 ∧ (b &&& 128#8 ||| 16#8 ||| 11#8).toNat = b.toNat + 27) := by
  decide +kernel

private theorem signs : ∀ b : BitVec 8, ¬ b &&& 8#8 = 0#8 ↔ b.toNat / 8 % 2 = 1 := by decide +kernel

private theorem same (x y : Std.U8) : x = y ↔ x.bv = y.bv := ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩

private theorem conversion_exact (e : Std.U8) (word : Std.Usize) : match width word.val e with
    | none => conversion e word = ok none
    | some w => ∃ z r, conversion e word = ok (some (z,r)) ∧ z.val = w ∧ r.val = relative word.val e := by
  obtain ⟨high,all,keep,own⟩ := masks e.bv
  have high : e &&& 112#u8 = 0#u8 ↔ e.val / 16 % 8 = 0 := (same _ _).trans high
  have all : e &&& 127#u8 = 0#u8 ↔ e.val % 128 = 0 := (same _ _).trans all
  unfold width conversion
  by_cases h : e.val / 16 % 8 = 0
  case neg => simp only [lift,bind_ok,bne_iff_ne,ne_eq,high,h,not_false_eq_true,ite_true]
  obtain ⟨no,plus⟩ := keep h
  have no : ¬ e = 255#u8 := fun h => no ((same _ _).mp h)
  have eight : word = 8#usize ↔ word.val = 8 := ⟨fun h => by rw [h]; simp,fun h => UScalar.eq_of_val_eq (by rw [h]; simp)⟩
  obtain ⟨r,run,isr⟩ : ∃ r : Std.U8, (if e &&& 127#u8 = 0#u8 then (do
      let i4 ← if word = 8#usize then ok 12#u8 else ok 11#u8
      ok ((e &&& 128#u8) ||| 16#u8 ||| i4)) else ok (e ||| 16#u8)) = ok r ∧ r.val = relative word.val e := by
    unfold relative
    simp only [all,eight]
    split
    · rename_i z
      obtain ⟨a,b⟩ := own z
      split
      · exact ⟨e &&& 128#u8 ||| 16#u8 ||| 12#u8,by simp,a⟩
      · exact ⟨e &&& 128#u8 ||| 16#u8 ||| 11#u8,by simp,b⟩
    · exact ⟨_,rfl,plus⟩
  simp only [lift,bind_ok,bne_iff_ne,ne_eq,high,h,not_true,ite_false,no,run]
  have m := low e
  have pick (k : Std.U8) (h : e.val % 16 = k.val) : e &&& 15#u8 = k := UScalar.eq_of_val_eq (m.trans h)
  have lt : e.val % 16 < 16 := Nat.mod_lt _ (by decide)
  have two : (2#usize : Std.Usize).val = 2 := by simp
  have four : (4#usize : Std.Usize).val = 4 := by simp
  have wide : (8#usize : Std.Usize).val = 8 := by simp
  generalize e.val % 16 = k at pick lt
  match k,lt with
  | 0,_ => rw [pick 0#u8 rfl]; exact ⟨_,r,rfl,rfl,isr⟩
  | 1,_ => rw [pick 1#u8 rfl]; rfl
  | 2,_ => rw [pick 2#u8 rfl]; exact ⟨_,r,rfl,two,isr⟩
  | 3,_ => rw [pick 3#u8 rfl]; exact ⟨_,r,rfl,four,isr⟩
  | 4,_ => rw [pick 4#u8 rfl]; exact ⟨_,r,rfl,wide,isr⟩
  | 5,_ => rw [pick 5#u8 rfl]; rfl
  | 6,_ => rw [pick 6#u8 rfl]; rfl
  | 7,_ => rw [pick 7#u8 rfl]; rfl
  | 8,_ => rw [pick 8#u8 rfl]; exact ⟨_,r,rfl,rfl,isr⟩
  | 9,_ => rw [pick 9#u8 rfl]; rfl
  | 10,_ => rw [pick 10#u8 rfl]; exact ⟨_,r,rfl,two,isr⟩
  | 11,_ => rw [pick 11#u8 rfl]; exact ⟨_,r,rfl,four,isr⟩
  | 12,_ => rw [pick 12#u8 rfl]; exact ⟨_,r,rfl,wide,isr⟩
  | 13,_ => rw [pick 13#u8 rfl]; rfl
  | 14,_ => rw [pick 14#u8 rfl]; rfl
  | 15,_ => rw [pick 15#u8 rfl]; rfl
  | n + 16,lt => omega

/-- The zeros that make a whole number of words. -/
def padding (n : Nat) : Bytes := List.replicate ((4 - n % 4) % 4) 0#u8

/-- What four bytes say in this byte order. -/
def number (big : Bool) (l : Bytes) : Nat := if big then Stub.unsigned l.reverse else Stub.unsigned l

private theorem ordered (big : Bool) (v : Std.U32) : ∃ a : Array Std.U8 4#usize,
    (if big then ok (core.num.U32.to_be_bytes v) else ok (core.num.U32.to_le_bytes v)) = ok a ∧ number big a.val = v.val := by
  cases big
  · exact ⟨_,rfl,LeFields.value32 v⟩
  · refine ⟨_,rfl,?_⟩
    have : (core.num.U32.to_be_bytes v).val = (core.num.U32.to_le_bytes v).val.reverse := by
      simp [core.num.U32.to_be_bytes,core.num.U32.to_le_bytes,BitVec.toBEBytes]
    simp only [number,ite_true,this,List.reverse_reverse]
    exact LeFields.value32 v

private theorem pad : ∀ (n : Nat) (v : alloc.vec.Vec Std.U8), (4 - v.val.length % 4) % 4 = n → v.val.length + n ≤ Std.Usize.max →
    ∃ w, finish_loop v = ok w ∧ w.val = v.val ++ List.replicate n 0#u8 := by
  have whole (v : alloc.vec.Vec Std.U8) : core.num.Usize.is_multiple_of (alloc.vec.Vec.len v) 4#usize = ok (decide (v.val.length % 4 = 0)) := by
    simp [core.num.Usize.is_multiple_of,UScalar.is_multiple_of]
    rfl
  intro n
  induction n with
  | zero =>
    intro v is _
    refine ⟨v,?_,by simp⟩
    have : v.val.length % 4 = 0 := by omega
    rw [finish_loop,loop.eq_def]
    simp only [finish_loop.body,whole,this,bind_ok,decide_true,ite_true]
  | succ n ih =>
    intro v is room
    have no : ¬ v.val.length % 4 = 0 := by omega
    obtain ⟨w,push,isw⟩ := Straight.result (alloc.vec.Vec.push_spec v 0#u8 (by omega))
    have len : w.val.length = v.val.length + 1 := by rw [isw]; simp
    obtain ⟨z,run,isz⟩ := ih w (by omega) (by omega)
    refine ⟨z,?_,by rw [isz,isw]; simp [List.replicate_succ]⟩
    rw [finish_loop,again (y := w) (by simp only [finish_loop.body,whole,no,bind_ok,decide_false,Bool.false_eq_true,ite_false,push])]
    exact run

/-- The record is padded with zeros and starts with its new length. -/
private theorem finish_exact (v : alloc.vec.Vec Std.U8) (big : Bool) (some_ : 4 ≤ v.val.length) (small : v.val.length ≤ 2 ^ 32)
    (room : v.val.length + 8 ≤ Std.Usize.max) : ∃ w, finish v big = ok (.Ok (),w) ∧
      number big (w.val.take 4) = (v.val ++ padding v.val.length).length - 4 ∧ w.val.drop 4 = (v.val ++ padding v.val.length).drop 4 := by
  obtain ⟨p,run,isp⟩ := pad _ v rfl (by omega)
  change p.val = v.val ++ padding v.val.length at isp
  have len : p.val.length = v.val.length + (4 - v.val.length % 4) % 4 := by rw [isp]; simp [padding]
  obtain ⟨i,sub,wsub,isi⟩ := Straight.minusSize (alloc.vec.Vec.len p) 4#usize (by change 4 ≤ p.val.length; omega)
  have isi : i.val = p.val.length - 4 := isi
  have big32 : Std.U32.max = 2 ^ 32 - 1 := by simp [Std.U32.max,Std.U32.numBits]
  obtain ⟨r,conv,fit,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
  obtain ⟨x,rfl,isx⟩ := fit (by omega)
  obtain ⟨a,order,isa⟩ := ordered big x
  have four : a.val.length = 4 := a.property
  have words : (4#usize : Std.Usize).val = 4 := by simp
  obtain ⟨⟨s,back⟩,cut,spec⟩ := Straight.result (alloc.vec.Vec.index_mut_RangeTo_spec p ⟨4#usize⟩ (by change (4#usize : Std.Usize).val ≤ p.val.length; omega))
  obtain ⟨len_s,put⟩ : s.val.length = 4 ∧ (back (Array.to_slice a)).val = p.val.setSlice! 0 a.val :=
    ⟨spec.2.1.trans words,by rw [spec.2.2,Array.val_to_slice]⟩
  have copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice a) = ok (Array.to_slice a) := by
    have : s.len = (Array.to_slice a).len := UScalar.eq_of_val_eq (by rw [Slice.len_val,Slice.len_val]; simp [Slice.length,len_s])
    simp only [core.slice.Slice.copy_from_slice,this,ite_true]
  have whole : p.val.setSlice! 0 a.val = a.val ++ p.val.drop 4 := by
    have big4 : 4 ≤ p.val.length := by omega
    rw [List.setSlice!]
    simp [four,big4]
  refine ⟨back (Array.to_slice a),?_,?_,?_⟩
  · unfold finish
    simp only [run,sub,wsub,lift,bind_ok,conv,core.result.Result.map_err,goes,cut,uncurry,order,copy]
  · rw [put,whole,List.take_left' four,isa,isx,isi,isp]
  · rw [put,whole,List.drop_left' four,isp]

/-- The sizes of the augmentation data and what it says. -/
private theorem sized_at (bytes letters : Slice Std.U8) (a word : Std.Usize) (items : List (Std.U8 × Bytes)) (size more r : Bytes)
    (names : letters.val = items.map (·.1)) (there : bytes.val.drop a.val = size ++ (items.flatMap (·.2) ++ (more ++ r)))
    (tells : Leb false size (items.flatMap (·.2) ++ more).length) (valid : ∀ x ∈ items, Item word.val x) :
    ∃ f, sized bytes letters a word = ok (.Ok f) ∧ f.mode = .ExistingZ ∧
      f.cfi_at.val = a.val + (size ++ (items.flatMap (·.2) ++ more)).length ∧ Held (last (a.val + size.length) none items) f.encoding f.encoding_at := by
  have top := bytes.property
  have len := here_len (ds := size ++ (items.flatMap (·.2) ++ more)) ⟨r,by rw [there]; simp⟩
  obtain ⟨n,q,run,isn,isq⟩ := leb_at ⟨_,there⟩ tells
  have isn : n.val = (items.flatMap (·.2) ++ more).length := by exact_mod_cast isn
  simp only [List.length_append] at len isn ⊢
  have some_ : 0 < size.length := by
    rcases size with _ | _
    · cases tells
    · simp
  obtain ⟨t,conv,fit,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec n)
  obtain ⟨m,rfl,ism⟩ := fit (by omega)
  clear fit
  have there' : bytes.val.drop q.val = items.flatMap (·.2) ++ (more ++ r) := by rw [isq,← List.drop_drop,there,List.drop_left]
  obtain ⟨z,enc,ea,loop_,isz,held⟩ := data_at bytes letters word (more ++ r) items 0 q 0#u8 none none names (by omega) there' (by omega) valid rfl
  have add := Std.Usize.checked_add_bv_spec q m
  cases c : Std.Usize.checked_add q m with
  | none => rw [c] at add; simp only at add; omega
  | some e =>
  rw [c] at add
  have ise : e.val = q.val + m.val := add.2.1
  have in1 : ¬ z > e := by change ¬ e.val < z.val; omega
  have in2 : ¬ e > Slice.len bytes := by change ¬ (Slice.len bytes).val < e.val; rw [Slice.len_val]; change ¬ bytes.val.length < _; omega
  refine ⟨⟨.ExistingZ,a,q,e,e,enc,ea⟩,?_,rfl,by simp only; omega,by simp only; rw [← isq]; exact held⟩
  unfold sized data
  simp only [run,conv,c,lift,bind_ok,uncurry,goes,core.result.Result.map_err,core.option.Option.ok_or,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,loop_,in1,in2,ite_false]

/-- The parts of a CIE that says how its FDEs are encoded. -/
structure Parts where
  /-- The length and the marker of a CIE. -/
  start : Bytes
  version : Std.U8
  /-- Whether the size of the augmentation data is there. -/
  sized : Bool
  items : List (Std.U8 × Bytes)
  /-- The sizes of addresses and segments. -/
  sizes : Bytes
  code : Bytes
  align : Bytes
  register : Bytes
  size : Bytes
  /-- Data that no letter speaks of. -/
  more : Bytes
  cfi : Bytes

namespace Parts
def letters (p : Parts) : Bytes := (if p.sized then [122#u8] else []) ++ p.items.map (·.1)
def body (p : Parts) : Bytes := p.items.flatMap (·.2)
def factors (p : Parts) : Bytes := p.code ++ (p.align ++ p.register)
def bytes (p : Parts) : Bytes :=
  p.start ++ p.version :: (p.letters ++ 0#u8 :: (p.sizes ++ (p.factors ++ (p.size ++ (p.body ++ (p.more ++ p.cfi))))))
/-- Where the augmentation data starts. -/
def data (p : Parts) : Nat := 10 + p.letters.length + p.sizes.length + p.factors.length + p.size.length
/-- Where the call frame instructions start. -/
def instructions (p : Parts) : Nat := p.data + p.body.length + p.more.length
/-- Whether version 4 has the sizes of the target. -/
def fits (p : Parts) (word : Nat) : Prop := p.version = 4#u8 → p.sizes.map (·.val) = [word,0]

instance (p : Parts) (word : Nat) : Decidable (p.fits word) := inferInstanceAs (Decidable (_ → _))

/-- What the format asks of the parts. -/
structure Valid (p : Parts) (word : Nat) : Prop where
  start : p.start.length = 8
  items : ∀ x ∈ p.items, Item word x
  sizes : p.sizes.length = if p.version = 4#u8 then 2 else 0
  code : ∃ n, Leb false p.code n
  align : ∃ n, Leb true p.align n
  register : Register p.version p.register
  size : if p.sized then Leb false p.size (p.body ++ p.more).length else p.size = [] ∧ p.more = []
end Parts

private theorem letter {word : Nat} {x : Std.U8 × Bytes} (h : Item word x) : x.1 ≠ 0#u8 ∧ x.1 ≠ 122#u8 := by
  rcases h with ⟨h | h,_⟩ | ⟨h,_⟩ | ⟨h | h | h,_⟩ <;> rw [h] <;> decide

private theorem parse_exact (p : Parts) (bytes : Slice Std.U8) (word : Std.Usize) (is : bytes.val = p.bytes) (valid : p.Valid word.val)
    (o : Nat) (e : Std.U8) (found : last p.data none p.items = some (o,e)) :
    if p.fits word.val then ∃ f k, parse bytes word = ok (.Ok (some f)) ∧ f.mode = (if p.sized then .ExistingZ else .Unprefixed) ∧
      f.cfi_at.val = p.instructions ∧ f.encoding = e ∧ f.encoding_at = some k ∧ k.val = o
    else parse bytes word = ok (.Ok none) := by
  have top := bytes.property
  obtain ⟨start,vitems,vsizes,⟨_,vcode⟩,⟨_,valign⟩,vregister,vsize⟩ := valid
  have len : p.bytes.length = p.instructions + p.cfi.length := by
    simp only [Parts.bytes,Parts.instructions,Parts.data,List.length_append,List.length_cons]; omega
  have at8 : bytes.val.drop 8 = p.version :: (p.letters ++ 0#u8 :: (p.sizes ++ (p.factors ++ (p.size ++ (p.body ++ (p.more ++ p.cfi)))))) := by
    rw [is,Parts.bytes,List.drop_left' start]
  have at9 : bytes.val.drop 9 = p.letters ++ 0#u8 :: (p.sizes ++ (p.factors ++ (p.size ++ (p.body ++ (p.more ++ p.cfi))))) := by
    rw [show 9 = 8 + 1 from rfl,← List.drop_drop,at8]; rfl
  have eight : (8#usize : Std.Usize).val = 8 := by simp
  have nine : (9#usize : Std.Usize).val = 9 := by simp
  have version : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes 8#usize = ok (some p.version) := by
    have : bytes.val[8]? = some p.version := by rw [← List.head?_drop,at8]; rfl
    simp [core.slice.Slice.get,core.slice.index.Usize.get,this]
  have nz : ∀ x ∈ p.letters, x ≠ 0#u8 := by
    intro x hx
    rw [Parts.letters,List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · rw [List.mem_singleton] at hx; rw [hx]; decide
      · cases hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact (letter (vitems y hy)).1
  obtain ⟨z,ends,isz⟩ := terminator_at bytes _ p.letters 9#usize (by rw [nine]; exact at9) nz
  rw [nine] at isz
  obtain ⟨s,cut,iss,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨9#usize,z⟩ bytes
    (by change (9#usize : Std.Usize).val ≤ z.val; omega) (by change z.val ≤ bytes.val.length; rw [is,len,Parts.instructions,Parts.data]; omega))
  have iss : s.val = p.letters := by
    rw [iss,List.slice]
    change (bytes.val.drop (9#usize : Std.Usize).val).take (z.val - (9#usize : Std.Usize).val) = _
    rw [nine,at9,List.take_left' (by omega)]
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨9#usize,z⟩ = ok s := cut
  obtain ⟨a,add,wadd,isa⟩ := Straight.plusSize z 1#usize (by change z.val + 1 ≤ _; rw [is,len,Parts.instructions,Parts.data] at top; omega)
  have isa : a.val = 10 + p.letters.length := by change a.val = z.val + 1 at isa; omega
  have ata : bytes.val.drop a.val = p.sizes ++ (p.factors ++ (p.size ++ (p.body ++ (p.more ++ p.cfi)))) := by
    rw [show a.val = 9 + (p.letters.length + 1) by omega,← List.drop_drop,at9,← List.drop_drop,List.drop_left]; rfl
  obtain ⟨l,layout,isl⟩ := layout_at bytes a word p.version p.sizes _ ata vsizes
  have fits : p.fits word.val ↔ ¬ (p.version = 4#u8 ∧ p.sizes.map (·.val) ≠ [word.val,0]) := by
    unfold Parts.fits
    simp only [ne_eq,not_and,not_not]
  by_cases h : p.fits word.val
  case neg =>
    rw [ite_eq_left (not_not.mp (fun n => h (fits.mpr n)))] at isl
    rw [ite_eq_right h]
    subst isl
    unfold parse terminator
    simp only [version,ends,cut,add,wadd,lift,layout,bind_ok,goes,core.option.Option.ok_or]
  rw [ite_eq_right (fits.mp h)] at isl
  rw [ite_eq_left h]
  obtain ⟨b,rfl,isb⟩ := isl
  have atb : bytes.val.drop b.val = p.factors ++ (p.size ++ (p.body ++ (p.more ++ p.cfi))) := by rw [isb,← List.drop_drop,ata,List.drop_left]
  obtain ⟨c,run,isc⟩ := factors_at (bytes := bytes) (at_ := b) ⟨_,atb⟩ vcode valign vregister
  change c.val = b.val + p.factors.length at isc
  have atc : bytes.val.drop c.val = p.size ++ (p.body ++ (p.more ++ p.cfi)) := by rw [isc,← List.drop_drop,atb,List.drop_left]
  have held {enc : Std.U8} {ea : Option Std.Usize} (h : Held (last p.data none p.items) enc ea) : enc = e ∧ ∃ k, ea = some k ∧ k.val = o := by
    rw [found] at h
    cases ea with
    | none => cases h
    | some k => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl,k,rfl,rfl⟩
  have eq (x : Std.U8) : core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) (some x) (some 122#u8) = ok (decide (x = 122#u8)) := by
    simp [core.option.PartialEqOption.eq]
  cases big : p.sized with
  | true =>
    rw [big,ite_eq_left rfl] at vsize
    rw [Parts.letters,big,ite_eq_left rfl] at iss
    obtain ⟨t,rest,ist⟩ : ∃ t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s ⟨1#usize⟩ = ok t ∧
        t.val = p.items.map (·.1) := by
      obtain ⟨t,rest,ist⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨1#usize⟩ s
        (by change (1#usize : Std.Usize).val ≤ s.val.length; rw [iss]; simp))
      exact ⟨t,rest,by rw [ist.1,iss]; rfl⟩
    obtain ⟨f,run2,mode,cfi,say⟩ := sized_at bytes t c word p.items p.size p.more p.cfi ist atc vsize vitems
    rw [show c.val + p.size.length = p.data by rw [Parts.data]; omega] at say
    obtain ⟨ise,k,isk,isk'⟩ := held say
    refine ⟨f,k,?_,by rw [mode]; rfl,by rw [cfi]; simp only [Parts.instructions,Parts.data,Parts.body,List.length_append]; omega,ise,isk,isk'⟩
    unfold parse terminator
    simp only [version,ends,cut,add,wadd,lift,layout,bind_ok,goes,core.option.Option.ok_or,run,core.slice.Slice.first,iss,List.cons_append,List.head?_cons,eq,
      decide_true,ite_true,rest,run2]
  | false =>
    rw [big] at vsize
    obtain ⟨none1,none2⟩ : p.size = [] ∧ p.more = [] := vsize
    rw [none1,none2] at atc
    have dataAt : p.data = c.val := by rw [Parts.data,none1]; simp only [List.length_nil]; omega
    rw [Parts.letters,big] at iss
    have iss : s.val = p.items.map (·.1) := iss
    obtain ⟨q,enc,ea,run2,isq,say⟩ := data_at bytes s word p.cfi p.items 0 c 0#u8 none none iss (by omega) atc
      (by change bytes.val.length ≤ _ at top; rw [is,len,Parts.instructions]; omega) vitems rfl
    rw [← dataAt] at say
    obtain ⟨ise,k,isk,isk'⟩ := held say
    obtain ⟨x,t,items⟩ : ∃ x t, p.items = x :: t := by
      cases h : p.items with
      | nil => rw [h] at found; cases found
      | cons x t => exact ⟨x,t,rfl⟩
    have not_z : ¬ x.1 = 122#u8 := (letter (vitems x (by rw [items]; exact List.mem_cons_self))).2
    have full : core.slice.Slice.is_empty s = ok false := by
      simp [core.slice.Slice.is_empty,Slice.length,iss,items]
    refine ⟨⟨.Unprefixed,c,c,Slice.len bytes,q,enc,ea⟩,k,?_,rfl,by simp only [Parts.instructions,none2,List.length_nil]; rw [isq,dataAt]; rfl,ise,isk,isk'⟩
    unfold parse terminator data
    simp only [version,ends,cut,add,wadd,lift,layout,bind_ok,goes,core.option.Option.ok_or,run,core.slice.Slice.first,iss,items,List.map_cons,List.head?_cons,eq,
      not_z,decide_false,Bool.false_eq_true,ite_false,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run2,full,uncurry]

/-- The encoding is where the reader says it is. -/
private theorem last_here (e : Std.U8) (k : Nat) : ∀ (items : List (Std.U8 × Bytes)) (o : Nat) (f : Option (Nat × Std.U8)),
    last o f items = some (k,e) → f = some (k,e) ∨ ∃ i, k = o + i ∧ (items.flatMap (·.2))[i]? = some e := by
  intro items
  induction items with
  | nil => exact fun _ _ h => .inl h
  | cons x t ih =>
    intro o f h
    rcases ih _ _ h with h | ⟨i,isk,here⟩
    · split at h
      · refine .inr ⟨0,?_⟩
        cases d : x.2 with
        | nil => rw [d] at h; cases h
        | cons b r =>
          rw [d] at h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨rfl,by simp [d]⟩
      · exact .inl h
    · exact .inr ⟨x.2.length + i,by omega,by rw [List.flatMap_cons,List.getElem?_append_right (by omega)]; simpa using here⟩

/-- A record with a relative encoding `e` at `o`, zeros up to a whole number of words, and its new length in front. -/
def Rewritten (big : Bool) (old new : Bytes) (o : Nat) (e : Std.U8) : Prop :=
  let l := old.set o e ++ padding old.length
  number big (new.take 4) = l.length - 4 ∧ new.drop 4 = l.drop 4

/-- Only the encoding, the padding and the length change. A record is left alone when its sizes are not the target's or its encoding cannot be made relative.
Otherwise the converter reports every address in the instructions, or what is wrong with them. -/
theorem converted (p : Parts) (bytes : Slice Std.U8) (word : Std.Usize) (big : Bool) (is : bytes.val = p.bytes) (valid : p.Valid word.val)
    (small : word.val ≤ 8) (o : Nat) (e : Std.U8) (found : last p.data none p.items = some (o,e))
    (short : bytes.val.length ≤ 2 ^ 32) (room : bytes.val.length + 8 ≤ Std.Usize.max) :
    ∃ r, convert bytes word big = ok r ∧
      if p.fits word.val then
        match width word.val e with
        | none => r = .Ok none
        | some w =>
          match program bytes.val w (bytes.val.length - p.instructions) p.instructions with
          | (fs,none) => ∃ c, r = .Ok (some c) ∧ c.encoding.val = relative word.val e ∧ c.width.val = w ∧ c.record.width.val = w ∧
              c.record.signed = decide (relative word.val e / 8 % 2 = 1) ∧ c.augmentation = (if p.sized then .ExistingZ else .Unprefixed) ∧
              c.record.insertions.val = [] ∧ c.record.fields.val.map (·.val) = fs ∧ Rewritten big bytes.val c.record.bytes.val o c.encoding
          | (_,some k) => ∃ f, r = .Err f ∧ kind f = k
      else r = .Ok none := by
  have parsed := parse_exact p bytes word is valid o e found
  by_cases h : p.fits word.val
  case neg =>
    rw [ite_eq_right h] at parsed
    refine ⟨_,?_,by rw [ite_eq_right h]⟩
    unfold convert
    simp only [parsed,bind_ok,goes]
  rw [ite_eq_left h] at parsed
  simp only [ite_eq_left h]
  obtain ⟨f,k,run,mode,cfi,enc,ea,isk⟩ := parsed
  have way := conversion_exact e word
  cases ew : width word.val e with
  | none =>
    rw [ew] at way
    refine ⟨_,?_,rfl⟩
    unfold convert
    simp only [run,bind_ok,goes,enc,way]
  | some w =>
  rw [ew] at way
  obtain ⟨z,r,conv,isz,isr⟩ := way
  have shape : bytes.val.length = p.instructions + p.cfi.length := by
    rw [is]; simp only [Parts.bytes,Parts.instructions,Parts.data,List.length_append,List.length_cons,valid.start]; omega
  have dataAt : bytes.val.drop p.data = p.body ++ (p.more ++ p.cfi) := by
    rw [is,show p.bytes = (p.start ++ p.version :: (p.letters ++ 0#u8 :: (p.sizes ++ (p.factors ++ p.size)))) ++ (p.body ++ (p.more ++ p.cfi)) by
      simp [Parts.bytes]]
    exact List.drop_left' (by simp only [Parts.data,List.length_append,List.length_cons,valid.start]; omega)
  have inside : o < bytes.val.length := by
    rcases last_here e o _ _ _ found with h | ⟨i,rfl,here⟩
    · cases h
    · have := (List.getElem?_eq_some_iff.mp here).1
      change i < p.body.length at this
      simp only [Parts.instructions] at shape
      omega
  have narrow : z.val ≤ 8 := by
    rw [isz]
    unfold width at ew
    split at ew
    · cases ew
    · split at ew <;> cases ew <;> omega
  obtain ⟨v,copied,isv⟩ : ∃ v, alloc.slice.Slice.to_vec core.clone.CloneU8 bytes = ok v ∧ v.val = bytes.val := by
    obtain ⟨v,run,isv⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 bytes (fun _ _ => rfl))
    exact ⟨v,run,by rw [isv]; rfl⟩
  obtain ⟨⟨x0,back⟩,put,_,isback⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v k (by change k.val < v.val.length; rw [isv]; omega))
  have changed : (back r).val = bytes.val.set o r := by rw [isback]; simp [isv,isk]
  obtain ⟨g,walk,meaning⟩ := offsets_exact bytes f.cfi_at z (by omega) narrow room
  rw [cfi,isz] at meaning
  have signed : (r &&& 8#u8 != 0#u8) = decide (relative word.val e / 8 % 2 = 1) := by
    rw [← isr]
    exact Bool.eq_iff_iff.mpr ((bne_iff_ne.trans ((not_congr (same _ _)).trans (signs r.bv))).trans decide_eq_true_iff.symm)
  cases pr : program bytes.val w (bytes.val.length - p.instructions) p.instructions with
  | mk fs bad =>
  rw [pr] at meaning
  simp only [pr]
  cases bad with
  | some kd =>
    obtain ⟨err,rfl,isErr⟩ := meaning
    refine ⟨_,?_,err,rfl,isErr⟩
    unfold convert
    simp only [run,bind_ok,goes,stops,raises,enc,ea,conv,lift,copied,alloc.vec.Vec.index_mut_slice_index,put,uncurry,walk]
  | none =>
    obtain ⟨fields,rfl,isF⟩ := meaning
    obtain ⟨new,done_,front,tail⟩ := finish_exact (back r) big (by rw [changed,List.length_set]; have := valid.start; simp only [Parts.instructions,Parts.data] at shape; omega)
      (by rw [changed,List.length_set]; exact short) (by rw [changed,List.length_set]; exact room)
    refine ⟨_,?_,⟨⟨z,r &&& 8#u8 != 0#u8,new,alloc.vec.Vec.new _,fields⟩,r,f.mode,z⟩,rfl,isr,isz,isz,signed,mode,rfl,isF,?_⟩
    · unfold convert
      simp only [run,bind_ok,goes,enc,ea,conv,lift,copied,alloc.vec.Vec.index_mut_slice_index,put,uncurry,walk,done_]
    · simp only [Rewritten]
      rw [changed,List.length_set] at front tail
      exact ⟨front,tail⟩

#print axioms converted

end CieConvert
