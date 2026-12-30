import PeTlsAlignment
import Straight

/-! The alignment that Bald writes into the directory of thread-local data is enough for each section that it counts. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_tls_alignment bald_coff_types
namespace TlsAlignment
set_option linter.unusedSimpArgs false

private theorem got {α β} {r : Result α} {f : α → Result β} {y : β} (h : (do let x ← r; f x) = ok y) : ∃ x, r = ok x ∧ f x = ok y := by
  change Aeneas.Std.bind r f = ok y at h
  cases r with
  | ret a => exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
  | vis => simp at h
  | div => simp at h

private theorem step {α β} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | cont x' => loop body x' = ok y | done z => z = y := by
  rw [loop.eq_def] at h
  obtain ⟨c,run,h⟩ := got h
  refine ⟨c,run,?_⟩
  cases c with
  | cont x' => exact h
  | done z => simpa using h

private theorem next_none (lo hi : Std.Usize) (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val+1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ h)
  exact ⟨b.start,v,run⟩

/-- The alignment that characteristics ask for: 16 if they don't say. The largest is 8192, and 15 stands for no alignment. -/
def asked (ch : Nat) : Nat := if ch &&& 8 ≠ 0 then 1 else if ch/2^20%16 = 0 then 16 else min 8192 (2^(ch/2^20%16-1))

private theorem code (ch : Nat) : (ch &&& 15728640)/2^20 = ch/2^20%16 := by
  rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

theorem align_run (ch : Std.U32) : ∃ a, align_of_characteristics ch = ok a ∧ min 8192 a.val = asked ch.val ∧ ∃ k ≤ 14, a.val = 2^k := by
  unfold align_of_characteristics asked
  have pad : (ch &&& 8#u32).val = ch.val &&& 8 := by simp
  have mask : (ch &&& 15728640#u32).val = ch.val &&& 15728640 := by simp
  simp only [lift,bind_ok,IMAGE_SCN_TYPE_NO_PAD,IMAGE_SCN_ALIGN_MASK]
  by_cases h : ch.val &&& 8 = 0
  · have : ch &&& 8#u32 = 0#u32 := by scalar_tac
    simp only [this,h,bne_self_eq_false,Bool.false_eq_true,ite_false,ne_eq,not_true_eq_false]
    have down : (⟨(ch &&& 15728640#u32).bv >>> 20⟩ : Std.U32).val = ch.val/2^20%16 := by
      show ((ch &&& 15728640#u32).bv >>> 20).toNat = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,← code,← mask]
      rfl
    have shift : (ch &&& 15728640#u32) >>> 20#i32 = ok ⟨(ch &&& 15728640#u32).bv >>> 20⟩ := Straight.shr _ _ (by decide)
    have wrap : Std.U32.wrapping_shr (ch &&& 15728640#u32) (IScalar.hcast .U32 20#i32) = ⟨(ch &&& 15728640#u32).bv >>> 20⟩ := Straight.shrU32 _ _ (by decide)
    simp only [shift,wrap,bind_ok]
    generalize nib : (⟨(ch &&& 15728640#u32).bv >>> 20⟩ : Std.U32) = n at *
    have small : n.val < 16 := by rw [down]; exact Nat.mod_lt _ (by decide)
    rw [← down]
    by_cases zero : n = 0#u32
    · subst zero
      exact ⟨16#u64,by simp,by simp,4,by simp,by simp⟩
    · have some_ : n.val ≠ 0 := fun h => zero (by scalar_tac)
      simp only [zero,ite_false,some_]
      obtain ⟨j,sub,wsub,jv⟩ : ∃ j : Std.U32, n - 1#u32 = ok j ∧ Std.U32.wrapping_sub n 1#u32 = j ∧ j.val = n.val-1 := by
        obtain ⟨j,run,v,_⟩ := Straight.result (Std.U32.sub_spec (x := n) (y := 1#u32) (by scalar_tac))
        refine ⟨j,run,?_,by scalar_tac⟩
        apply UScalar.eq_of_val_eq
        rw [Std.U32.wrapping_sub_val_eq]
        scalar_tac
      have pow : 2^j.val ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
      have left : 1#u64 <<< j = ok ⟨(1#u64 : Std.U64).bv <<< j.val⟩ := Straight.shlBy _ _ (by show _ < 64; omega)
      have wleft : Std.U64.wrapping_shl 1#u64 j = ⟨(1#u64 : Std.U64).bv <<< j.val⟩ := Straight.shlU64By _ _ (by omega)
      have value : (⟨(1#u64 : Std.U64).bv <<< j.val⟩ : Std.U64).val = 2^j.val := by
        show ((1#64) <<< j.val).toNat = _
        rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
        exact (Nat.mod_eq_of_lt (by show 1*2^j.val < 2^64; omega)).trans (Nat.one_mul _)
      simp only [sub,wsub,left,wleft,bind_ok]
      exact ⟨_,rfl,by rw [value,jv],j.val,by omega,value⟩
  · have : ch &&& 8#u32 ≠ 0#u32 := fun e => h (by rw [← pad,e]; rfl)
    refine ⟨1#u64,by simp [this],by simp [h],0,by simp,by simp⟩

/-- A power of two that the format has, or zero. -/
def Fits (a : Nat) : Prop := a = 0 ∨ ∃ k ≤ 13, a = 2^k

private theorem covers_loop {T : Type} (inst : core.ops.function.Fn T Std.Usize (Option Std.U32)) (f : T) (n : Nat) : ∀ (i m : Std.Usize) (a r : Std.U64), m.val-i.val = n →
    (a.val = 0 ∨ ∃ k ≤ 14, a.val = 2^k) → (∀ j : Std.Usize, j.val < i.val → ∀ ch, inst.call f j = ok (some ch) → asked ch.val ≤ min 8192 a.val) →
    largest_loop inst ⟨i,m⟩ f a = ok r →
    (r.val = 0 ∨ ∃ k ≤ 14, r.val = 2^k) ∧ ∀ j : Std.Usize, j.val < m.val → ∀ ch, inst.call f j = ok (some ch) → asked ch.val ≤ min 8192 r.val := by
  induction n with
  | zero =>
    intro i m a r left power covers h
    unfold largest_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [largest_loop.body,next_none i m (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    simp only at h
    subst h
    exact ⟨power,fun j lt => covers j (by omega)⟩
  | succ n ih =>
    intro i m a r left power covers h
    unfold largest_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i m (by omega)
    simp only [largest_loop.body,next,bind_ok,uncurry_apply_pair] at run
    obtain ⟨o,ho,run⟩ := got run
    cases o with
    | none =>
      simp at run
      subst run
      refine ih j m a r (by clear power; omega) power (fun x lt ch hch => ?_) h
      by_cases old : x.val < i.val
      · exact covers x old ch hch
      · obtain rfl : x = i := by scalar_tac
        rw [ho] at hch; simp at hch
    | some ch0 =>
      obtain ⟨al,hal,is,k,le,pow⟩ := align_run ch0
      simp only [hal,bind_ok] at run
      by_cases more : a.val < al.val
      · rw [ite_eq_left (by scalar_tac)] at run
        simp at run
        subst run
        refine ih j m al r (by clear power pow; omega) (.inr ⟨k,le,pow⟩) (fun x lt ch hch => ?_) h
        by_cases old : x.val < i.val
        · have := covers x old ch hch; omega
        · obtain rfl : x = i := by scalar_tac
          rw [ho] at hch; simp at hch; subst hch; omega
      · rw [ite_eq_right (by scalar_tac)] at run
        simp at run
        subst run
        refine ih j m a r (by clear power; omega) power (fun x lt ch hch => ?_) h
        by_cases old : x.val < i.val
        · exact covers x old ch hch
        · obtain rfl : x = i := by scalar_tac
          rw [ho] at hch; simp at hch; subst hch; omega

/-- **Each section that counts is aligned well enough** by what `largest` gives for its object. -/
theorem largest_covers {T : Type} {inst : core.ops.function.Fn T Std.Usize (Option Std.U32)} {f : T} {count : Std.Usize} {a : Std.U64} (h : largest inst count f = ok a) :
    Fits a.val ∧ ∀ i : Std.Usize, i.val < count.val → ∀ ch, inst.call f i = ok (some ch) → asked ch.val ≤ a.val := by
  unfold largest at h
  obtain ⟨b,run,h⟩ := got h
  obtain ⟨power,covers⟩ := covers_loop inst f _ 0#usize count 0#u64 b rfl (.inl rfl) (fun j lt => absurd lt (by simp)) run
  have top : LARGEST.val = 8192 := by simp [LARGEST]
  have value : a.val = min 8192 b.val := by
    split at h <;> simp only [ok.injEq] at h <;> subst h <;> scalar_tac
  refine ⟨?_,fun i lt ch hch => by rw [value]; exact covers i lt ch hch⟩
  rw [value]
  rcases power with zero | ⟨k,le,is⟩
  · exact .inl (by omega)
  · refine .inr ⟨min 13 k,by omega,?_⟩
    rw [is]
    by_cases big : k ≤ 13
    · have : 2^k ≤ 2^13 := Nat.pow_le_pow_right (by decide) big
      rw [Nat.min_eq_right big]; omega
    · obtain rfl : k = 14 := by omega
      rfl

private theorem indexed {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y e
    simp at h
    subst h
    simpa using e

private theorem widest_loop (s : Slice Std.U64) (n : Nat) : ∀ (i m : Std.Usize) (a r : Std.U64), m.val = s.val.length → m.val-i.val = n → (a.val = 0 ∨ a ∈ s.val) →
    (∀ j < i.val, ∀ x, s.val[j]? = some x → x.val ≤ a.val) → characteristics_loop ⟨i,m⟩ s a = ok r → (r.val = 0 ∨ r ∈ s.val) ∧ ∀ x ∈ s.val, x.val ≤ r.val := by
  induction n with
  | zero =>
    intro i m a r mv left from_ covers h
    unfold characteristics_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [characteristics_loop.body,next_none i m (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    simp only at h
    subst h
    refine ⟨from_,fun x mem => ?_⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    exact covers j (by have := (List.getElem?_eq_some_iff.mp hj).1; omega) x hj
  | succ n ih =>
    intro i m a r mv left from_ covers h
    unfold characteristics_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i m (by omega)
    simp only [characteristics_loop.body,next,bind_ok,uncurry_apply_pair] at run
    obtain ⟨y,hy,run⟩ := got run
    have hy := indexed hy
    by_cases more : a.val < y.val
    · rw [ite_eq_left (by scalar_tac)] at run
      simp at run
      subst run
      refine ih j m y r mv (by omega) (.inr (List.mem_of_getElem? hy)) (fun k lt x hx => ?_) h
      by_cases old : k < i.val
      · have := covers k old x hx; omega
      · obtain rfl : k = i.val := by omega
        rw [hy] at hx; cases hx; omega
    · rw [ite_eq_right (by scalar_tac)] at run
      simp at run
      subst run
      refine ih j m a r mv (by omega) from_ (fun k lt x hx => ?_) h
      by_cases old : k < i.val
      · exact covers k old x hx
      · obtain rfl : k = i.val := by omega
        rw [hy] at hx; cases hx; omega

/-- **The directory asks for enough alignment** for all of `alignments`, and its other bits stay. The loader reads `2^k` from the code `k+1`. -/
theorem characteristics_cover {old c : Std.U32} {alignments : Slice Std.U64} (fits : ∀ a ∈ alignments.val, Fits a.val) (some_ : ∃ a ∈ alignments.val, a.val ≠ 0)
    (h : characteristics old alignments = ok c) : c.val%2^20 = old.val%2^20 ∧ ∃ k ≤ 13, c.val/2^20%16 = k+1 ∧ ∀ a ∈ alignments.val, a.val ≤ 2^k := by
  unfold characteristics at h
  obtain ⟨r,run,h⟩ := got h
  obtain ⟨from_,covers⟩ := widest_loop alignments _ 0#usize alignments.len 0#u64 r (by simp) rfl (.inl rfl) (fun j lt => absurd lt (by simp)) run
  obtain ⟨a,ha,ne⟩ := some_
  have pos : r.val ≠ 0 := by have := covers a ha; omega
  obtain ⟨k,le,is⟩ := (fits r (from_.resolve_left pos)).resolve_left pos
  have zeros : (core.num.U64.trailing_zeros r).val = k := by
    have : r = ⟨BitVec.ofNat 64 (2^k)⟩ := by
      apply UScalar.eq_of_val_eq
      rw [is]
      show _ = (BitVec.ofNat 64 (2^k)).toNat
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [this]
    clear * - le
    interval_cases k <;> decide +kernel
  have none_ : r ≠ 0#u64 := fun e => pos (by rw [e]; rfl)
  simp only [none_,ite_false,lift,bind_ok] at h
  obtain ⟨j,add,wadd,jv⟩ : ∃ j : Std.U32, core.num.U64.trailing_zeros r + 1#u32 = ok j ∧ Std.U32.wrapping_add (core.num.U64.trailing_zeros r) 1#u32 = j ∧ j.val = k+1 := by
    obtain ⟨j,run,v⟩ := Straight.result (Std.U32.add_spec (x := core.num.U64.trailing_zeros r) (y := 1#u32) (by scalar_tac))
    refine ⟨j,run,?_,by scalar_tac⟩
    apply UScalar.eq_of_val_eq
    rw [Std.U32.wrapping_add_val_eq]
    scalar_tac
  have left : j <<< 20#i32 = ok ⟨j.bv <<< 20⟩ := Straight.shl _ _ (by decide)
  have wleft : Std.U32.wrapping_shl j (IScalar.hcast .U32 20#i32) = ⟨j.bv <<< 20⟩ := Straight.shlU32 _ _ (by decide)
  have bits : (⟨j.bv <<< 20⟩ : Std.U32).val = (k+1)*2^20 := by
    show (j.bv <<< 20).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,show j.bv.toNat = k+1 from jv]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [add,wadd,left,wleft,bind_ok,ok.injEq] at h
  have value : c.val = (old.val &&& 4279238655) ||| (k+1)*2^20 := by
    have mask : (~~~IMAGE_SCN_ALIGN_MASK).val = 4279238655 := by rw [IMAGE_SCN_ALIGN_MASK]; decide +kernel
    rw [← h,UScalar.val_or,UScalar.val_and,bits,mask]
  refine ⟨?_,k,le,?_,fun a ha => is ▸ covers a ha⟩
  · rw [value,Nat.or_mod_two_pow,Nat.and_mod_two_pow,Nat.mul_mod_left,Nat.or_zero,show 4279238655%2^20 = 2^20-1 by norm_num,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]
  · rw [value,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_or_distrib,Nat.shiftRight_and_distrib,show (16 : Nat) = 2^4 from rfl,Nat.or_mod_two_pow,Nat.and_mod_two_pow,
      show 4279238655 >>> 20 % 2^4 = 0 by norm_num,Nat.and_zero,Nat.zero_or,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (by decide)]
    exact Nat.mod_eq_of_lt (by omega)

private theorem same_bytes : ∀ (a b : List Std.U8), a.length = b.length → List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (a.zip b) = ok (decide (a = b))
  | [], [], _ => rfl
  | [], _ :: _, len => by simp at len
  | _ :: _, [], len => by simp at len
  | x :: a, y :: b, len => by
    have ih := same_bytes a b (by simpa using len)
    rw [List.zip_cons_cons,List.allM_cons]
    by_cases e : x = y
    · simp [core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.eq,e,ih]
    · simp [core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.eq,e]
      rfl

/-- The names of thread-local sections. -/
theorem named_tls {n : Slice Std.U8} (h : n.val = [46#u8,116#u8,108#u8,115#u8] ∨ ∃ x, n.val = [46#u8,116#u8,108#u8,115#u8,36#u8] ++ x) :
    bald_coff_types.section_family.is_tls n = ok true := by
  unfold bald_coff_types.section_family.is_tls
  have first : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n (Array.make 4#usize [46#u8,116#u8,108#u8,115#u8]) = ok (decide (n.val = [46#u8,116#u8,108#u8,115#u8])) := by
    have made : (Array.make 4#usize [46#u8,116#u8,108#u8,115#u8]).val = [46#u8,116#u8,108#u8,115#u8] := by simp [Array.make]
    unfold core.array.equality.SliceArray.eq
    rw [made]
    split
    · rename_i len; exact same_bytes _ _ len
    · rename_i len; exact congrArg ok (decide_eq_false fun h => len (by rw [h])).symm
  rw [first]
  rcases h with h | ⟨x,h⟩
  · simp [h]
  · have made : (Array.make 5#usize [46#u8,116#u8,108#u8,115#u8,36#u8]).to_slice.val = [46#u8,116#u8,108#u8,115#u8,36#u8] := by simp [Array.make]
    simp [h,lift,core.slice.Slice.starts_with_u8,made]

/-- **No thread-local section of an object is left out.** Section `i` is one, and the image has it. -/
theorem placed_covers {P N : Type} {place : core.ops.function.Fn P Std.Usize bald_pe_write_plan.Placement} {title : core.ops.function.Fn N Std.Usize (Slice Std.U8)}
    {sections : Slice bald_coff_types.SectionHeader} {count : Std.Usize} {p : P} {n : N} {a : Std.U64} (h : placed place title sections count p n = ok a)
    {i : Std.Usize} {at_ : bald_pe_write_plan.Placement} {name1 : Slice Std.U8} {header : bald_coff_types.SectionHeader} (inside : i.val < count.val)
    (there : sections.val[i.val]? = some header) (hp : place.call p i = ok at_) (kept : at_.disposition = .Retained) (own : at_.folded = false)
    (hn : title.call n i = ok name1) (tls : bald_coff_types.section_family.is_tls name1 = ok true) : Fits a.val ∧ asked header.characteristics.val ≤ a.val := by
  unfold placed at h
  obtain ⟨c,hc,h⟩ := got h
  obtain ⟨fits,covers⟩ := largest_covers h
  have lt : i.val < sections.val.length := (List.getElem?_eq_some_iff.mp there).1
  refine ⟨fits,covers i ?_ _ ?_⟩
  · split at hc <;> simp only [ok.injEq] at hc <;> subst hc <;> scalar_tac
  · show placed.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call place title (p,n,sections) i = _
    have drop : bald_pe_write_plan.Placement.dropped at_ = ok false := by
      unfold bald_pe_write_plan.Placement.dropped
      rw [kept]
      simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq,
        bald_pe_write_plan.Disposition.read_discriminant,lift]
    unfold placed.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call
    obtain ⟨x,hx,is⟩ := Straight.result (Slice.index_usize_spec sections i lt)
    have : x = header := by rw [is]; exact (List.getElem?_eq_some_iff.mp there).2
    simp [hp,drop,own,hn,tls,hx,this]

#print axioms largest_covers
#print axioms placed_covers
#print axioms characteristics_cover
end TlsAlignment
