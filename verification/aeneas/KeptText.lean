import SectionHints
import Straight

/-! The output of a text section, and what its hint says about it. -/
open Aeneas Aeneas.Std Result
open bald_section_hints
namespace KeptText
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Bytes := List Std.U8

theorem slices (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
  exact ⟨fun h => List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h,fun h => by rw [h]⟩

theorem starts (s p : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 s p = ok (p.val.isPrefixOf s.val) := by
  unfold core.slice.Slice.starts_with
  have iff : p.val.isPrefixOf s.val = decide (p.val = s.val.take p.val.length) := by
    rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_iff,List.prefix_iff_eq_take]
  split
  · rw [slices,iff,Slice.from_val]
  · rename_i h
    rw [iff]
    have : ¬ p.val = s.val.take p.val.length := fun e => h (by have := congrArg List.length e; simp only [List.length_take] at this; simp only [Slice.length]; omega)
    simp [this]

theorem byte (s : Slice Std.U8) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get,core.slice.index.Usize.get]

theorem options (a b : Option Std.U8) :
    core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [core.option.PartialEqOption.eq,core.cmp.PartialEqU8,core.cmp.PartialEqShared]

/-- Whether a name is a prefix or continues it after a dot. -/
def under : Bytes → Bytes → Bool
  | [],[] => true
  | [],b :: _ => decide (b = 46#u8)
  | _ :: _,[] => false
  | a :: p,b :: n => decide (a = b) && under p n

/-- The part of a suffix before its first dot. -/
def part : Bytes → Bytes
  | [] => []
  | b :: n => if b = 46#u8 then [] else b :: part n

theorem under_eq : ∀ p n : Bytes, under p n = (p.isPrefixOf n && match n[p.length]? with | none => true | some b => decide (b = 46#u8))
  | [],[] => rfl
  | [],_ :: _ => rfl
  | _ :: _,[] => rfl
  | a :: p,b :: n => by
    rw [under,under_eq p n,List.isPrefixOf_cons_cons,List.length_cons,List.getElem?_cons_succ,Bool.and_assoc]
    congr 1
    rw [Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq]

theorem under_part : ∀ (p : Bytes), 46#u8 ∉ p → ∀ n, under p n = decide (part n = p)
  | [],_,[] => rfl
  | [],_,b :: n => by by_cases d : b = 46#u8 <;> simp only [under,part,d,ite_true,ite_false,decide_true,decide_false,reduceCtorEq]
  | _ :: _,_,[] => rfl
  | a :: p,h,b :: n => by
    have ne : a ≠ 46#u8 := fun e => h (by rw [e]; exact List.mem_cons_self)
    rw [under,under_part p (fun m => h (List.mem_cons_of_mem _ m)) n,part]
    by_cases e : a = b
    · subst e; simp only [ne,ite_false,decide_true,Bool.true_and,List.cons.injEq,true_and]
    · by_cases d : b = 46#u8 <;> simp only [d,e,ne,ite_true,ite_false,decide_false,Bool.false_and,List.cons.injEq,Ne.symm e,false_and,reduceCtorEq]

private theorem longer (p n : Bytes) (pre : p.isPrefixOf n = true) (ne : n ≠ p) : p.length < n.length := by
  rw [List.isPrefixOf_iff_prefix] at pre
  exact Nat.lt_of_le_of_ne pre.length_le (fun e => ne (pre.eq_of_length e).symm)

private theorem whole (p : Bytes) : under p p = true := by rw [under_eq]; simp

theorem input_prefix (n p : Slice Std.U8) : bald_layout_bin_names.section_prefix n p = ok (under p.val n.val) := by
  unfold bald_layout_bin_names.section_prefix
  rw [slices]
  by_cases same : n.val = p.val
  · simp only [same,whole,decide_true,bind_ok,bind_tc_ok,ite_true]
  · simp only [same,decide_false,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    rw [under_eq]
    cases pre : p.val.isPrefixOf n.val with
    | true =>
      have lt := longer _ _ pre same
      have gt : Slice.len n > Slice.len p := by show (Slice.len p).val < (Slice.len n).val; simpa [Slice.length] using lt
      have at_ : n.val[p.val.length]? = some n.val[p.val.length] := List.getElem?_eq_getElem lt
      have len : (Slice.len p).val = p.val.length := by simp [Slice.length]
      have read : Slice.index_usize n (Slice.len p) = ok n.val[p.val.length] := by
        unfold Slice.index_usize
        simp only [Slice.getElem?_Usize_eq,len,at_]
      simp only [gt,ite_true,starts,pre,bind_ok,bind_tc_ok,read,at_,Bool.true_and]
    | false =>
      split
      · simp only [starts,pre,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,Bool.false_and]
      · rfl

theorem output_prefix (n p : Slice Std.U8) : bald_layout_default_names.section_prefix n p = ok (under p.val n.val) := by
  unfold bald_layout_default_names.section_prefix
  rw [slices]
  by_cases same : n.val = p.val
  · simp only [same,whole,decide_true,bind_ok,bind_tc_ok,ite_true]
  · simp only [same,decide_false,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,starts]
    rw [under_eq]
    cases pre : p.val.isPrefixOf n.val with
    | true =>
      have lt := longer _ _ pre same
      have len : (Slice.len p).val = p.val.length := by simp [Slice.length]
      simp only [ite_true,byte,options,len,List.getElem?_eq_getElem lt,bind_ok,bind_tc_ok,Option.some.injEq,Bool.true_and]
    | false => simp only [Bool.false_eq_true,ite_false,Bool.false_and]

def hot : Bytes := [104#u8,111#u8,116#u8]
def unknown : Bytes := [117#u8,110#u8,107#u8,110#u8,111#u8,119#u8,110#u8]
def unlikely : Bytes := [117#u8,110#u8,108#u8,105#u8,107#u8,101#u8,108#u8,121#u8]
def startup : Bytes := [115#u8,116#u8,97#u8,114#u8,116#u8,117#u8,112#u8]
def exit : Bytes := [101#u8,120#u8,105#u8,116#u8]
def splitted : Bytes := [115#u8,112#u8,108#u8,105#u8,116#u8]

/-- The parts that keep an output of their own. -/
def stems : List Bytes := [hot,unknown,unlikely,startup,exit,splitted]

/-- The place of a part among the stems, from one, or zero. -/
def group (c : Bytes) : Std.U8 :=
  if c = hot then 1#u8 else if c = unknown then 2#u8 else if c = unlikely then 3#u8
  else if c = startup then 4#u8 else if c = exit then 5#u8 else if c = splitted then 6#u8 else 0#u8

private theorem second (c : Std.U8) : ∀ (t : Bytes) (k : Bytes), part t = c :: k → t[0]? = some c
  | [],k,h => by simp [part] at h
  | b :: t,k,h => by
    by_cases d : b = 46#u8
    · rw [part,d] at h; simp at h
    · simp only [part,d,ite_false,List.cons.injEq] at h
      simp [h.1]

private theorem third (c d : Std.U8) : ∀ (t : Bytes) (k : Bytes), part t = d :: c :: k → t[1]? = some c
  | [],k,h => by simp [part] at h
  | b :: t,k,h => by
    by_cases e : b = 46#u8
    · rw [part,e] at h; simp at h
    · simp only [part,e,ite_false,List.cons.injEq] at h
      rw [List.getElem?_cons_succ]
      exact second c t k h.2

private theorem picked {x p : Bytes} {r : Std.U8} (is : group p = r) (other : x ≠ p → group x = 0#u8) :
    (if decide (x = p) = true then ok r else ok 0#u8) = ok (group x) := by
  by_cases h : x = p
  · rw [h,is]; simp
  · simp only [h,decide_false,Bool.false_eq_true,ite_false,other h]

theorem group_exact (s : Slice Std.U8) : bald_layout_bin_names.kept_text_group s = ok (group (part s.val)) := by
  unfold bald_layout_bin_names.kept_text_group
  have first : core.slice.Slice.first s = ok s.val.head? := by
    simp [core.slice.Slice.first]
  rw [first]
  have stem (p : Slice Std.U8) (h : 46#u8 ∉ p.val) : bald_layout_bin_names.section_prefix s p = ok (decide (part s.val = p.val)) := by
    rw [input_prefix,under_part _ h]
  cases v : s.val with
  | nil => simp only [List.head?_nil,bind_ok,bind_tc_ok]; rfl
  | cons a t =>
    simp only [List.head?_cons,bind_ok,bind_tc_ok]
    rw [v] at stem
    have headed : a ≠ 46#u8 → part (a :: t) = a :: part t := fun h => by rw [part,ite_eq_right h]
    have dotted : a = 46#u8 → part (a :: t) = [] := fun h => by rw [part,ite_eq_left h]
    generalize part (a :: t) = w at stem headed dotted ⊢
    split
    · have hd : w = 104#u8 :: part t := headed (by decide)
      simp only [lift,bind_ok,bind_tc_ok]
      rw [stem _ (by decide)]
      simp only [bind_ok,bind_tc_ok]
      refine picked (p := hot) (r := 1#u8) (by decide) fun h => ?_
      unfold group
      rw [ite_eq_right h,hd]
      simp [unknown,unlikely,startup,exit,splitted]
    · have hd : w = 117#u8 :: part t := headed (by decide)
      have two : (2#usize).val = 1 + 1 := rfl
      simp only [byte,options,v,two,List.getElem?_cons_succ,bind_ok,bind_tc_ok]
      by_cases k : t[1]? = some 107#u8
      · simp only [k,decide_true,ite_true,lift,uncurry,bind_ok,bind_tc_ok]
        rw [stem _ (by decide)]
        simp only [bind_ok,bind_tc_ok]
        refine picked (p := unknown) (r := 2#u8) (by decide) fun h => ?_
        have h2 : w ≠ unlikely := fun e => by
          rw [hd] at e
          have := third _ _ t _ (List.cons.inj e).2
          rw [k] at this
          exact absurd (Option.some.inj this) (by decide)
        unfold group
        rw [ite_eq_right h,ite_eq_right h2,hd]
        simp [hot,startup,exit,splitted]
      · simp only [k,decide_false,Bool.false_eq_true,ite_false,lift,uncurry,bind_ok,bind_tc_ok]
        rw [stem _ (by decide)]
        simp only [bind_ok,bind_tc_ok]
        refine picked (p := unlikely) (r := 3#u8) (by decide) fun h => ?_
        have h2 : w ≠ unknown := fun e => by
          rw [hd] at e
          exact k (third _ _ t _ (List.cons.inj e).2)
        unfold group
        rw [ite_eq_right h,ite_eq_right h2,hd]
        simp [hot,startup,exit,splitted]
    · have hd : w = 115#u8 :: part t := headed (by decide)
      have one : (1#usize).val = 0 + 1 := rfl
      simp only [byte,options,v,one,List.getElem?_cons_succ,bind_ok,bind_tc_ok]
      by_cases k : t[0]? = some 116#u8
      · simp only [k,decide_true,ite_true,lift,uncurry,bind_ok,bind_tc_ok]
        rw [stem _ (by decide)]
        simp only [bind_ok,bind_tc_ok]
        refine picked (p := startup) (r := 4#u8) (by decide) fun h => ?_
        have h2 : w ≠ splitted := fun e => by
          rw [hd] at e
          have := second _ t _ (List.cons.inj e).2
          rw [k] at this
          exact absurd (Option.some.inj this) (by decide)
        unfold group
        rw [ite_eq_right h,ite_eq_right h2,hd]
        simp [hot,unknown,unlikely,exit]
      · simp only [k,decide_false,Bool.false_eq_true,ite_false,lift,uncurry,bind_ok,bind_tc_ok]
        rw [stem _ (by decide)]
        simp only [bind_ok,bind_tc_ok]
        refine picked (p := splitted) (r := 6#u8) (by decide) fun h => ?_
        have h2 : w ≠ startup := fun e => by
          rw [hd] at e
          exact k (second _ t _ (List.cons.inj e).2)
        unfold group
        rw [ite_eq_right h,ite_eq_right h2,hd]
        simp [hot,unknown,unlikely,exit]
    · have hd : w = 101#u8 :: part t := headed (by decide)
      simp only [lift,bind_ok,bind_tc_ok]
      rw [stem _ (by decide)]
      simp only [bind_ok,bind_tc_ok]
      refine picked (p := exit) (r := 5#u8) (by decide) fun h => ?_
      unfold group
      rw [ite_eq_right h,hd]
      simp [hot,unknown,unlikely,startup,splitted]
    · rename_i h1 h2 h3 h4
      by_cases d : a = 46#u8
      · rw [dotted d]; rfl
      · rw [headed d]
        simp only [group,hot,unknown,unlikely,startup,exit,splitted,List.cons.injEq,
          show a ≠ 104#u8 from h1,show a ≠ 117#u8 from h2,show a ≠ 115#u8 from h3,show a ≠ 101#u8 from h4,false_and,ite_false]

def text : Bytes := [46#u8,116#u8,101#u8,120#u8,116#u8]
def large : Bytes := [46#u8,108#u8,116#u8,101#u8,120#u8,116#u8]

/-- A name is a base alone, or the base with a dot and any bytes. -/
def spell (base : Bytes) : Option Bytes → Bytes
  | none => base
  | some r => base ++ 46#u8 :: r

/-- The part after the base that gets an output of its own. -/
def kept (tail : Option Bytes) : Option Bytes := tail.bind fun r => if part r ∈ stems then some (part r) else none

/-- The output of a text section: its base, or with the option on also a kept part. -/
def output (base : Bytes) (keep : Bool) (tail : Option Bytes) : Bytes := spell base (if keep then kept tail else none)

theorem stripped {n : Std.Usize} (s : Slice Std.U8) (p : Array Std.U8 n) (r : Bytes) (h : s.val = p.val ++ r) :
    ∃ rest, core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 n) core.cmp.PartialEqU8 s p = ok (some rest) ∧ rest.val = r := by
  unfold core.slice.Slice.strip_prefix
  have len : p.to_slice.length = p.val.length := by simp [Slice.length]
  have le : p.to_slice.length ≤ s.length := by
    rw [len]
    show p.val.length ≤ s.val.length
    rw [h,List.length_append]; omega
  simp only [Array.Insts.CoreSliceSlicePattern,Array.Insts.CoreSliceSlicePattern.as_slice,bind_ok,bind_tc_ok,le,ite_true,Slice.cutAt,slices,Slice.from_val]
  have same : s.val.take p.to_slice.length = p.to_slice.val := by rw [len,h,List.take_left]; simp
  simp only [same,decide_true,bind_ok,bind_tc_ok,ite_true]
  exact ⟨_,rfl,by rw [Slice.from_val,len,h,List.drop_left]⟩

theorem unstripped {n : Std.Usize} (s : Slice Std.U8) (p : Array Std.U8 n) (h : s.val.length < p.val.length) :
    core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 n) core.cmp.PartialEqU8 s p = ok none := by
  unfold core.slice.Slice.strip_prefix
  have lt : ¬ p.to_slice.length ≤ s.length := by
    have len : p.to_slice.length = p.val.length := by simp [Slice.length]
    rw [len]
    show ¬ p.val.length ≤ s.val.length
    omega
  simp only [Array.Insts.CoreSliceSlicePattern,Array.Insts.CoreSliceSlicePattern.as_slice,bind_ok,bind_tc_ok,lt,ite_false]

theorem group_kept (c : Bytes) (h : c ∈ stems) : group c ≠ 0#u8 := by
  simp only [stems,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem group_zero (c : Bytes) (h : c ∉ stems) : group c = 0#u8 := by
  simp only [stems,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  simp only [group,h,ite_false]

private theorem text_place (i : Nat) (h : i < 6) (u : Std.U8) (e : u.val = i) :
    ∃ x, core.option.Option.map bald_layout_bin_names.kept_text_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleU8Shared1SliceU8 (some u) () = ok (some x) ∧ x.val = spell text stems[i]? := by
  have at_ : (UScalar.cast .Usize u : Std.Usize).val = i := by rw [U8.cast_Usize_val_eq,e]
  have lt : (UScalar.cast .Usize u : Std.Usize).val < bald_layout_bin_names.kept_text_prefix.KEPT.length := by rw [at_]; simpa [Array.length] using h
  obtain ⟨x,run,val⟩ := Straight.result (Array.index_usize_spec _ _ lt)
  refine ⟨x,?_,?_⟩
  · simp only [core.option.Option.map,bald_layout_bin_names.kept_text_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleU8Shared1SliceU8,
      bald_layout_bin_names.kept_text_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleU8Shared1SliceU8.call_once,lift,bind_ok,bind_tc_ok,run]
  · rw [val]
    simp only [at_]
    unfold bald_layout_bin_names.kept_text_prefix.KEPT
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem kept_exact (s : Slice Std.U8) (tail : Option Bytes) (h : s.val = spell text tail) :
    ∃ o, bald_layout_bin_names.kept_text_prefix s = ok o ∧ o.map (·.val) = (kept tail).map (fun p => spell text (some p)) := by
  unfold bald_layout_bin_names.kept_text_prefix
  cases tail with
  | none =>
    rw [unstripped _ _ (by rw [h]; decide)]
    simp only [core.option.Try.branch,bind_ok,bind_tc_ok,core.option.FromResidual.from_residual]
    exact ⟨none,rfl,rfl⟩
  | some r =>
    obtain ⟨rest,run,val⟩ := stripped s (Array.make 6#usize [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8]) r (by rw [h]; rfl)
    rw [run]
    simp only [core.option.Try.branch,bind_ok,bind_tc_ok,group_exact,val,lift]
    by_cases m : part r ∈ stems
    · have k : kept (some r) = some (part r) := by simp only [kept,Option.bind_some,m,ite_true]
      rw [k]
      generalize part r = c at m
      simp only [stems,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨x,run,val⟩ := text_place 0 (by decide) 0#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := text_place 1 (by decide) 1#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := text_place 2 (by decide) 2#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := text_place 3 (by decide) 3#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := text_place 4 (by decide) 4#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := text_place 5 (by decide) 5#u8 rfl
        exact ⟨_,run,congrArg some val⟩
    · have k : kept (some r) = none := by simp only [kept,Option.bind_some,m,ite_false]
      rw [k,group_zero _ m]
      exact ⟨none,rfl,rfl⟩

private theorem large_place (i : Nat) (h : i < 6) (u : Std.U8) (e : u.val = i) :
    ∃ x, core.option.Option.map bald_layout_bin_names.kept_large_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleU8Shared1SliceU8 (some u) () = ok (some x) ∧ x.val = spell large stems[i]? := by
  have at_ : (UScalar.cast .Usize u : Std.Usize).val = i := by rw [U8.cast_Usize_val_eq,e]
  have lt : (UScalar.cast .Usize u : Std.Usize).val < bald_layout_bin_names.kept_large_prefix.KEPT.length := by rw [at_]; simpa [Array.length] using h
  obtain ⟨x,run,val⟩ := Straight.result (Array.index_usize_spec _ _ lt)
  refine ⟨x,?_,?_⟩
  · simp only [core.option.Option.map,bald_layout_bin_names.kept_large_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleU8Shared1SliceU8,
      bald_layout_bin_names.kept_large_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleU8Shared1SliceU8.call_once,lift,bind_ok,bind_tc_ok,run]
  · rw [val]
    simp only [at_]
    unfold bald_layout_bin_names.kept_large_prefix.KEPT
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem kept_large_exact (s : Slice Std.U8) (tail : Option Bytes) (h : s.val = spell large tail) :
    ∃ o, bald_layout_bin_names.kept_large_prefix s = ok o ∧ o.map (·.val) = (kept tail).map (fun p => spell large (some p)) := by
  unfold bald_layout_bin_names.kept_large_prefix
  cases tail with
  | none =>
    rw [unstripped _ _ (by rw [h]; decide)]
    simp only [core.option.Try.branch,bind_ok,bind_tc_ok,core.option.FromResidual.from_residual]
    exact ⟨none,rfl,rfl⟩
  | some r =>
    obtain ⟨rest,run,val⟩ := stripped s (Array.make 7#usize [46#u8,108#u8,116#u8,101#u8,120#u8,116#u8,46#u8]) r (by rw [h]; rfl)
    rw [run]
    simp only [core.option.Try.branch,bind_ok,bind_tc_ok,group_exact,val,lift]
    by_cases m : part r ∈ stems
    · have k : kept (some r) = some (part r) := by simp only [kept,Option.bind_some,m,ite_true]
      rw [k]
      generalize part r = c at m
      simp only [stems,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨x,run,val⟩ := large_place 0 (by decide) 0#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := large_place 1 (by decide) 1#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := large_place 2 (by decide) 2#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := large_place 3 (by decide) 3#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := large_place 4 (by decide) 4#u8 rfl
        exact ⟨_,run,congrArg some val⟩
      · obtain ⟨x,run,val⟩ := large_place 5 (by decide) 5#u8 rfl
        exact ⟨_,run,congrArg some val⟩
    · have k : kept (some r) = none := by simp only [kept,Option.bind_some,m,ite_false]
      rw [k,group_zero _ m]
      exact ⟨none,rfl,rfl⟩

private theorem all_equal : ∀ a b : Bytes, a.length = b.length →
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (a.zip b) = (ok (decide (a = b)) : Result Bool)
  | [],[],_ => rfl
  | x :: a,y :: b,h => by
    simp only [List.length_cons,Nat.succ.injEq] at h
    simp [all_equal a b h]
    split <;> simp_all; rfl

theorem arrays {n : Std.Usize} (s : Slice Std.U8) (a : Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · rename_i h; exact all_equal _ _ h
  · rename_i h
    have : ¬ s.val = a.val := fun e => h (congrArg List.length e)
    simp [this]

/-- What every spelling of the two bases shares. -/
structure Opens (s : Slice Std.U8) (c : Std.U8) : Prop where
  second : s.val[1]? = some c
  plain : ∀ p : Bytes, p[1]? ≠ some c → 2 ≤ p.length → p.isPrefixOf s.val = false

theorem opens (s : Slice Std.U8) (a c : Std.U8) (r : Bytes) (h : s.val = a :: c :: r) : Opens s c := by
  refine ⟨by rw [h]; rfl,fun p ne len => ?_⟩
  match p,len with
  | x :: y :: p,_ =>
    have : ¬ y = c := fun e => ne (by rw [e]; rfl)
    rw [h]
    simp only [List.isPrefixOf_cons_cons,beq_false_of_ne this,Bool.false_and,Bool.and_false]

theorem spelled (base r : Bytes) (a c : Std.U8) (h : base = a :: c :: r) (tail : Option Bytes) : ∃ t, spell base tail = a :: c :: t := by
  subst h; cases tail <;> exact ⟨_,rfl⟩

theorem spell_under (base : Bytes) (tail : Option Bytes) : under base (spell base tail) = true := by
  cases tail with
  | none => exact whole base
  | some r => rw [under_eq]; simp [spell]

theorem Opens.apart {s c} (o : Opens s c) (p : Bytes) (ne : p[1]? ≠ some c) (len : 2 ≤ p.length) : under p s.val = false := by
  rw [under_eq,o.plain p ne len]; rfl

theorem legacy_none (obj : Str) (s : Slice Std.U8) (c : Std.U8) (o : Opens s c) (h1 : c ≠ 99#u8) (h2 : c ≠ 100#u8) :
    bald_layout_bin_names.folded_legacy_name obj s = ok none := by
  unfold bald_layout_bin_names.folded_legacy_name
  have one : (1#usize).val = 1 := rfl
  simp only [byte,one,o.second,bind_ok,bind_tc_ok]
  split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

theorem default_text (s : Slice Std.U8) (tail : Option Bytes) (h : s.val = spell text tail) :
    ∃ r, bald_layout_default_names.output_name s = ok r ∧ r.val = text := by
  unfold bald_layout_default_names.output_name
  have big : ¬ s.val = [76#u8,65#u8,82#u8,71#u8,69#u8,95#u8,67#u8,79#u8,77#u8,77#u8,79#u8,78#u8] := by
    obtain ⟨t,e⟩ := spelled text _ _ _ rfl tail
    rw [h,e]; simp
  have at_ : s.val[(1#usize).val]? = some 116#u8 := by
    obtain ⟨t,e⟩ := spelled text _ _ _ rfl tail
    rw [h,e]; rfl
  have it : (Array.to_slice bald_layout_default_names.OUTPUT.text).val = text := by unfold bald_layout_default_names.OUTPUT; rfl
  have big' : decide (s.val = (Array.make 12#usize [76#u8,65#u8,82#u8,71#u8,69#u8,95#u8,67#u8,79#u8,77#u8,77#u8,79#u8,78#u8]).val) = false := decide_eq_false big
  have collected : bald_layout_default_names.collector s = ok (some .Text) := by
    unfold bald_layout_default_names.collector
    rw [arrays,big']
    simp only [byte,at_,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,lift,output_prefix]
    rw [it,h,spell_under]
    rfl
  have index : (IScalar.hcast .Usize (Aeneas.Std.Discriminant.read_discriminant bald_layout_default_names.Collected.Text) : Std.Usize).val = 0 := by
    simp [Discriminant.read_discriminant,bald_layout_default_names.Collected.read_discriminant,IScalar.hcast_val_eq]
  have head : bald_layout_default_names.COLLECTED.val[0]? = some (Array.to_slice bald_layout_default_names.OUTPUT.text) := by
    unfold bald_layout_default_names.COLLECTED; rfl
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp head
  obtain ⟨r,run,val⟩ := Straight.result (Array.index_usize_spec bald_layout_default_names.COLLECTED _ (show _ < _ by rw [index]; exact lt))
  simp only [collected,bind_ok,bind_tc_ok]
  refine ⟨r,?_,?_⟩
  · unfold bald_layout_default_names.Collected.name
    simpa only [lift,bind_ok,bind_tc_ok] using run
  · rw [val]; simp only [index,e,it]

theorem small_none (s : Slice Std.U8) (c : Std.U8) (o : Opens s c) (h : c = 116#u8 ∨ c = 108#u8) :
    ∀ p : Bytes, p[1]? = some 103#u8 → 2 ≤ p.length → p.isPrefixOf s.val = false := by
  intro p e l
  refine o.plain p ?_ l
  rw [e]; rcases h with rfl | rfl <;> decide

/-- Every link that names outputs as LLD does. -/
theorem orphan_text (obj : Str) (s : Slice Std.U8) (tail : Option Bytes) (keep : Bool) (h : s.val = spell text tail) :
    ∃ r, bald_layout_bin_names.orphan_output_name obj s keep true = ok r ∧ r.val = output text keep tail := by
  obtain ⟨t,e⟩ := spelled text _ _ _ rfl tail
  have o := opens s _ _ t (h.trans e)
  have one : (1#usize).val = 1 := rfl
  obtain ⟨d,drun,dval⟩ := default_text s tail h
  have base : bald_layout_bin_names.output_name_from obj s = ok d := by
    unfold bald_layout_bin_names.output_name_from bald_layout_bin_names.output_name
    simp only [legacy_none obj s _ o (by decide) (by decide),bind_ok,bind_tc_ok,drun]
  have special : bald_layout_bin_names.lld_output_name s keep = ok none := by
    unfold bald_layout_bin_names.lld_output_name
    simp only [byte,one,o.second,bind_ok,bind_tc_ok]
    rfl
  unfold bald_layout_bin_names.orphan_output_name
  simp only [ite_true,bind_ok,bind_tc_ok,special,base]
  cases keep with
  | false => exact ⟨d,rfl,dval⟩
  | true =>
    obtain ⟨k,run,val⟩ := kept_exact s tail h
    simp only [ite_true,run,bind_ok,bind_tc_ok]
    cases k with
    | none =>
      refine ⟨d,rfl,?_⟩
      cases w : kept tail with
      | none => rw [dval,output,w]; rfl
      | some c => rw [w] at val; cases val
    | some k =>
      refine ⟨k,rfl,?_⟩
      cases w : kept tail with
      | none => rw [w] at val; cases val
      | some c => rw [w] at val; rw [output,w]; exact Option.some.inj val

theorem orphan_large (obj : Str) (s : Slice Std.U8) (tail : Option Bytes) (keep : Bool) (h : s.val = spell large tail) :
    ∃ r, bald_layout_bin_names.orphan_output_name obj s keep true = ok r ∧ r.val = output large keep tail := by
  obtain ⟨t,e⟩ := spelled large _ _ _ rfl tail
  have o := opens s _ _ t (h.trans e)
  have one : (1#usize).val = 1 := rfl
  have it : (Array.make 6#usize [46#u8,108#u8,116#u8,101#u8,120#u8,116#u8]).to_slice.val = large := rfl
  have fits : under large s.val = true := by rw [h]; exact spell_under _ _
  have special : ∃ r, bald_layout_bin_names.lld_output_name s keep = ok (some r) ∧ r.val = output large keep tail := by
    unfold bald_layout_bin_names.lld_output_name
    simp only [byte,one,o.second,bind_ok,bind_tc_ok]
    show ∃ r, (do
      let p ← lift (Array.to_slice (Array.make 6#usize [46#u8,108#u8,116#u8,101#u8,120#u8,116#u8]))
      let b ← bald_layout_bin_names.section_prefix s p
      if b then
        let k ← if keep then bald_layout_bin_names.kept_large_prefix s else ok none
        let q ← lift (Array.to_slice (Array.make 6#usize [46#u8,108#u8,116#u8,101#u8,120#u8,116#u8]))
        let x ← lift (core.option.Option.unwrap_or k q)
        ok (some x)
      else ok none) = ok (some r) ∧ _
    simp only [lift,bind_ok,bind_tc_ok,input_prefix,it,fits,ite_true]
    obtain ⟨k,run,val⟩ := kept_large_exact s tail h
    cases keep with
    | false =>
      simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,it⟩
    | true =>
      simp only [ite_true,run,bind_ok,bind_tc_ok]
      refine ⟨_,rfl,?_⟩
      cases k with
      | none =>
        cases w : kept tail with
        | none => rw [output,w]; exact it
        | some c => rw [w] at val; cases val
      | some k =>
        cases w : kept tail with
        | none => rw [w] at val; cases val
        | some c => rw [w] at val; rw [output,w]; exact Option.some.inj val
  obtain ⟨r,run,val⟩ := special
  unfold bald_layout_bin_names.orphan_output_name
  simp only [ite_true,bind_ok,bind_tc_ok,run]
  exact ⟨r,rfl,val⟩

/-- The two bases, and the place of each among the hinted names, from one. -/
def bases : List (Bytes × Std.U32) := [(text,1#u32),(large,9#u32)]

theorem orphan (obj : Str) (s : Slice Std.U8) (b : Bytes × Std.U32) (m : b ∈ bases) (tail : Option Bytes) (keep : Bool) (h : s.val = spell b.1 tail) :
    ∃ r, bald_layout_bin_names.orphan_output_name obj s keep true = ok r ∧ r.val = output b.1 keep tail := by
  simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · exact orphan_text obj s tail keep h
  · exact orphan_large obj s tail keep h

theorem opened (s : Slice Std.U8) (b : Bytes × Std.U32) (m : b ∈ bases) (tail : Option Bytes) (h : s.val = spell b.1 tail) :
    ∃ c, Opens s c ∧ (c = 116#u8 ∨ c = 108#u8) := by
  simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨t,e⟩ := spelled text _ _ _ rfl tail; exact ⟨_,opens s _ _ t (h.trans e),.inl rfl⟩
  · obtain ⟨t,e⟩ := spelled large _ _ _ rfl tail; exact ⟨_,opens s _ _ t (h.trans e),.inr rfl⟩

/-- A name of any length that is a base, or a base with a dot and any bytes, goes to
the base. With the option on, a first part among the stems is kept. The object, the
machine and the other choices do not matter, and no object name is looked up. -/
theorem default_exact (obj : Str) (machine : Std.U16) (s : Slice Std.U8) (naming : bald_layout_bin_names.OrphanNaming) (lld : naming.lld = true)
    (b : Bytes × Std.U32) (m : b ∈ bases) (tail : Option Bytes) (h : s.val = spell b.1 tail) :
    ∃ r, bald_layout_bin_names.default_orphan_name obj machine s naming = ok r ∧ r.val = output b.1 naming.keep_text_prefix tail := by
  obtain ⟨r,run,val⟩ := orphan obj s b m tail naming.keep_text_prefix h
  obtain ⟨c,o,cs⟩ := opened s b m tail h
  have one : (1#usize).val = 1 := rfl
  have c1 : c ≠ 115#u8 := by rcases cs with rfl | rfl <;> decide
  have c2 : c ≠ 99#u8 := by rcases cs with rfl | rfl <;> decide
  have c3 : c ≠ 100#u8 := by rcases cs with rfl | rfl <;> decide
  have once := small_none s c o cs [46#u8,103#u8,110#u8,117#u8,46#u8,108#u8,105#u8,110#u8,107#u8,111#u8,110#u8,99#u8,101#u8,46#u8] rfl (by decide)
  have it : (Array.make 14#usize [46#u8,103#u8,110#u8,117#u8,46#u8,108#u8,105#u8,110#u8,107#u8,111#u8,110#u8,99#u8,101#u8,46#u8]).to_slice.val = [46#u8,103#u8,110#u8,117#u8,46#u8,108#u8,105#u8,110#u8,107#u8,111#u8,110#u8,99#u8,101#u8,46#u8] := rfl
  refine ⟨r,?_,val⟩
  unfold bald_layout_bin_names.default_orphan_name
  simp only [byte,one,o.second,options,Option.some.injEq,c1,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,lift,starts,it,once,lld,ite_true,
    legacy_none obj s c o c2 c3,run,ite_self]
#print axioms default_exact

end KeptText
