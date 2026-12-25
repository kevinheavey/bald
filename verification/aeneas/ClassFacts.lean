import PartialLoop
import GcClosure

/-! What the parser notes about a section in one byte, and what section GC reads from it. -/
open Aeneas Aeneas.Std Result bald_gc_closure bald_section_class
namespace ClassFacts
set_option linter.unusedSimpArgs false

/-- Flag `k` of a class. -/
def has (c : Std.U8) (k : Nat) : Bool := c.bv.getLsbD k

private theorem or_has (a b : Std.U8) (k : Nat) : has (a ||| b) k = (has a k || has b k) := by
  change (a.bv ||| b.bv).getLsbD k = _
  rw [BitVec.getLsbD_or]; rfl

private theorem one_bit : ∀ k < 8, ∀ b : BitVec 8, (b &&& 1#8 <<< k != 0#8) = b.getLsbD k := by decide
private theorem two_bits : ∀ b : BitVec 8, (b &&& 0x30#8 = 0x20#8) ↔ (!b.getLsbD 4 && b.getLsbD 5) = true := by decide

private theorem bit (c : Std.U8) (k : Nat) (m : Std.U8) (small : k < 8) (is : m.bv = 1#8 <<< k) : (c &&& m != 0#u8) = has c k := by
  have eq : (c &&& m != 0#u8) = (c.bv &&& m.bv != 0#8) := by
    rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,not_iff_not]
    exact ⟨fun h => congrArg UScalar.bv h,fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  rw [eq,is]
  exact one_bit k small c.bv

/-- The names of the unwind tables that GC looks for. -/
def framed (n : List Std.U8) : Bool := decide (n = [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8]) ||
  ([46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8,46#u8] : List Std.U8).isPrefixOf n
def straced (n : List Std.U8) : Bool := decide (n = [46#u8,115#u8,102#u8,114#u8,97#u8,109#u8,101#u8])

/-- The header has one of these flags. -/
abbrev flagged (h : bald_elf_abi.Shdr) (m : Nat) : Prop := h.sh_flags.val &&& m ≠ 0

/-- An unloaded section whose relocations GC follows: a retained one, or a note outside any group. -/
abbrev rooted (h : bald_elf_abi.Shdr) : Prop := flagged h 0x200000 ∨ h.sh_type.val = 7 ∧ ¬flagged h 0x200

theorem alloc_is (c : SectionClass) : SectionClass.alloc c = ok (has c 0) := by
  simp only [SectionClass.alloc,lift,bind_ok,bit c 0 _ (by decide) (show SectionClass.ALLOC.bv = 1#8 <<< 0 by unfold SectionClass.ALLOC; rfl)]

theorem source_is (c : SectionClass) : SectionClass.gc_source c = ok (has c 0 || !has c 4 && has c 5) := by
  simp only [SectionClass.gc_source,alloc_is,bind_ok,lift]
  cases has c 0
  · simp only [Bool.false_eq_true,ite_false,Bool.false_or]
    congr 1
    have eq : (c &&& (SectionClass.GC_NAMED ||| SectionClass.GC_PINNED) = SectionClass.GC_PINNED) ↔ c.bv &&& 0x30#8 = 0x20#8 := by
      unfold SectionClass.GC_NAMED SectionClass.GC_PINNED
      exact ⟨fun h => congrArg UScalar.bv h,fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
    rw [Bool.eq_iff_iff,decide_eq_true_eq,eq]
    exact two_bits c.bv
  · rfl

private theorem zero_has (k : Nat) : has 0#u8 k = false := by simp [has]
private theorem flag_has (m : Std.U8) (j k : Nat) (is : m.bv = 1#8 <<< j) (low : j < 8) : has m k = decide (k = j) := by
  rw [has,is]
  by_cases high : k < 8
  · interval_cases j <;> interval_cases k <;> decide
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    exact (decide_eq_false (by omega)).symm

private theorem alloc_flag (k : Nat) : has SectionClass.ALLOC k = decide (k = 0) := flag_has _ 0 k (by unfold SectionClass.ALLOC; rfl) (by decide)
private theorem copied_flag (k : Nat) : has SectionClass.COPIED k = decide (k = 1) := flag_has _ 1 k (by unfold SectionClass.COPIED; rfl) (by decide)
private theorem named_flag (k : Nat) : has SectionClass.NAMED k = decide (k = 2) := flag_has _ 2 k (by unfold SectionClass.NAMED; rfl) (by decide)
private theorem merge_flag (k : Nat) : has SectionClass.MERGE k = decide (k = 3) := flag_has _ 3 k (by unfold SectionClass.MERGE; rfl) (by decide)
private theorem known_flag (k : Nat) : has SectionClass.GC_NAMED k = decide (k = 4) := flag_has _ 4 k (by unfold SectionClass.GC_NAMED; rfl) (by decide)
private theorem pinned_flag (k : Nat) : has SectionClass.GC_PINNED k = decide (k = 5) := flag_has _ 5 k (by unfold SectionClass.GC_PINNED; rfl) (by decide)
private theorem frame_flag (k : Nat) : has SectionClass.EH_FRAME k = decide (k = 6) := flag_has _ 6 k (by unfold SectionClass.EH_FRAME; rfl) (by decide)
private theorem trace_flag (k : Nat) : has SectionClass.SFRAME k = decide (k = 7) := flag_has _ 7 k (by unfold SectionClass.SFRAME; rfl) (by decide)

private theorem clear (x m : Std.U64) : x &&& m = 0#u64 ↔ x.val &&& m.val = 0 := by
  rw [← UScalar.val_and]
  exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩

private theorem bitAlloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by rw [bald_elf_types.SHF_ALLOC,Straight.shl _ _ (by decide)]; rfl
private theorem bitMerge : bald_elf_types.SHF_MERGE = ok 16#u64 := by rw [bald_elf_types.SHF_MERGE,Straight.shl _ _ (by decide)]; rfl
private theorem bitGroup : bald_elf_types.SHF_GROUP = ok 512#u64 := by rw [bald_elf_types.SHF_GROUP,Straight.shl _ _ (by decide)]; rfl
private theorem bitRetain : SHF_GNU_RETAIN = ok 2097152#u64 := by
  rw [SHF_GNU_RETAIN,bald_elf_types.SHF_GNU_RETAIN,Straight.shl _ _ (by decide)]; rfl

private theorem chosen {p : Prop} [Decidable p] {a b c : Std.U8} (h : (if p then ok a else ok b) = ok c) (k : Nat) :
    has c k = if p then has a k else has b k := by
  split at h <;> rename_i q <;> rw [← ok_injective h] <;> simp [q]

private theorem retained (h : bald_elf_abi.Shdr) :
    (h.sh_flags &&& (2#u64 ||| 2097152#u64) = 2097152#u64) ↔ ¬flagged h 2 ∧ flagged h 0x200000 := by
  have eq : (h.sh_flags &&& (2#u64 ||| 2097152#u64) = 2097152#u64) ↔ h.sh_flags.val &&& (2^1 ||| 2^21) = 2^21 := by
    have : (h.sh_flags &&& (2#u64 ||| 2097152#u64)).val = h.sh_flags.val &&& (2^1 ||| 2^21) := by rw [UScalar.val_and]; rfl
    rw [← this]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  rw [eq,Nat.and_or_distrib_left]
  show _ ↔ ¬(h.sh_flags.val &&& 2^1 ≠ 0) ∧ h.sh_flags.val &&& 2^21 ≠ 0
  rw [Nat.and_two_pow,Nat.and_two_pow]
  cases h.sh_flags.val.testBit 1 <;> cases h.sh_flags.val.testBit 21 <;> simp

/-- What the class says that the header alone gives. -/
structure Plain (h : bald_elf_abi.Shdr) (c : Std.U8) : Prop where
  loaded : has c 0 = true ↔ flagged h 2
  known : has c 4 = false
  root : has c 5 = true ↔ ¬flagged h 2 ∧ flagged h 0x200000 ∨ h.sh_type.val = 7 ∧ ¬flagged h 0x200
  frame : has c 6 = false
  trace : has c 7 = false

open PartialLoop in
theorem of_exact (h : bald_elf_abi.Shdr) : Gives (SectionClass.of h) (Plain h) := by
  have loaded : (h.sh_flags &&& 2#u64 != 0#u64) = true ↔ flagged h 2 := by
    rw [bne_iff_ne,ne_eq,clear]; exact Iff.rfl
  have grouped : (h.sh_flags &&& 512#u64 = 0#u64) ↔ ¬flagged h 0x200 := by rw [clear]; exact not_not.symm
  have note : h.sh_type = bald_elf_types.SHT_NOTE ↔ h.sh_type.val = 7 := by
    unfold bald_elf_types.SHT_NOTE; exact ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  have plain : h.sh_type = bald_elf_types.SHT_PROGBITS → h.sh_type.val ≠ 7 := by
    unfold bald_elf_types.SHT_PROGBITS; intro e; rw [e]; decide
  unfold SectionClass.of
  simp only [bitAlloc,bitMerge,bitRetain,bitGroup,bind_ok,lift]
  refine .step fun c0 e0 => .step fun c1 e1 => .step fun c2 e2 => ?_
  -- The flags so far.
  have f0 := chosen e0
  have f1 := chosen e1
  have f2 := chosen e2
  simp only [or_has,alloc_flag,merge_flag,pinned_flag,zero_has,Bool.false_or,ite_self,loaded,retained] at f0 f1 f2
  have base : (has c2 0 = true ↔ flagged h 2) ∧ has c2 4 = false ∧ (has c2 5 = true ↔ ¬flagged h 2 ∧ flagged h 0x200000) ∧ has c2 6 = false ∧ has c2 7 = false := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [f2] <;> simp [f1,f0]
  clear f0 f1 f2 e0 e1 e2
  obtain ⟨a,b,c,d,e⟩ := base
  split
  · rename_i kind
    exact .ret ⟨by simp [or_has,copied_flag,named_flag,a],by simp [or_has,copied_flag,named_flag,b],
      by simp [or_has,copied_flag,named_flag,c,plain kind],by simp [or_has,copied_flag,named_flag,d],by simp [or_has,copied_flag,named_flag,e]⟩
  · refine .step fun x _ => .step fun y _ => .step fun c3 e3 => .step fun c4 e4 => ?_
    have same (k : Nat) (one : k ≠ 1) (two : k ≠ 2) : has c4 k = has c2 k := by
      rw [chosen e4]
      have f3 : has c3 k = has c2 k := by
        split at e3
        · rw [← ok_injective e3]
        · rw [chosen e3]; simp [or_has,copied_flag,one]
      split <;> simp [or_has,named_flag,two,f3]
    have a4 := same 0 (by decide) (by decide)
    have b4 := same 4 (by decide) (by decide)
    have c4' := same 5 (by decide) (by decide)
    have d4 := same 6 (by decide) (by decide)
    have g4 := same 7 (by decide) (by decide)
    by_cases n : h.sh_type.val = 7
    · rw [ite_eq_left (note.mpr n)]
      by_cases g : flagged h 0x200
      · have : ¬(h.sh_flags &&& 512#u64 = 0#u64) := fun z => grouped.mp z g
        simp only [this,ite_false]
        refine fun z ran => ?_
        have : c4 = z := by simpa [core.hint.cold_path] using ran
        subst this
        exact ⟨by rw [a4,a],by rw [b4,b],by rw [c4',c]; simp [g],by rw [d4,d],by rw [g4,e]⟩
      · simp only [grouped.mpr g,ite_true]
        refine fun z ran => ?_
        have : c4 ||| SectionClass.GC_PINNED = z := by simpa [core.hint.cold_path] using ran
        subst this
        exact ⟨by simp [or_has,pinned_flag,a4,a],by simp [or_has,pinned_flag,b4,b],by simp [or_has,pinned_flag,n,g],
          by simp [or_has,pinned_flag,d4,d],by simp [or_has,pinned_flag,g4,e]⟩
    · rw [ite_eq_right fun x => n (note.mp x)]
      exact .ret ⟨by rw [a4,a],by rw [b4,b],by rw [c4',c]; simp [n],by rw [d4,d],by rw [g4,e]⟩

private theorem allEq (xs ys : List Std.U8) (h : xs.length = ys.length) :
    List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) = ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      simp [ih ys h]
      split <;> simp_all; rfl

private theorem same {n : Std.Usize} (s : Slice Std.U8) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · exact allEq _ _ (by assumption)
  · rename_i h
    simp [show s.val ≠ a.val from fun e => h (congrArg List.length e)]

private theorem starts (x y : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 x y = ok (y.val.isPrefixOf x.val) := by
  rw [core.slice.Slice.starts_with_u8]
  congr 1
  rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨a,b,e,one,_⟩ := List.map_eq_append_iff.mp h.symm
    exact ⟨b,by rw [e,List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) one]⟩
  · rintro ⟨t,h⟩
    exact ⟨t.map UScalar.val,by rw [← h,List.map_append]⟩

/-- What Bald reads back from the class: whether GC keeps the section, and whether it has the name of a stack table. -/
theorem name_is (c : SectionClass) : SectionClass.gc_name c =
    ok (if has c 4 || !has c 0 && has c 5 then some (has c 5,has c 6,has c 7) else none) := by
  have b4 := bit c 4 _ (by decide) (show SectionClass.GC_NAMED.bv = 1#8 <<< 4 by unfold SectionClass.GC_NAMED; rfl)
  have b5 := bit c 5 _ (by decide) (show SectionClass.GC_PINNED.bv = 1#8 <<< 5 by unfold SectionClass.GC_PINNED; rfl)
  have b6 := bit c 6 _ (by decide) (show SectionClass.EH_FRAME.bv = 1#8 <<< 6 by unfold SectionClass.EH_FRAME; rfl)
  have b7 := bit c 7 _ (by decide) (show SectionClass.SFRAME.bv = 1#8 <<< 7 by unfold SectionClass.SFRAME; rfl)
  simp only [SectionClass.gc_name,lift,bind_ok,b4,b5,b6,b7,alloc_is,source_is]
  cases has c 4 <;> cases has c 0 <;> cases has c 5 <;> simp [core.bool.Bool.then_some]

/-- The class with the facts from the name `n`. -/
structure Known (c : Std.U8) (pinned : Bool) (n : List Std.U8) (c' : Std.U8) : Prop where
  loaded : has c' 0 = has c 0
  known : has c' 4 = true
  root : has c' 5 = (has c 5 || pinned)
  frame : has c' 6 = (has c 6 || framed n)
  trace : has c' 7 = (has c 7 || straced n)

open PartialLoop in
theorem named_exact (c : SectionClass) (n : Slice Std.U8) (h : bald_elf_abi.Shdr) : Gives (SectionClass.with_gc_name c n h) fun c' =>
    if !has c 0 && !has c 4 && has c 5 then c' = c else ∃ p, is_pinned n h = ok p ∧ Known c p n.val c' := by
  have body : Gives (do
      let class1 ← lift (c ||| SectionClass.GC_NAMED)
      let b1 ← is_pinned n h
      let class1 ← if b1 then ok (class1 ||| SectionClass.GC_PINNED) else ok class1
      let b2 ← core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n (Array.make 9#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8])
      let class2 ← if b2 then ok (class1 ||| SectionClass.EH_FRAME) else do
        let s ← lift (Array.to_slice (Array.make 10#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8,46#u8]))
        let b3 ← core.slice.Slice.starts_with core.cmp.PartialEqU8 n s
        if b3 then ok (class1 ||| SectionClass.EH_FRAME) else ok class1
      let b3 ← core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n (Array.make 7#usize [46#u8,115#u8,102#u8,114#u8,97#u8,109#u8,101#u8])
      if b3 then do
        let class3 ← lift (class2 ||| SectionClass.SFRAME)
        ok class3
      else ok class2) fun c' => ∃ p, is_pinned n h = ok p ∧ Known c p n.val c' := by
    simp only [lift,bind_ok]
    refine .step fun p pinned => .step fun c1 e1 => .step fun b2 e2 => .step fun c2 e3 => .step fun b3 e4 => ?_
    have f1 := chosen e1
    have f2 : ∀ k, has c2 k = (has c1 k || (decide (k = 6) && framed n.val)) := by
      rw [same] at e2
      intro k
      split at e3
      · rename_i yes
        have : framed n.val = true := by rw [framed,Bool.or_eq_true]; exact .inl (by rw [← ok_injective e2] at yes; exact yes)
        rw [← ok_injective e3,or_has,frame_flag,this,Bool.and_true]
      · rename_i no
        rw [starts,bind_ok] at e3
        have eq : framed n.val = ([46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8,46#u8] : List Std.U8).isPrefixOf n.val := by
          have : decide (n.val = [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8]) = false := by
            rw [← ok_injective e2] at no
            exact Bool.eq_false_iff.mpr no
          rw [framed,this,Bool.false_or]
        rw [chosen e3,eq,or_has,frame_flag]
        change (if List.isPrefixOf [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8,46#u8] n.val = true then _ else _) = _
        cases List.isPrefixOf [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8,46#u8] n.val <;> simp
    have f4 : b3 = straced n.val := by
      rw [same] at e4
      exact (ok_injective e4).symm
    have all : ∀ z, (if b3 = true then ok (c2 ||| SectionClass.SFRAME) else ok c2) = ok z → ∀ k,
        has z k = (has c k || decide (k = 4) || (decide (k = 5) && p) || (decide (k = 6) && framed n.val) || (decide (k = 7) && straced n.val)) := by
      intro z ran k
      rw [chosen ran]
      cases b3 <;> cases p <;> simp [or_has,trace_flag,pinned_flag,known_flag,f2,f1,← f4,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
    intro z ran
    have all := all z ran
    refine ⟨p,pinned,?_,?_,?_,?_,?_⟩ <;> rw [all] <;> simp
  unfold SectionClass.with_gc_name
  simp only [alloc_is,source_is,bind_ok]
  cases has c 0
  · simp only [Bool.false_eq_true,ite_false,Bool.false_or,Bool.not_false,Bool.true_and]
    split
    · exact .ret rfl
    · exact body
  · simp only [ite_true,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
    exact body

private theorem bitOrder : bald_elf_types.SHF_LINK_ORDER = ok 128#u64 := by rw [bald_elf_types.SHF_LINK_ORDER,Straight.shl _ _ (by decide)]; rfl

/-- The sections with facts about their names: loaded ones, ones with SHF_LINK_ORDER and `rooted` ones. -/
theorem candidate_is (c : SectionClass) (h : bald_elf_abi.Shdr) (loaded : has c 0 = true ↔ flagged h 2) :
    SectionClass.gc_candidate c h = ok (decide (flagged h 2 ∨ flagged h 0x80 ∨ rooted h)) := by
  have three : (h.sh_flags &&& (2#u64 ||| 128#u64 ||| 2097152#u64) != 0#u64) = decide (flagged h 2 ∨ flagged h 0x80 ∨ flagged h 0x200000) := by
    refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
    rw [bne_iff_ne,ne_eq,clear]
    show ¬h.sh_flags.val &&& (2 ||| 128 ||| 2097152) = 0 ↔ _
    rw [Nat.and_or_distrib_left,Nat.and_or_distrib_left,Nat.or_eq_zero_iff,Nat.or_eq_zero_iff]
    unfold flagged
    tauto
  have grouped : (h.sh_flags &&& 512#u64 = 0#u64) ↔ ¬flagged h 0x200 := by rw [clear]; exact not_not.symm
  have note : h.sh_type = bald_elf_types.SHT_NOTE ↔ h.sh_type.val = 7 := by
    unfold bald_elf_types.SHT_NOTE; exact ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  simp only [SectionClass.gc_candidate,alloc_is,bind_ok]
  by_cases on : flagged h 2
  · simp [loaded.mpr on,on]
  · have off : has c 0 = false := Bool.eq_false_iff.mpr fun x => on (loaded.mp x)
    simp only [off,Bool.false_eq_true,ite_false,gc_source_header,bitAlloc,bitOrder,bitRetain,bitGroup,bind_ok,lift,three]
    by_cases any : flagged h 2 ∨ flagged h 0x80 ∨ flagged h 0x200000
    · simp only [decide_eq_true any,ite_true]
      congr 1
      exact (decide_eq_true (by unfold rooted; tauto)).symm
    · simp only [decide_eq_false any,Bool.false_eq_true,ite_false,note,grouped]
      split
      · congr 1; rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]; unfold rooted; tauto
      · congr 1; exact (decide_eq_false (by unfold rooted; tauto)).symm

/-- GC keeps a retained section and an ungrouped note, whatever their name. -/
theorem rooted_pinned (n : Slice Std.U8) (h : bald_elf_abi.Shdr) (root : rooted h) : is_pinned n h = ok true := by
  have retain : (h.sh_flags &&& 2097152#u64 != 0#u64) = true ↔ flagged h 0x200000 := by
    rw [bne_iff_ne,ne_eq,clear]; exact Iff.rfl
  have grouped : (h.sh_flags &&& 512#u64 = 0#u64) ↔ ¬flagged h 0x200 := by rw [clear]; exact not_not.symm
  unfold is_pinned
  simp only [bitRetain,bitGroup,bind_ok,lift]
  by_cases r : flagged h 0x200000
  · rw [ite_eq_left (retain.mpr r)]
  · obtain ⟨kind,g⟩ := root.resolve_left r
    have : h.sh_type = 7#uscalar := UScalar.eq_of_val_eq kind
    rw [ite_eq_right fun x => r (retain.mp x),this]
    exact ite_eq_left (grouped.mpr g)

/-- The class that the parser notes for a section with this header and name. For a common name it does not look for the special ones. -/
inductive Noted (h : bald_elf_abi.Shdr) (n : Slice Std.U8) : SectionClass → Prop
  | named {c c'} (of : SectionClass.of h = ok c) (asks : SectionClass.gc_candidate c h = ok true) (ran : SectionClass.with_gc_name c n h = ok c') : Noted h n c'
  | other {c} (of : SectionClass.of h = ok c) (asks : SectionClass.gc_candidate c h = ok false) : Noted h n c
  | common {c c'} (on : flagged h 2) (of : SectionClass.of h = ok c) (ran : SectionClass.with_plain_gc_name c = ok c') (free : is_pinned n h = ok false)
      (frame : framed n.val = false) (trace : straced n.val = false) : Noted h n c'

/-- What section GC reads from the class agrees with the header and the name. An unloaded `rooted` section counts as an ordinary one. -/
theorem noted_exact {h : bald_elf_abi.Shdr} {n : Slice Std.U8} {c : SectionClass} (noted : Noted h n c) :
    SectionClass.gc_source c = ok (decide (flagged h 2 ∨ rooted h)) ∧
      ((flagged h 2 ∨ flagged h 0x80 ∨ rooted h) → ∃ p, is_pinned n h = ok p ∧ SectionClass.gc_name c =
        ok (some (if ¬flagged h 2 ∧ rooted h then (true,false,false) else (p,framed n.val,straced n.val)))) := by
  have root {c} (plain : Plain h c) (r : has c 5 = true) : rooted h := by
    rcases plain.root.mp r with ⟨_,r⟩ | r
    · exact .inl r
    · exact .inr r
  have start {c} (plain : Plain h c) : (!has c 0 && !has c 4 && has c 5) = decide (¬flagged h 2 ∧ rooted h) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,plain.known,← plain.loaded]
    constructor
    · intro x; simp only [Bool.not_false,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true'] at x
      exact ⟨by simp [x.1],root plain x.2⟩
    · rintro ⟨off,r⟩
      have five : has c 5 = true := plain.root.mpr (by
        rw [plain.loaded] at off
        rcases r with r | r
        · exact .inl ⟨off,r⟩
        · exact .inr r)
      simp [Bool.eq_false_iff.mpr off,five]
  have known {c c' p} (plain : Plain h c) (got : is_pinned n h = ok p) (k : Known c p n.val c') (low : ¬(¬flagged h 2 ∧ rooted h)) :
      SectionClass.gc_source c' = ok (decide (flagged h 2 ∨ rooted h)) ∧ SectionClass.gc_name c' = ok (some (p,framed n.val,straced n.val)) := by
    refine ⟨?_,?_⟩
    · rw [source_is,k.loaded,k.known]
      congr 1
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      simp only [Bool.not_true,Bool.false_and,Bool.or_false,plain.loaded]
      tauto
    · have five : (has c 5 || p) = p := by
        cases five : has c 5
        · rfl
        · rw [rooted_pinned n h (root plain five)] at got
          rw [← ok_injective got]; rfl
      rw [name_is,k.known,k.root,k.frame,k.trace,plain.frame,plain.trace,five]
      simp
  cases noted with
  | @named c _ of asks ran =>
    have plain := of_exact h _ of
    have out := named_exact c n h _ ran
    rw [start plain] at out
    by_cases low : ¬flagged h 2 ∧ rooted h
    · simp only [low,not_false_eq_true,and_self,decide_true,ite_true] at out
      subst out
      have s := start plain
      rw [decide_eq_true low] at s
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at s
      obtain ⟨⟨zero,four⟩,five⟩ := s
      refine ⟨by rw [source_is,zero,four,five]; simp [low.2],fun _ => ⟨true,rooted_pinned n h low.2,?_⟩⟩
      rw [name_is,zero,four,five,plain.frame,plain.trace,ite_eq_left low]; rfl
    · rw [decide_eq_false low] at out
      obtain ⟨p,got,k⟩ := (by simpa using out : ∃ p, is_pinned n h = ok p ∧ Known c p n.val _)
      obtain ⟨one,two⟩ := known plain got k low
      exact ⟨one,fun _ => ⟨p,got,by rw [ite_eq_right low]; exact two⟩⟩
  | other of asks =>
    have plain := of_exact h _ of
    rw [candidate_is c h plain.loaded] at asks
    have no := of_decide_eq_false (ok_injective asks)
    refine ⟨?_,fun yes => absurd yes no⟩
    have five : has c 5 = false := Bool.eq_false_iff.mpr fun x => no (.inr (.inr (root plain x)))
    have zero : has c 0 = false := Bool.eq_false_iff.mpr fun x => no (.inl (plain.loaded.mp x))
    rw [source_is,zero,five,Bool.and_false]
    congr 1
    exact (decide_eq_false (by tauto)).symm
  | @common c _ on of ran free frame trace =>
    have plain := of_exact h _ of
    have zero : has c 0 = true := plain.loaded.mpr on
    simp only [SectionClass.with_plain_gc_name,alloc_is,bind_ok,lift,zero,massert,ite_true] at ran
    have eq := ok_injective ran
    subst eq
    obtain ⟨one,two⟩ := known (c' := c ||| SectionClass.GC_NAMED) plain free
      ⟨by simp [or_has,known_flag],by simp [or_has,known_flag],by simp [or_has,known_flag],by simp [or_has,known_flag,frame],by simp [or_has,known_flag,trace]⟩
      (fun x => x.1 on)
    exact ⟨one,fun _ => ⟨false,free,by rw [ite_eq_right fun x => x.1 on]; exact two⟩⟩

#print axioms of_exact
#print axioms named_exact
#print axioms noted_exact
end ClassFacts
