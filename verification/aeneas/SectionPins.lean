import SectionClass
import Straight
import RelrOctets
import LinkReferenceSpared

/-! Which sections GC keeps for themselves, when Bald links as GNU ld does with its own script. -/
open Aeneas Aeneas.Std Result bald_section_class
namespace SectionPins
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000

def bytes (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-- `base`, or `base` with a suffix after a dot. -/
def one (base n : List Nat) : Bool := n == base || (base ++ [46]).isPrefixOf n

private theorem same (x y : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y = ok (bytes x == bytes y) :=
  core.slice.cmp.PartialEqSlice.eq_u8 x y

private theorem sameArray {n : Std.Usize} (x : Slice Std.U8) (y : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 x y = ok (bytes x == y.val.map (·.val)) := by
  rw [Relr.Extracted.equalBytes]
  congr 1
  rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq,bytes,
    (List.map_injective_iff.mpr fun _ _ h => UScalar.eq_of_val_eq h).eq_iff]

private theorem starts (x y : Slice Std.U8) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 x y = ok ((bytes y).isPrefixOf (bytes x)) :=
  core.slice.Slice.starts_with_u8 x y

private theorem dot (a b : List Nat) : (a ++ [46]).isPrefixOf b = (a.isPrefixOf b && b[a.length]? == some 46) := by
  induction a generalizing b with
  | nil => cases b <;> simp [List.isPrefixOf_cons_cons]
  | cons x xs ih => cases b <;> simp [List.isPrefixOf_cons_cons,ih,Bool.and_assoc]

theorem dotted_exact (x y : Slice Std.U8) : dotted x y = ok (one (bytes y) (bytes x)) := by
  simp only [dotted,same,starts,bind_ok,one,dot]
  split
  · simp_all
  · split
    · rename_i no pre
      rw [Bool.eq_false_iff.mpr no,pre,Bool.false_or,Bool.true_and]
      change (Aeneas.Std.bind (ok x.val[y.val.length]?)
        (fun o => core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some 46#u8))) = _
      rw [bind_ok]
      simp only [bytes,List.length_map,List.getElem?_map]
      cases x.val[y.val.length]? <;> simp [core.option.PartialEqOption.eq]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,beq_iff_eq]
      exact ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
    · simp_all

open LinkReserved (ascii)

/-- What GNU ld's own script keeps by name, as Bald reads it. -/
def kept (n : List Nat) : Bool :=
  n == ascii ".init" || one (ascii ".init_array") n || n == ascii ".fini" || one (ascii ".fini_array") n ||
    n == ascii ".jcr" || one (ascii ".ctors") n || one (ascii ".dtors") n || n == ascii ".preinit_array"

private theorem other {base n : List Nat} (h : n[1]? ≠ base[1]?) (long : 2 ≤ base.length) : (n == base) = false ∧ one base n = false := by
  have ne : (n == base) = false := beq_eq_false_iff_ne.mpr fun e => h (e ▸ rfl)
  refine ⟨ne,?_⟩
  rw [one,ne,Bool.false_or,Bool.eq_false_iff]
  intro pre
  obtain ⟨rest,rfl⟩ := List.isPrefixOf_iff_prefix.mp pre
  apply h
  rw [List.append_assoc,List.getElem?_append_left (by omega)]

private theorem second (word : Slice Std.U8) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) word 1#usize =
    ok word.val[1]? := rfl

/-- The second letter decides which names to compare. -/
private theorem dispatch (n : List Nat) : kept n = match n[1]? with
    | some 105 => n == ascii ".init" || one (ascii ".init_array") n
    | some 102 => n == ascii ".fini" || one (ascii ".fini_array") n
    | some 106 => n == ascii ".jcr"
    | some 99 => one (ascii ".ctors") n
    | some 100 => one (ascii ".dtors") n
    | some 112 => n == ascii ".preinit_array"
    | _ => false := by
  have no (s : String) (long : 2 ≤ (ascii s).length) (h : n[1]? ≠ (ascii s)[1]?) := other h long
  have a := no ".init" (by decide)
  have b := no ".init_array" (by decide)
  have c := no ".fini" (by decide)
  have d := no ".fini_array" (by decide)
  have e := no ".jcr" (by decide)
  have f := no ".ctors" (by decide)
  have g := no ".dtors" (by decide)
  have h := no ".preinit_array" (by decide)
  rw [show (ascii ".init")[1]? = some 105 by decide] at a
  rw [show (ascii ".init_array")[1]? = some 105 by decide] at b
  rw [show (ascii ".fini")[1]? = some 102 by decide] at c
  rw [show (ascii ".fini_array")[1]? = some 102 by decide] at d
  rw [show (ascii ".jcr")[1]? = some 106 by decide] at e
  rw [show (ascii ".ctors")[1]? = some 99 by decide] at f
  rw [show (ascii ".dtors")[1]? = some 100 by decide] at g
  rw [show (ascii ".preinit_array")[1]? = some 112 by decide] at h
  unfold kept
  split <;> rename_i m <;> simp only [m,ne_eq,Option.some.injEq,reduceCtorEq,Nat.reduceEqDiff,not_true,not_false_eq_true,
    true_imp_iff,false_imp_iff] at a b c d e f g h
  all_goals first
    | simp only [*,Bool.false_or,Bool.or_false]
    | rename_i p q r s t
      simp only [a p,b p,c q,d q,e r,f s,g t,h m,Bool.false_or]

private theorem either (a b : Bool) : (if a = true then ok true else ok b : Result Bool) = ok (a || b) := by cases a <;> rfl

private theorem longer (base n : List Nat) : (if base.isPrefixOf n = true then ok (one base n) else ok false : Result Bool) = ok (one base n) := by
  split
  · rfl
  · rename_i no
    congr 1
    refine (Bool.eq_false_iff.mpr fun yes => no ?_).symm
    simp only [one,dot,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at yes
    rcases yes with rfl | yes
    · exact List.isPrefixOf_iff_prefix.mpr List.prefix_rfl
    · exact yes.1

theorem keep_exact (word : Slice Std.U8) : keep_name word false = ok (kept (bytes word)) := by
  have at_ : (bytes word)[1]? = word.val[1]?.map (·.val) := by simp [bytes]
  unfold keep_name
  rw [second,bind_ok,dispatch,at_]
  cases word.val[1]? with
  | none => rfl
  | some i =>
    simp only [Option.map_some]
    split
    case h_7 n1 n2 n3 n4 n5 n6 =>
      have no (c : Std.U8) (h : i ≠ c) : i.val ≠ c.val := fun e => h (UScalar.eq_of_val_eq e)
      have a := no _ n1
      have b := no _ n2
      have c := no _ n3
      have d := no _ n4
      have e := no _ n5
      have f := no _ n6
      change i.val ≠ 105 at a
      change i.val ≠ 102 at b
      change i.val ≠ 106 at c
      change i.val ≠ 99 at d
      change i.val ≠ 100 at e
      change i.val ≠ 112 at f
      congr 1
      split <;> simp_all
    all_goals simp only [sameArray,starts,dotted_exact,bind_ok,lift,Bool.false_eq_true,ite_false]
    · exact either _ _
    · exact either _ _
    · rfl
    · exact longer _ _
    · exact longer _ _
    · rfl

private theorem bitLink : bald_elf_types.SHF_LINK_ORDER = ok 128#u64 := by
  rw [bald_elf_types.SHF_LINK_ORDER,Straight.shl _ _ (by decide)]; rfl
private theorem bitGroup : bald_elf_types.SHF_GROUP = ok 512#u64 := by
  rw [bald_elf_types.SHF_GROUP,Straight.shl _ _ (by decide)]; rfl
private theorem bitRetain : SHF_GNU_RETAIN = ok 2097152#u64 := by
  rw [SHF_GNU_RETAIN,bald_elf_types.SHF_GNU_RETAIN,Straight.shl _ _ (by decide)]; rfl
private theorem bitExclude : bald_elf_types.SHF_EXCLUDE = 2147483648#u64 := by unfold bald_elf_types.SHF_EXCLUDE; rfl
private theorem kindNote : bald_elf_types.SHT_NOTE = 7#u32 := by unfold bald_elf_types.SHT_NOTE; rfl

private theorem clear (x m : Std.U64) : x &&& m = 0#u64 ↔ x.val &&& m.val = 0 := by
  rw [← UScalar.val_and]
  exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩

theorem table_exact (word : Slice Std.U8) (shdr : bald_elf_abi.Shdr) : unlinked_patchable_entries word shdr =
    ok (shdr.sh_flags.val &&& 0x80 == 0 && bytes word == ascii "__patchable_function_entries") := by
  simp only [unlinked_patchable_entries,bitLink,bind_ok,lift,clear,sameArray]
  change (if shdr.sh_flags.val &&& 128 = 0 then _ else _) = _
  by_cases h : shdr.sh_flags.val &&& 128 = 0
  · simp only [h,ite_true]; rfl
  · simp only [h,ite_false]; rw [beq_eq_false_iff_ne.mpr h]; rfl

/-- A section that Bald keeps for itself. -/
def pinned (n : List Nat) (kind flags : Nat) : Bool :=
  flags &&& 0x80000000 == 0 && (flags &&& 0x200000 != 0 || flags &&& 0x80 == 0 && n == ascii "__patchable_function_entries" ||
    kind == 7 && flags &&& 0x280 == 0 || kept n)

theorem pinned_exact (word : Slice Std.U8) (shdr : bald_elf_abi.Shdr) :
    is_pinned_for word shdr false = ok (pinned (bytes word) shdr.sh_type.val shdr.sh_flags.val) := by
  have notes : (512#u64 ||| 128#u64 : Std.U64) = 640#u64 := by decide
  have set_ (m : Std.U64) : (shdr.sh_flags &&& m != 0#u64) = (shdr.sh_flags.val &&& m.val != 0) := by
    rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,clear]
  have kind : shdr.sh_type = 7#u32 ↔ shdr.sh_type.val = 7 := ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  simp only [is_pinned_for,bitExclude,bitRetain,bitGroup,bitLink,kindNote,bind_ok,lift,notes,set_,clear,table_exact,kind,
    Bool.false_eq_true,ite_false,ite_true,keep_exact]
  change (if (shdr.sh_flags.val &&& 0x80000000 != 0) = true then _ else if (shdr.sh_flags.val &&& 0x200000 != 0) = true then _ else
    if (_ : Bool) = true then _ else if _ then (if shdr.sh_flags.val &&& 0x280 = 0 then _ else _) else _) = _
  unfold pinned
  cases a : shdr.sh_flags.val &&& 0x80000000 == 0 <;> cases b : shdr.sh_flags.val &&& 0x200000 != 0 <;>
    cases c : shdr.sh_flags.val &&& 0x80 == 0 && bytes word == ascii "__patchable_function_entries" <;>
    cases d : shdr.sh_type.val == 7 <;> cases e : shdr.sh_flags.val &&& 0x280 == 0 <;>
    simp_all

private theorem leads (n : List Nat) (h : kept n = true) : n[0]? = some 46 := by
  have pre (k : String) (e : one (ascii k) n = true) (long : (ascii k)[0]? = some 46) : n[0]? = some 46 := by
    simp only [one,Bool.or_eq_true,beq_iff_eq,List.isPrefixOf_iff_prefix] at e
    rcases e with rfl | ⟨rest,rfl⟩
    · exact long
    · cases w : ascii k <;> simp_all
  have short (k : String) (e : (n == ascii k) = true) : one (ascii k) n = true := by rw [one,e,Bool.true_or]
  simp only [kept,Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact pre _ (short _ h) (by decide)
  · exact pre _ h (by decide)
  · exact pre _ (short _ h) (by decide)
  · exact pre _ h (by decide)
  · exact pre _ (short _ h) (by decide)
  · exact pre _ h (by decide)
  · exact pre _ h (by decide)
  · exact pre _ (short _ h) (by decide)

private theorem wider (word : Slice Std.U8) (h : kept (bytes word) = true) : pinned_name word = ok true := by
  have at_ : (bytes word)[1]? = word.val[1]?.map (·.val) := by simp [bytes]
  have short (k : String) (e : (bytes word == ascii k) = true) : one (ascii k) (bytes word) = true := by rw [one,e,Bool.true_or]
  have start (k : String) (e : one (ascii k) (bytes word) = true) : (ascii k).isPrefixOf (bytes word) = true := by
    simp only [one,dot,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at e
    rcases e with e | e
    · exact List.isPrefixOf_iff_prefix.mpr (e ▸ List.prefix_rfl)
    · exact e.1
  rw [dispatch,at_] at h
  unfold pinned_name
  rw [second,bind_ok]
  cases c : word.val[1]? with
  | none => rw [c] at h; cases h
  | some i =>
    rw [c] at h
    simp only [Option.map_some] at h ⊢
    split at h
    · rename_i m
      obtain rfl : i = 105#u8 := UScalar.eq_of_val_eq (Option.some.inj m)
      simp only [sameArray,starts,dotted_exact,bind_ok,lift,either]
      exact congrArg ok ((Bool.or_eq_true _ _).mpr (((Bool.or_eq_true _ _).mp h).imp (short _) id))
    · rename_i m
      obtain rfl : i = 102#u8 := UScalar.eq_of_val_eq (Option.some.inj m)
      simp only [sameArray,starts,dotted_exact,bind_ok,lift,either]
      exact congrArg ok ((Bool.or_eq_true _ _).mpr (((Bool.or_eq_true _ _).mp h).imp (short _) id))
    · rename_i m
      obtain rfl : i = 106#u8 := UScalar.eq_of_val_eq (Option.some.inj m)
      simp only [sameArray,starts,dotted_exact,bind_ok,lift,either]
      exact congrArg ok (h)
    · rename_i m
      obtain rfl : i = 99#u8 := UScalar.eq_of_val_eq (Option.some.inj m)
      simp only [sameArray,starts,dotted_exact,bind_ok,lift,either]
      exact congrArg ok (start _ h)
    · rename_i m
      obtain rfl : i = 100#u8 := UScalar.eq_of_val_eq (Option.some.inj m)
      simp only [sameArray,starts,dotted_exact,bind_ok,lift,either]
      exact congrArg ok (start _ h)
    · rename_i m
      obtain rfl : i = 112#u8 := UScalar.eq_of_val_eq (Option.some.inj m)
      simp only [sameArray,starts,dotted_exact,bind_ok,lift,either]
      exact congrArg ok (short _ h)
    · cases h

/-- The scan notes each of them as a candidate. -/
theorem noted (word : Slice Std.U8) (shdr : bald_elf_abi.Shdr)
    (pin : pinned (bytes word) shdr.sh_type.val shdr.sh_flags.val = true) : is_pinned word shdr = ok true := by
  have tail (byName : kept (bytes word) = true ∨ unlinked_patchable_entries word shdr = ok true) : (do
      let o ← core.slice.Slice.first word
      let b ← core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption
        (core.cmp.PartialEqShared core.cmp.PartialEqU8)) o (some 46#u8)
      if b = true then unlinked_patchable_entries word shdr else pinned_name word) = ok true := by
    have head : core.slice.Slice.first word = ok word.val[0]? := by
      cases w : word.val <;> simp [core.slice.Slice.first,w]
    have byte : (bytes word)[0]? = word.val[0]?.map (·.val) := by simp [bytes]
    have dotTest (i : Std.U8) : core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption
        (core.cmp.PartialEqShared core.cmp.PartialEqU8)) (some i) (some 46#u8) = ok (decide (i ≠ 46#u8)) := by
      have iff_ : i = 46#u8 ↔ i.val = 46 := ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
      by_cases h : i.val = 46 <;>
        simp [iff_,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,h]
    rw [head,bind_ok]
    rcases byName with listed | named
    · have at_ := leads _ listed
      rw [byte] at at_
      obtain ⟨i,is,v⟩ := Option.map_eq_some_iff.mp at_
      obtain rfl : i = 46#u8 := UScalar.eq_of_val_eq v
      rw [is,dotTest,bind_ok]
      exact wider word listed
    · have spelled := named
      rw [table_exact,ok.injEq,Bool.and_eq_true,beq_iff_eq] at spelled
      rw [beq_iff_eq.mp spelled.2] at byte
      obtain ⟨i,is,v⟩ := Option.map_eq_some_iff.mp (byte.symm.trans (show _ = some 95 by decide))
      obtain rfl : i = 95#u8 := UScalar.eq_of_val_eq v
      rw [is,dotTest,bind_ok]
      exact named
  have set_ (m : Std.U64) : (shdr.sh_flags &&& m != 0#u64) = (shdr.sh_flags.val &&& m.val != 0) := by
    rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,clear]
  simp only [is_pinned,bitRetain,bitGroup,bind_ok,lift,set_,clear]
  split
  · rfl
  rename_i plain
  replace plain : ¬(shdr.sh_flags.val &&& 0x200000 != 0) = true := plain
  simp only [pinned,Bool.and_eq_true,Bool.or_eq_true,plain,false_or] at pin
  obtain ⟨-,((no | named) | ⟨note,alone⟩) | listed⟩ := pin
  · cases no
  · have named : unlinked_patchable_entries word shdr = ok true := by
      rw [table_exact,named.1,named.2]; rfl
    split <;> first | rfl | exact tail (.inr named) | (split <;> first | rfl | exact tail (.inr named))
  · have kind : shdr.sh_type = 7#u32 := UScalar.eq_of_val_eq (beq_iff_eq.mp note)
    have solo : shdr.sh_flags.val &&& 512 = 0 := by
      rw [show 512 = 0x280 &&& 512 by decide,← Nat.and_assoc,beq_iff_eq.mp alone]; rfl
    rw [kind]
    exact ite_eq_left solo
  · split <;> first | rfl | exact tail (.inl listed) | (split <;> first | rfl | exact tail (.inl listed))

theorem keeps_pinned (word : Slice Std.U8) (shdr : bald_elf_abi.Shdr) (candidate : is_pinned word shdr = ok true) :
    keeps_pin word shdr false false = ok (pinned (bytes word) shdr.sh_type.val shdr.sh_flags.val) := by
  simp only [keeps_pin,candidate,bind_ok,ite_true,Bool.false_eq_true,ite_false,pinned_exact]

/-- In a program, exactly these candidates are roots. -/
theorem root_exact (word : Slice Std.U8) (shdr : bald_elf_abi.Shdr) (alloc : Bool) (candidate : is_pinned word shdr = ok true) :
    pin_is_root word shdr alloc false false false = ok (pinned (bytes word) shdr.sh_type.val shdr.sh_flags.val) := by
  have test : shdr.sh_flags &&& 2147483648#u64 = 0#u64 ↔ shdr.sh_flags.val &&& 0x80000000 = 0 := clear _ _
  by_cases out : shdr.sh_flags.val &&& 0x80000000 = 0
  · simp [pin_is_root,bitExclude,lift,test,out,keeps_pinned word shdr candidate]
  · simp [pin_is_root,bitExclude,lift,test,out,pinned]

open LinkObjects LinkReference

/-- The names that the reference keeps are among them. -/
theorem covers_name (n : List Nat) (h : (LinkArrays.family n).isSome ∨ n = ascii ".init" ∨ n = ascii ".fini") : kept n = true := by
  rcases h with h | rfl | rfl
  · by_contra no
    simp only [kept,one,Bool.or_eq_true,beq_iff_eq,not_or,List.isPrefixOf_iff_prefix] at no
    unfold LinkArrays.family LinkArrays.classify LinkArrays.modern LinkArrays.legacy at h
    simp [List.findSome?,Option.orElse,LinkArrays.Family.name,guard,no] at h
  · decide
  · decide

/-- Every name among them is one that GNU ld keeps. -/
theorem within_name (n : List Nat) (h : kept n = true) : Spared.keepName n = true := by
  have as_one : Spared.keepName n = ([".init",".fini",".jcr",".ctors",".dtors",".init_array",".fini_array",".preinit_array",
    "__patchable_function_entries"].any fun k => one (ascii k) n) := rfl
  simp only [as_one,List.any_cons,List.any_nil,Bool.or_false]
  have short (k : String) (e : (n == ascii k) = true) : one (ascii k) n = true := by rw [one,e,Bool.true_or]
  simp only [kept,Bool.or_eq_true] at h
  simp only [Bool.or_eq_true]
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  all_goals first
    | simp only [h,true_or,or_true]
    | simp only [short _ h,true_or,or_true]

#print axioms keep_exact
#print axioms pinned_exact
#print axioms noted
#print axioms keeps_pinned
#print axioms root_exact
#print axioms covers_name
#print axioms within_name
end SectionPins
