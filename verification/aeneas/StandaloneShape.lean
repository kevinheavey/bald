import InputFacts
import Straight

/-! An object whose one function is the only thing that a link must keep from it. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_input_facts
set_option linter.unusedSimpArgs false

abbrev Name := List Nat

def text : Name := [46,116,101,120,116]
def data : Name := [46,100,97,116,97]
def bss : Name := [46,98,115,115]
def unwind : Name := [46,101,104,95,102,114,97,109,101]

/-- A section that needs nothing kept beside the function in section `at_`: outside any group, and unloaded, an empty default
section, the unwind table or the function's own section. -/
def Harmless (at_ i : Nat) (s : bald_elf_abi.Shdr) (called : Name) : Prop :=
  s.sh_type.val ≠ 17 ∧ s.sh_flags.val &&& 512 = 0 ∧ (s.sh_flags.val &&& 2 = 0 ∨
    s.sh_size.val = 0 ∧ (called = text ∨ called = data ∨ called = bss) ∨
    s.sh_type.val = 1 ∧ (called = unwind ∧ s.sh_flags.val = 2 ∨ i = at_ ∧ (called = text ∨ (text ++ [46]) <+: called)))

def bytes (s : Slice Std.U8) : Name := s.val.map (·.val)

private theorem consts : (bald_elf_types.SHF_GROUP = ok 512#u64 ∧ bald_elf_types.SHF_ALLOC = ok 2#u64) ∧ bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
  unfold bald_elf_types.SHF_GROUP bald_elf_types.SHF_ALLOC bald_elf_types.SHF_EXECINSTR
  refine ⟨⟨?_,?_⟩,?_⟩ <;> rfl

private theorem allEq (xs ys : List Std.U8) (h : xs.length = ys.length) :
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) = ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      simp [ih ys h]
      split <;> simp_all; rfl

private theorem spelled_same (xs ys : List Std.U8) : xs.map (·.val) = ys.map (·.val) ↔ xs = ys :=
  ⟨fun h => List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) h,fun h => h ▸ rfl⟩

private theorem same (s : Slice Std.U8) {n : Std.Usize} (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (bytes s = a.val.map (·.val))) := by
  simp only [bytes,spelled_same]
  unfold core.array.equality.SliceArray.eq
  split
  · exact allEq _ _ (by assumption)
  · rename_i h
    simp [show s.val ≠ a.val from fun e => h (congrArg List.length e)]

private theorem prefix_same (s : Slice Std.U8) {n : Std.Usize} (a : Std.Array Std.U8 n) (len : s.val.length = n.val) :
    core.intrinsics.slice_prefix_mismatch s a.to_slice n = ok (if bytes s = a.val.map (·.val) then (⟨0#32⟩ : Std.I32) else ⟨1#32⟩) := by
  have la : a.val.length = n.val := a.property
  simp only [bytes,spelled_same]
  unfold core.intrinsics.slice_prefix_mismatch
  rw [ite_eq_left ⟨by simp [Slice.length,len],by simp [Slice.length,Array.to_slice,la]⟩,
    List.take_of_length_le (by omega),List.take_of_length_le (by simp [Array.to_slice,la])]
  simp [Array.to_slice]
  split <;> rfl

private theorem judged {F : Type} (inst : core.ops.function.Fn F (Std.Usize × bald_elf_abi.Shdr) (Slice Std.U8)) (f : F)
    (called : Nat → bald_elf_abi.Shdr → Slice Std.U8) (names : ∀ i s, inst.call f (i,s) = ok (called i.val s))
    (at_ i : Std.Usize) (s : bald_elf_abi.Shdr) :
    ∃ b, symbol_features.standalone_function.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3ShdrBool.call_mut inst (f,at_) (i,s) =
      ok (b,(f,at_)) ∧ (b = true ↔ Harmless at_.val i.val s (bytes (called i.val s))) := by
  unfold symbol_features.standalone_function.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3ShdrBool.call_mut
  simp only [uncurry,consts,names,same,core.slice.Slice.starts_with_u8,lift,bind_ok]
  generalize called i.val s = called_
  have size (x : Name) (h : bytes called_ = x) : called_.val.length = x.length := by rw [← h,bytes,List.length_map]
  have l5 : called_.len = 5#usize ↔ called_.val.length = 5 := by rw [UScalar.eq_equiv]; simp
  have l4 : called_.len = 4#usize ↔ called_.val.length = 4 := by rw [UScalar.eq_equiv]; simp
  have t5 := size text
  have d5 := size data
  have b4 := size bss
  have at__ : i = at_ ↔ i.val = at_.val := UScalar.eq_equiv ..
  have k17 : s.sh_type = bald_elf_types.SHT_GROUP ↔ s.sh_type.val = 17 := by unfold bald_elf_types.SHT_GROUP; exact UScalar.eq_equiv ..
  have k1 : s.sh_type = bald_elf_types.SHT_PROGBITS ↔ s.sh_type.val = 1 := by unfold bald_elf_types.SHT_PROGBITS; exact UScalar.eq_equiv ..
  have g : (s.sh_flags &&& 512#u64 != 0#u64) = true ↔ ¬ s.sh_flags.val &&& 512 = 0 := by
    rw [bne_iff_ne,Ne,UScalar.eq_equiv,UScalar.val_and]; rfl
  have al : s.sh_flags &&& 2#u64 = 0#u64 ↔ s.sh_flags.val &&& 2 = 0 := by rw [UScalar.eq_equiv,UScalar.val_and]; rfl
  have z : s.sh_size = 0#u64 ↔ s.sh_size.val = 0 := UScalar.eq_equiv ..
  have two : s.sh_flags = 2#u64 ↔ s.sh_flags.val = 2 := UScalar.eq_equiv ..
  have dt : data ≠ text := by decide
  have ut : unwind ≠ text := by decide
  have up : ¬ (text ++ [46]) <+: unwind := by decide
  have raw : List.map UScalar.val called_.val = bytes called_ := rfl
  have shorter : ∀ n, (bytes called_).length = n ↔ called_.val.length = n := fun n => by rw [bytes,List.length_map]
  simp only [uncurry,bind_ok,l5,l4,at__,k17,k1,g,al,z,two,decide_eq_true_eq,Harmless]
  by_cases c17 : s.sh_type.val = 17
  · simp [c17]; rfl
  by_cases cg : s.sh_flags.val &&& 512 = 0
  swap
  · simp [c17,cg]; rfl
  by_cases ca : s.sh_flags.val &&& 2 = 0
  · simp [c17,cg,ca]; rfl
  simp only [c17,cg,ca,ite_false,ite_true,not_true,not_false_eq_true,ne_eq,true_and,false_or]
  have w_t h : (Array.make 5#usize [46#u8,116#u8,101#u8,120#u8,116#u8] h).val.map (·.val) = text := rfl
  have w_d h : (Array.make 5#usize [46#u8,100#u8,97#u8,116#u8,97#u8] h).val.map (·.val) = data := rfl
  have w_b h : (Array.make 4#usize [46#u8,98#u8,115#u8,115#u8] h).val.map (·.val) = bss := rfl
  have w_u h : (Array.make 9#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8] h).val.map (·.val) = unwind := rfl
  have w_p h : List.map UScalar.val (Array.to_slice (Array.make 6#usize [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8] h)).val = text ++ [46] := rfl
  have fives (a : Std.Array Std.U8 5#usize) (h : called_.val.length = 5) := prefix_same called_ a h
  have fours (a : Std.Array Std.U8 4#usize) (h : called_.val.length = 4) := prefix_same called_ a h
  simp only [w_t,w_u,w_p,raw]
  have own : ∃ b, (if s.sh_type.val = 1 then
      if bytes called_ = unwind then
        if s.sh_flags.val = 2 then ok (true,f,at_)
        else if i.val = at_.val then
          if bytes called_ = text then ok (true,f,at_) else ok ((text ++ [46]).isPrefixOf (bytes called_),f,at_)
        else ok (false,f,at_)
      else if i.val = at_.val then
        if bytes called_ = text then ok (true,f,at_) else ok ((text ++ [46]).isPrefixOf (bytes called_),f,at_)
      else ok (false,f,at_)
    else ok (false,f,at_)) = (ok (b,f,at_) : Result (Bool × F × Std.Usize)) ∧ (b = true ↔ s.sh_type.val = 1 ∧
      (bytes called_ = unwind ∧ s.sh_flags.val = 2 ∨ i.val = at_.val ∧ (bytes called_ = text ∨ text ++ [46] <+: bytes called_))) := by
    by_cases k : s.sh_type.val = 1
    swap
    · exact ⟨false,by rw [ite_eq_right k],by simp [k]⟩
    by_cases i_ : i.val = at_.val <;> by_cases t : bytes called_ = text <;> by_cases u : bytes called_ = unwind <;>
      by_cases fl : s.sh_flags.val = 2 <;> simp [k,i_,t,u,fl,dt,ut,ut.symm,up,show (text ++ [46]).isPrefixOf unwind = false by decide]
  by_cases size0 : s.sh_size.val = 0
  swap
  · simp only [size0,ite_false,false_and,false_or]
    exact own
  simp only [size0,ite_true,true_and]
  by_cases five : called_.val.length = 5
  · have no : bytes called_ ≠ bss := fun h => by have := b4 h; rw [five] at this; exact absurd this (by decide)
    simp only [five,ite_true,fives,w_t,w_d]
    by_cases t : bytes called_ = text
    · exact ⟨true,by simp only [t,ite_true,bind_ok]; rfl,by simp [t]⟩
    by_cases d : bytes called_ = data
    · exact ⟨true,by simp only [d,dt,ite_true,ite_false,bind_ok]; exact Straight.pass rfl _,by simp [d]⟩
    simp only [t,d,no,ite_false,or_false,false_or,bind_ok] at own ⊢
    obtain ⟨v,run,is⟩ := own
    exact ⟨v,(Straight.pass (x := false) rfl _).trans run,is⟩
  have t : bytes called_ ≠ text := fun h => five (t5 h)
  have d : bytes called_ ≠ data := fun h => five (d5 h)
  by_cases four : called_.val.length = 4
  · simp only [four,ite_true,fours,w_b]
    by_cases b : bytes called_ = bss
    · exact ⟨true,by simp only [b,ite_true,bind_ok]; exact Straight.pass rfl _,by simp [b]⟩
    simp only [t,d,b,ite_false,or_false,false_or,bind_ok] at own ⊢
    obtain ⟨v,run,is⟩ := own
    exact ⟨v,(Straight.pass (x := false) rfl _).trans run,is⟩
  have b : bytes called_ ≠ bss := fun h => four (b4 h)
  simp only [five,four,t,d,b,ite_false,or_false,false_or,bind_ok,Bool.false_eq_true] at own ⊢
  exact own

private theorem contains (s : Slice Std.U8) (b : Std.U8) :
    core.slice.Slice.contains core.cmp.PartialEqU8 s b = ok (decide (b ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : b = c <;> simp [List.anyM, h, ih]
    rfl

private theorem counted (xs : List bald_elf_abi.Shdr) (iter : core.slice.iter.Iter bald_elf_abi.Shdr)
    (run : (core.iter.traits.iterator.IteratorSliceIter bald_elf_abi.Shdr).Yields iter xs) (n : Std.Usize) (few : n.val + xs.length ≤ Std.Usize.max) :
    ∃ ps, (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter bald_elf_abi.Shdr)).Yields ⟨iter,n⟩ ps ∧
      ps.map (fun p => (p.2,p.1.val)) = xs.zipIdx n.val := by
  induction xs generalizing iter n with
  | nil =>
    cases run with | @nil _ after stop =>
    have stop : core.slice.iter.IteratorSliceIter.next iter = _ := stop
    refine ⟨[],.nil (t := ⟨after,n⟩) ?_,rfl⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,stop]
  | cons x xs ih =>
    cases run with | @cons _ after _ _ step rest =>
    have step : core.slice.iter.IteratorSliceIter.next iter = _ := step
    simp only [List.length_cons] at few
    obtain ⟨m,add,-,next⟩ := Straight.plusSize n 1#usize (by change _ + 1 ≤ _; omega)
    have next : m.val = n.val + 1 := next
    obtain ⟨ps,more,all_⟩ := ih after rest m (by omega)
    refine ⟨(n,x) :: ps,.cons (t := ⟨after,m⟩) ?_ more,by simp only [List.map_cons,all_,List.zipIdx_cons,next]⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,add]

/-- The test accepts just a global function symbol without a version whose section is not empty, read-only and executable,
in an object whose sections are all harmless. -/
theorem standalone_exact {F : Type} (inst : core.ops.function.Fn F (Std.Usize × bald_elf_abi.Shdr) (Slice Std.U8)) (section_name : F)
    (called : Nat → bald_elf_abi.Shdr → Slice Std.U8) (names : ∀ i s, inst.call section_name (i,s) = ok (called i.val s))
    (sym : bald_elf_abi.Sym) (spelled : Slice Std.U8) (sections : Slice bald_elf_abi.Shdr) :
    ∃ b, symbol_features.standalone_function inst sym spelled sections section_name = ok b ∧
      (b = true ↔ spelled.val ≠ [] ∧ (∀ c ∈ spelled.val, c.val ≠ 64) ∧ sym.st_info.val = 18 ∧ sym.st_other.val = 0 ∧
        0 < sym.st_shndx.val ∧ sym.st_shndx.val < 0xff00 ∧
        (∃ h : sym.st_shndx.val < sections.val.length, sections.val[sym.st_shndx.val].sh_size.val ≠ 0 ∧
          sections.val[sym.st_shndx.val].sh_flags.val = 6) ∧
        ∀ i, (h : i < sections.val.length) → Harmless sym.st_shndx.val i sections.val[i] (bytes (called i sections.val[i]))) := by
  unfold symbol_features.standalone_function
  simp only [core.slice.Slice.is_empty,contains,bind_ok]
  by_cases blank : spelled.val = []
  · exact ⟨false,by simp [Slice.length,blank],by simp [blank]⟩
  rw [ite_eq_right (by simpa [Slice.length] using blank)]
  by_cases version : 64#u8 ∈ spelled.val
  · exact ⟨false,by simp [version],by simp only [Bool.false_eq_true,false_iff]; exact fun h => h.2.1 _ version rfl⟩
  rw [ite_eq_right (by simpa using version)]
  have plain : ∀ c ∈ spelled.val, c.val ≠ 64 := fun c m e => version (UScalar.eq_of_val_eq (j := 64#u8) e ▸ m)
  have kind : (bald_elf_types.STB_GLOBAL <<< 4#i32 : Result Std.U8) = ok 16#u8 := by
    unfold bald_elf_types.STB_GLOBAL; exact Straight.shl _ _ (by decide)
  have kindw : Std.U8.wrapping_shl bald_elf_types.STB_GLOBAL (IScalar.hcast .U32 4#i32) = 16#u8 := by
    unfold bald_elf_types.STB_GLOBAL; decide +kernel
  have both : 16#u8 ||| bald_elf_types.STT_FUNC = 18#u8 := by unfold bald_elf_types.STT_FUNC; decide +kernel
  have info : (sym.st_info != 18#u8) = true ↔ ¬ sym.st_info.val = 18 := by rw [bne_iff_ne,Ne,UScalar.eq_equiv]; rfl
  have other : (sym.st_other != 0#u8) = true ↔ ¬ sym.st_other.val = 0 := by rw [bne_iff_ne,Ne,UScalar.eq_equiv]; rfl
  have none_ : sym.st_shndx = 0#u16 ↔ sym.st_shndx.val = 0 := UScalar.eq_equiv ..
  have top : sym.st_shndx ≥ bald_elf_types.SHN_LORESERVE ↔ 0xff00 ≤ sym.st_shndx.val := by
    unfold bald_elf_types.SHN_LORESERVE; exact Iff.rfl
  simp only [kind,kindw,both,lift,bind_ok,info,other,none_,top]
  by_cases i_ : sym.st_info.val = 18
  swap
  · exact ⟨false,by simp [i_],by simp [i_]⟩
  by_cases o_ : sym.st_other.val = 0
  swap
  · exact ⟨false,by simp [i_,o_],by simp [o_]⟩
  by_cases n_ : sym.st_shndx.val = 0
  · exact ⟨false,by simp [i_,o_,n_],by simp [n_]⟩
  by_cases t_ : 0xff00 ≤ sym.st_shndx.val
  · exact ⟨false,by simp [i_,o_,n_,t_],by simp only [Bool.false_eq_true,false_iff]; omega⟩
  simp only [i_,o_,n_,t_,not_true,ite_false]
  obtain ⟨at_,wide,av⟩ : ∃ a : Std.Usize, core.convert.num.FromUsizeU16.from sym.st_shndx = a ∧ a.val = sym.st_shndx.val :=
    ⟨_,rfl,by
      change (BitVec.setWidth System.Platform.numBits sym.st_shndx.bv).toNat = _
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le sym.st_shndx.bv.isLt (Nat.pow_le_pow_right (by decide) (by
        rcases System.Platform.numBits_eq with h | h <;> omega)))⟩
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr) sections at_ =
      ok sections.val[sym.st_shndx.val]? := by rw [← av]; rfl
  simp only [wide,got,bind_ok]
  have flags : (2#u64 ||| 4#u64 : Std.U64) = 6#u64 := by decide +kernel
  have code (s : bald_elf_abi.Shdr) :
      symbol_features.standalone_function.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool.call_once inst () s =
        ok (decide (s.sh_size.val ≠ 0 ∧ s.sh_flags.val = 6)) := by
    unfold symbol_features.standalone_function.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool.call_once
    have a : (s.sh_size != 0#u64) = true ↔ s.sh_size.val ≠ 0 := by rw [bne_iff_ne,Ne,UScalar.eq_equiv]; rfl
    have b : s.sh_flags = 6#u64 ↔ s.sh_flags.val = 6 := UScalar.eq_equiv ..
    simp only [consts,lift,bind_ok,flags,a,b]
    by_cases h : s.sh_size.val = 0 <;> simp [h]
  by_cases there : sym.st_shndx.val < sections.val.length
  swap
  · rw [List.getElem?_eq_none (by omega)]
    exact ⟨false,by simp [core.option.Option.is_some_and],by simp [there]⟩
  rw [List.getElem?_eq_getElem there]
  simp only [core.option.Option.is_some_and,code,bind_ok]
  by_cases fits : sections.val[sym.st_shndx.val].sh_size.val ≠ 0 ∧ sections.val[sym.st_shndx.val].sh_flags.val = 6
  swap
  · exact ⟨false,by simp only [fits,decide_false,Bool.false_eq_true,ite_false],by
      simp only [Bool.false_eq_true,false_iff]; exact fun h => fits h.2.2.2.2.2.2.1.2⟩
  obtain ⟨e,start,ei,en⟩ := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec
    (core.iter.traits.iterator.IteratorSliceIter bald_elf_abi.Shdr) ⟨sections,0⟩)
  obtain ⟨ps,pairs,numbered⟩ := counted sections.val ⟨sections,0⟩ (core.iter.traits.iterator.Iterator.Yields.ofSlice sections 0) 0#usize
    (by change 0 + _ ≤ _; have := sections.property; omega)
  have begin_ : e = ⟨⟨sections,0⟩,0#usize⟩ := by cases e; simp only at ei en; rw [ei,en]
  choose verdict run is using fun p : Std.Usize × bald_elf_abi.Shdr => judged inst section_name called names at_ p.1 p.2
  obtain ⟨j,search,-⟩ := pairs.find (core.ops.function.FnMut.negate
    (symbol_features.standalone_function.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3ShdrBool inst))
    (section_name,at_) (fun p => !verdict p) (fun p _ => by
      simp only [core.ops.function.FnMut.negate]
      exact Straight.pass (run p) _)
  have iter : core.slice.Slice.iter sections = ok ⟨sections,0⟩ := rfl
  refine ⟨(ps.find? fun p => !verdict p).isNone,?_,?_⟩
  · simp only [fits,ne_eq,not_false_eq_true,and_self,decide_true,ite_true,iter,bind_ok,start]
    rw [begin_]
    simp only [core.iter.traits.iterator.Iterator.all.default,search,bind_ok,uncurry]
  · have each (i : Nat) (s : bald_elf_abi.Shdr) : (∃ p ∈ ps, p.1.val = i ∧ p.2 = s) ↔ sections.val[i]? = some s := by
      have := List.mk_mem_zipIdx_iff_getElem? (l := sections.val) (i := i) (x := s)
      rw [← this,show sections.val.zipIdx = sections.val.zipIdx (0#usize : Std.Usize).val from rfl,← numbered,List.mem_map]
      exact exists_congr fun p => and_congr_right fun _ => by rw [Prod.mk.injEq,and_comm]
    simp only [Option.isNone_iff_eq_none,List.find?_eq_none,Bool.not_eq_true',Bool.not_eq_false]
    constructor
    · intro all_
      refine ⟨blank,plain,trivial,trivial,by omega,by omega,⟨there,fits⟩,fun i h => ?_⟩
      obtain ⟨p,m,pi,ps_⟩ := (each i _).mpr (List.getElem?_eq_getElem h)
      have := (is p).mp (by simpa using all_ p m)
      rwa [pi,ps_,av] at this
    · rintro ⟨-,-,-,-,-,-,-,all_⟩ p m
      obtain ⟨h,same_⟩ := List.getElem?_eq_some_iff.mp ((each _ _).mp ⟨p,m,rfl,rfl⟩)
      have := all_ _ h
      rw [same_,← av] at this
      simpa using (is p).mpr this

/-- A closure that says the same name for each section. -/
def spells (s : Slice Std.U8) : core.ops.function.Fn Unit (Std.Usize × bald_elf_abi.Shdr) (Slice Std.U8) :=
  ⟨⟨⟨fun _ _ => ok s⟩,fun f _ => ok (s,f)⟩,fun _ _ => ok s⟩

/-- A function `f` in `.text`, in an object with nothing else. -/
theorem lone_function : symbol_features.standalone_function (spells (.from [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac)))
    ⟨1#u32,18#u8,0#u8,1#u16,0#u64,1#u64⟩ (.from [102#u8] (by simp; scalar_tac))
    (.from [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,⟨1#u32,1#u32,6#u64,0#u64,64#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩] (by simp; scalar_tac)) () = ok true := by
  obtain ⟨b,run,is⟩ := standalone_exact (spells (.from [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac))) ()
    (fun _ _ => .from [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac)) (fun _ _ => rfl)
    ⟨1#u32,18#u8,0#u8,1#u16,0#u64,1#u64⟩ (.from [102#u8] (by simp; scalar_tac))
    (.from [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,⟨1#u32,1#u32,6#u64,0#u64,64#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩] (by simp; scalar_tac))
  rw [run,is.mpr ?_]
  refine ⟨by simp,by simp,rfl,rfl,by decide,by decide,⟨by simp,by simp,by simp⟩,fun i h => ?_⟩
  simp only [Slice.from_val,List.length_cons,List.length_nil] at h
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp [Harmless,bytes,text]

#print axioms standalone_exact
end bald_input_facts
