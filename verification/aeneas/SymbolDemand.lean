import ElfReplacePopulation
import Straight

/-! What an external symbol of an input means for archive extraction. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_elf_replace_population
open bald_elf_replace_reach.input
namespace SymbolDemand
set_option linter.unusedSimpArgs false

def bind (s : bald_elf_replace_elf.Symbol) : Nat := s.info.val / 16

/-- A name without a version that is not a section boundary. -/
structure Plain (l : List Std.U8) : Prop where
  some_ : l ≠ []
  bare : 0x40#u8 ∉ l
  start : ¬ [0x5f#u8,0x5f#u8,0x73#u8,0x74#u8,0x61#u8,0x72#u8,0x74#u8,0x5f#u8] <+: l
  stop : ¬ [0x5f#u8,0x5f#u8,0x73#u8,0x74#u8,0x6f#u8,0x70#u8,0x5f#u8] <+: l

/-- Only a strong undefined symbol loads a member. A weak one uses a definition if there is one. -/
def meaning (s : bald_elf_replace_elf.Symbol) : External :=
  if s.shndx.val = 0 then (if bind s = 1 then .Demand else .WeakReference)
  else .Definition (if bind s = 1 then .Strong else .Weak)

private theorem prefixed (s : Slice Std.U8) {n : Std.Usize} (a : Std.Array Std.U8 n) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 s a.to_slice = ok (decide (a.val <+: s.val)) := by
  rw [core.slice.Slice.starts_with_u8]
  refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) :=
    List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)
  refine List.isPrefixOf_iff_prefix.trans (Iff.trans ?_ decide_eq_true_iff.symm)
  have view : a.to_slice.val = a.val := by simp [Array.to_slice]
  rw [view]
  refine List.prefix_iff_eq_take.trans (Iff.trans ?_ List.prefix_iff_eq_take.symm)
  rw [List.length_map,← List.map_take]
  exact inj.eq_iff

private theorem includes (b : Std.U8) : ∀ l : List Std.U8, List.anyM (core.cmp.PartialEqU8.eq b) l = ok (decide (b ∈ l))
  | [] => rfl
  | x :: l => by
    rw [List.anyM]
    by_cases e : b = x
    · subst e; simp [core.cmp.PartialEqU8]; rfl
    · have rest := includes b l
      simp only [core.cmp.PartialEqU8] at rest ⊢
      simp [e,rest]

theorem external_exact (s : bald_elf_replace_elf.Symbol) (term : Slice Std.U8) :
    ∃ r, external s term = ok r ∧ ∀ e, r = some e ↔ Plain term.val ∧ (bind s = 1 ∨ bind s = 2) ∧ e = meaning s := by
  obtain ⟨b,bindRun,bindVal⟩ : ∃ b, bald_elf_replace_elf.Symbol.binding s = ok b ∧ b.val = bind s := by
    refine ⟨_,Straight.shr s.info 4#i32 (by decide),?_⟩
    change (s.info.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  have start := prefixed term (Array.make 8#usize [95#u8,95#u8,115#u8,116#u8,97#u8,114#u8,116#u8,95#u8])
  have stop := prefixed term (Array.make 7#usize [95#u8,95#u8,115#u8,116#u8,111#u8,112#u8,95#u8])
  change _ = ok (decide ([0x5f#u8,0x5f#u8,0x73#u8,0x74#u8,0x61#u8,0x72#u8,0x74#u8,0x5f#u8] <+: term.val)) at start
  change _ = ok (decide ([0x5f#u8,0x5f#u8,0x73#u8,0x74#u8,0x6f#u8,0x70#u8,0x5f#u8] <+: term.val)) at stop
  have version : core.slice.Slice.contains core.cmp.PartialEqU8 term 64#u8 = ok (decide (0x40#u8 ∈ term.val)) := includes _ _
  have refuse (no : ¬ Plain term.val) : ∀ e, (none : Option External) = some e ↔ Plain term.val ∧ (bind s = 1 ∨ bind s = 2) ∧ e = meaning s :=
    fun e => ⟨(fun h => by cases h),fun h => (no h.1).elim⟩
  simp only [external,core.slice.Slice.is_empty,version,start,stop,bindRun,lift,bind_ok,bind_tc_ok]
  by_cases a : term.val = []
  · have : term.length = 0 := by simp [Slice.length,a]
    simp only [this,decide_true,ite_true]
    exact ⟨_,rfl,refuse fun p => p.some_ a⟩
  have size : ¬ term.length = 0 := by simpa [Slice.length] using a
  simp only [size,decide_false,Bool.false_eq_true,ite_false]
  by_cases c : 0x40#u8 ∈ term.val
  · simp only [c,decide_true,ite_true]
    exact ⟨_,rfl,refuse fun p => p.bare c⟩
  simp only [c,decide_false,Bool.false_eq_true,ite_false]
  by_cases d : [0x5f#u8,0x5f#u8,0x73#u8,0x74#u8,0x61#u8,0x72#u8,0x74#u8,0x5f#u8] <+: term.val
  · simp only [d,decide_true,ite_true]
    exact ⟨_,rfl,refuse fun p => p.start d⟩
  simp only [d,decide_false,Bool.false_eq_true,ite_false]
  by_cases f : [0x5f#u8,0x5f#u8,0x73#u8,0x74#u8,0x6f#u8,0x70#u8,0x5f#u8] <+: term.val
  · simp only [f,decide_true,ite_true]
    exact ⟨_,rfl,refuse fun p => p.stop f⟩
  simp only [f,decide_false,Bool.false_eq_true,ite_false]
  have plain : Plain term.val := ⟨a,c,d,f⟩
  have accept (x : External) (known : bind s = 1 ∨ bind s = 2) (is : x = meaning s) :
      ∀ e, some x = some e ↔ Plain term.val ∧ (bind s = 1 ∨ bind s = 2) ∧ e = meaning s :=
    fun e => ⟨fun h => ⟨plain,known,(Option.some.inj h).symm.trans is⟩,fun h => congrArg some (is.trans h.2.2.symm)⟩
  split
  · have one : bind s = 1 := bindVal.symm
    split
    · rename_i z
      exact ⟨_,rfl,accept _ (.inl one) (by simp [meaning,z,one]; rfl)⟩
    · rename_i z
      have : s.shndx.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
      exact ⟨_,rfl,accept _ (.inl one) (by simp [meaning,this,one])⟩
  · have two : bind s = 2 := bindVal.symm
    split
    · rename_i z
      exact ⟨_,rfl,accept _ (.inr two) (by simp [meaning,z,two]; rfl)⟩
    · rename_i z
      have : s.shndx.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
      exact ⟨_,rfl,accept _ (.inr two) (by simp [meaning,this,two])⟩
  · rename_i x y
    refine ⟨_,rfl,fun e => ⟨(fun h => by cases h),fun h => ?_⟩⟩
    rcases h.2.1 with h | h
    · exact (x (UScalar.eq_of_val_eq (bindVal.trans h))).elim
    · exact (y (UScalar.eq_of_val_eq (bindVal.trans h))).elim

#print axioms external_exact
end SymbolDemand
