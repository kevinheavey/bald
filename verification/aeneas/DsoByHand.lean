import DsoFirst
import DsoProvider
import DsoWitness

/-! A library that nobody has parsed: Bald's record of one with the symbol `f`, written down by hand. It says the same as the reference's record of the sample file, so
that examples about lookups need no assumption about how the parser reads bytes. -/
open Aeneas Aeneas.Std Result
open bald_dynamic.bald_dso_definitions
namespace bald_dynamic
namespace ByHand
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-- The name `f`. -/
def f : Slice Std.U8 := .from [102#u8] (by simp; scalar_tac)

/-- The absolute symbol of the sample file. -/
def symbol : DsoSym := ⟨0#u8,false,false,false,1#u8,false,0xfff1#u16,4#u64,7#u64,none⟩

/-- A library whose map has these entries. -/
def library (entries : List (Slice Std.U8 × DsoSym)) : SharedObject (σ := World) where
  dynsym_base := 0#usize
  rank := 0#u32
  grouped := false
  has_variant_cc := false
  has_tls_definitions := false
  has_ifunc_definitions := false
  has_version_definitions := false
  «name» := ""
  soname := alloc.vec.Vec.new _
  defs := ⟨(some ⟨entries⟩ : Option Map),none,false,⟨none⟩⟩
  strong_undefs := alloc.vec.Vec.new _
  extraction_resolved := ⟨[]⟩
  needed := alloc.vec.Vec.new _
  audit := alloc.vec.Vec.new _
  runpath := alloc.vec.Vec.new _
  refs := alloc.vec.Vec.new _
  as_needed := false
  common_checked := false
  indirect := false
  archive_mode := none
  copy_needed := false
  copied_dependency := false
  is_pie := false
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  sections := ⟨0#u8,false,.from [] (by simp),.from [] (by simp),.from [] (by simp)⟩
  e_flags := 0#u32
  aarch64_features := 0#u32

/-- What a lookup finds there. -/
theorem defines (entries : List (Slice Std.U8 × DsoSym)) (k : Slice Std.U8) (single : doubled k.val = none) :
    (library entries).definition k = ok (look ⟨entries⟩ k) := by
  have get : (library entries).defs.get k = ok (look ⟨entries⟩ k) := by
    unfold Definitions.get Definitions.get_with
    exact (Straight.pass (cells.get _) _).trans (get_look _ _)
  unfold SharedObject.definition
  refine (Straight.pass get _).trans ?_
  cases look ⟨entries⟩ k with
  | some d => rfl
  | none => exact default_single _ k single

private theorem grows (u : SharedObject (σ := World)) : u.enlarges_common symbol = ok true := by
  unfold SharedObject.enlarges_common
  rw [ite_eq_right (by simp [symbol])]
  split <;> first | (simp; done) | (rename_i h; exact absurd h (by decide))

private theorem small : core.num.U64.trailing_zeros 7#u64 = 0#u32 := by decide +kernel

private theorem least : core.cmp.impls.OrdU32.min 0#u32 core.num.U32.MAX = 0#u32 := by decide +kernel

private theorem aligned : 1#u64 <<< 0#u32 = ok 1#u64 := (Straight.shlBy 1#u64 0#u32 (by decide)).trans (congrArg ok (by decide +kernel))

/-- The same without overflow checks. -/
private theorem wrapped : Std.U64.wrapping_shl 1#u64 0#u32 = 1#u64 := by decide +kernel

/-- **The library with `f` answers as the reference reads the sample file.** -/
theorem looks : Looks (library [(f,symbol)]) sampleFile := by
  classical
  intro k _ single
  rw [defines _ _ single]
  by_cases own : k = f
  · subst own
    have name_ : letters f.val = "f" := by unfold f; rw [Slice.from_val]; decide +kernel
    refine .inr ⟨symbol,true,true,1#u64,by simp [look],grows _,?_,?_,.inr ?_⟩
    · unfold SharedObject.displaces_common
      refine (Straight.pass (grows _) _).trans ?_
      simp [symbol,library,DsoSym.is_common,DsoSym.location,core.slice.Slice.get,Slice.from_val,lift,bald_elf_types.SHN_COMMON,
        core.option.Option.is_none_or]
    · unfold SharedObject.copy_alignment
      simp [symbol,library,DsoSym.location,core.slice.Slice.get,Slice.from_val,lift,core.option.Option.filter,core.option.Option.map_or,small,least,aligned,wrapped]
    · rw [SystemLink.Stages.firsts_get,name_]
      have found : (sampleFile.symbols.toList.find? fun s => "f" ∈ SystemLink.Stages.answers s) = some sampleFile.symbols[0]! := by decide +kernel
      refine ⟨_,found,?_⟩
      decide +kernel
  · refine .inl ⟨by simp [look,own],?_⟩
    have other : letters k.val ≠ "f" := fun h => own (Slice.ext _ _ (by
      refine letters_inj (h.trans ?_); unfold f; rw [Slice.from_val]; decide +kernel))
    rw [SystemLink.Stages.firsts_get]
    have all : sampleFile.symbols.toList.flatMap SystemLink.Stages.answers = ["f"] := by decide +kernel
    refine List.find?_eq_none.mpr fun s mem => ?_
    simp only [decide_eq_true_eq]
    intro has
    have := List.mem_flatMap.mpr ⟨s,mem,has⟩
    rw [all] at this
    exact other (List.mem_singleton.mp this)

#print axioms defines
#print axioms looks
end ByHand
end bald_dynamic
