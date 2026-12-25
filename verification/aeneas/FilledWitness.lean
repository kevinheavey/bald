import LoaderWords
import FlagWitness
/-! A word for which `filled` says something: it holds the address of a name that no input of a PIE has, and the loader may write to code. -/
open Aeneas Aeneas.Std Result bald_reloc AllPaths
-- The fields of an object are found one by one.
set_option linter.unusedTactic false
namespace LoaderWords.Example
open GlobalFlags GlobalFlags.Example WordKinds

/-- No relocation type but that of a 64-bit address matters, which isn't only for the loader. -/
instance : ForeignCalls World := ⟨fun _ _ => ok false,fun _ _ => ok false⟩

/-- An object without sections. -/
def object : bald_input_types.ObjectFile (σ := World) := by
  repeat' first
  | exact alloc.vec.Vec.new _
  | exact none
  | exact false
  | exact 0#usize
  | exact 0#u64
  | exact 0#u32
  | exact 0#u16
  | exact 0#u8
  | exact ⟨[]⟩
  | exact ()
  | exact Array.repeat _ 0#u32
  | exact .from [] (by simp)
  | constructor!

def files : Slice (bald_input_types.ObjectFile (σ := World)) := .from [] (by simp)

/-- The names of the link: only the one that is missing. -/
def names : bald_resolve_types.Resolution (σ := World) := {rest with globals := .from [wanted] (by simp; scalar_tac)}

/-- With `-z notext`. -/
def rules : WeakPolicy := ⟨161#u8,false,false⟩

/-- What the flags say. -/
theorem settled : Settled files names rules 0#u32 wanted false (canonical_ifunc none (.Global 0#u32) = ok true) False 161#u8 := by
  constructor <;> simp [has,Library,Moves,Own,Open,wanted,canonical_ifunc,rules]
  rfl

end LoaderWords.Example
namespace LoaderWords
open GlobalFlags GlobalFlags.Example WordKinds Example

/-- **The assumptions of `filled` hold together.** This word is left to the loader. -/
theorem filled_holds : ∃ moving own, relative_global_word names (161#u8,none) 0#u32 (.X86_64,1#u32) (0#i64,decide (0#i64 = 0#i64)) = ok moving ∧
    named_word object (.Sparse ⟨[]⟩,161#u8) 0#u32 = ok false ∧ undefined_weak_word object names 0#usize 161#u8 0#u32 = ok true ∧ irelative_global object (161#u8,none) 0#u32 = ok own ∧
    (Library wanted ∨ false = true ∨ Open rules wanted false ∧ (has 161#u8 128#u8 ∨ Writable object 0#usize) ∨ Moves files names 0#u32 wanted ∧
      (¬Fixed names 0#u32 ∨ Own files names 0#u32 wanted false ∧ canonical_ifunc none (.Global 0#u32) = ok false)) := by
  have word := settled
  have others : bald_reloc_scan.loader_type_word (σ := World) .X86_64 1#u32 = ok false := rfl
  have fixed : names.absolute_assigned.val.Pairwise fun a b => a.val < b.val := by simp [names,rest]
  have none_ : bald_layout_types.GlobalSet.contains (.Sparse ⟨[]⟩) (0#u32 : bald_input_types.GlobalId) = ok false := by
    simp [bald_layout_types.GlobalSet.contains,std.collections.hash.set.HashSet.contains,std.collections.hash.set.search]
  have text : bald_reloc_scan.GF_NOTEXT_WORD = ok 128#u8 := by unfold bald_reloc_scan.GF_NOTEXT_WORD; rfl
  have bits : (161#u8 &&& 4#u8 : Std.U8) = 0#u8 ∧ (16#u8 ||| 1#u8 : Std.U8) = 17#u8 ∧ (161#u8 &&& 1#u8 : Std.U8) = 1#u8 ∧ (161#u8 &&& 17#u8 : Std.U8) = 1#u8 := by decide
  obtain ⟨b3,b5,b6,b8⟩ := bits
  have h2 : named_word object (.Sparse ⟨[]⟩,161#u8) 0#u32 = ok false := by
    unfold named_word exported_ifunc
    simp [dynamic,ifunc,interposable,lift,none_,b5,b8]
  have h3 : undefined_weak_word object names 0#usize 161#u8 0#u32 = ok true := by
    have index : bald_input_types.GlobalId.index 0#u32 = ok (UScalar.cast .Usize (0#u32 : Std.U32)) := rfl
    have here_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) names.globals (UScalar.cast .Usize (0#u32 : Std.U32)) = ok wanted := by
      have at_ : names.globals.val[(UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize).val]? = some wanted := by simp [names]
      show Slice.index_usize names.globals.slice _ = _
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq]
      rw [show names.globals.slice.val[_]? = _ from at_]
    unfold undefined_weak_word
    simp only [index,here_,bind_ok]
    simp [wanted,interposable,text,lift,b6]
  have h4 : ∃ own, irelative_global object (161#u8,none) 0#u32 = ok own := by
    unfold irelative_global
    exact ⟨none,by simp [ifunc,lift,bald_got_key.GotTarget.global]⟩
  have h1 : ∃ moving, relative_global_word names (161#u8,none) 0#u32 (.X86_64,1#u32) (0#i64,decide (0#i64 = 0#i64)) = ok moving := by
    unfold relative_global_word
    exact ⟨false,by simp [base,lift,b3,got_address_site,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]⟩
  obtain ⟨own,h4⟩ := h4
  obtain ⟨moving,h1⟩ := h1
  exact ⟨moving,own,h1,h2,h3,h4,(filled word (fun h => h.elim) (by simp [names]) none_ ⟨false,rfl⟩ (by simp [object]) others fixed h1 h2 h3 h4).1 (.inr (.inr (.inl rfl)))⟩
#print axioms filled_holds

end LoaderWords
