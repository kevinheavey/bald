import FilledWitness
import Evaluate
/-! Words of a PIE with names of one object: a function `x`, and an indirect function that only the file sees. Every kind of word gets an answer from the code. -/
open Aeneas Aeneas.Std Result bald_reloc AllPaths
namespace WordKinds.Example
open GlobalFlags GlobalFlags.Example LoaderWords.Example

/-- After the null symbol, the indirect function at offset 0 of section 1. -/
def hidden_ : bald_elf_abi.Sym := ⟨0#u32,10#u8,0#u8,1#u16,0#u64,4#u64⟩
/-- `x` is at offset 16. -/
def shown_ : bald_elf_abi.Sym := ⟨1#u32,18#u8,0#u8,1#u16,16#u64,4#u64⟩
def symbols : List bald_elf_abi.Sym := [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,hidden_,shown_]
def file : bald_input_types.ObjectFile (σ := World) := {object with symbols := .from symbols (by simp [symbols]; scalar_tac), first_global := 2#usize}
def globals : Slice bald_input_types.GlobalId := .from [0#u32] (by simp; scalar_tac)
/-- The definition of `x`. -/
def defined_ : bald_resolve_types.Global := {wanted with «def» := .Section ⟨0#u32,1#u32⟩}
def link : bald_resolve_types.Resolution (σ := World) := {rest with globals := .from [defined_] (by simp; scalar_tac), file_globals := .from [globals] (by simp; scalar_tac)}

/-- The image defines `x`, and the loader moves its address. -/
def flags : Slice Std.U8 := .from [4#u8] (by simp; scalar_tac)
def hidden : bald_input_types.InputSymbolId := ⟨0#u32,1#u32⟩
def shown : bald_input_types.InputSymbolId := ⟨0#u32,2#u32⟩
def missing : bald_input_types.InputSymbolId := ⟨0#u32,3#u32⟩

theorem listed : file.symbols.val = symbols := Slice.from_val _ _

theorem names_shown : Names file link flags shown 0#u32 4#u8 where
  symbol := by rw [listed]; decide
  global := by
    run_ok
  flags := by simp [flags,Slice.from_val]

theorem kept_local : file_global file link hidden = ok none := by
  simp [file_global,file,hidden,bald_input_types.SymbolId.index]

theorem plain (a : bald_elf_types.Arch) (t : Std.U32) : bald_reloc_scan.tp_word (σ := World) a t = ok false := rfl

/-- **The theorems about words apply to this object.** The address of `x` moves with the image, and so does that of the indirect function, whose word gets the answer of the resolver instead if it has no addend. -/
theorem words_of :
    base_relative_site file link (flags,none) shown .X86_64 (1#u32,8#i64) = ok true ∧
    base_relative_site file link (flags,none) hidden .X86_64 (1#u32,8#i64) = ok true ∧
    base_relative_site file link (flags,none) hidden .X86_64 (1#u32,0#i64) = ok false ∧
    irelative_site file link (flags,none) hidden = ok (some (.Local 0#u32 1#u32)) ∧
    irelative_site file link (flags,none) shown = ok none ∧
    base_relative_site file link (flags,none) missing .X86_64 (1#u32,0#i64) = ok false ∧
    symbolic_word_gidx file link (.Sparse ⟨[]⟩,flags) 0#usize hidden true = ok none ∧
    symbolic_word_gidx file link (.Sparse ⟨[]⟩,flags) 0#usize shown true = ok none := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [relative_site names_shown none 8#i64 (plain _ _)]; run_ok
  · rw [relative_site_local (by rw [listed]; decide) kept_local none 8#i64 (plain _ _)]; run_ok
  · rw [relative_site_local (by rw [listed]; decide) kept_local none 0#i64 (plain _ _)]; run_ok
  · rw [irelative_site_local (by rw [listed]; decide) kept_local none]; run_ok
  · rw [irelative_site_ names_shown none]; run_ok
  · exact relative_none none _ _ _ (.inl (by rw [listed]; decide))
  · exact symbolic_none _ _ _ (.inr kept_local)
  · rw [symbolic_site names_shown (.Sparse ⟨[]⟩) 0#usize (open_ := true) (named := false) (weak := false) ?_ ?_]; rfl; all_goals run_ok

/-- What the answers for the indirect function mean: the image defines it, so the loader has to move its address, or call the resolver. -/
theorem words_mean :
    (bald_elf_abi.Sym.is_undef hidden_ = ok false ∧ bald_elf_abi.Sym.is_abs hidden_ = ok false) ∧
    (bald_elf_abi.Sym.sym_type hidden_ = ok 10#u8 ∧ canonical_ifunc none (.Local 0#u32 1#u32) = ok false) := by
  have here : file.symbols.val[hidden.sym.val]? = some hidden_ := by rw [listed]; rfl
  have moves : relative_local_word file none hidden (.X86_64,1#u32) (8#i64,false) = ok true := by run_ok
  have asks : irelative_local file none hidden = ok (some (.Local 0#u32 1#u32)) := by run_ok
  have one := (relative_local file none hidden .X86_64 1#u32 8#i64 false here _ moves).1 rfl
  have two := (irelative_local_ file none hidden here _ asks).2.1 rfl
  refine ⟨one.2.resolve_left fun own => ?_,two.1,two.2.2⟩
  have none_ : got_address_site .X86_64 1#u32 = ok false := by run_ok
  exact absurd (none_.symm.trans own) (by simp)

#print axioms words_of
#print axioms words_mean
end WordKinds.Example
