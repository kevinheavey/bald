import RootExamples
import SameTargets
import TargetRows

/-! The table of targets of file 1 of `AssembledTablesExample`: its one global, symbol 3, leads to section 1 of file 0. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_mark.bald_gc_closure.targets RunForward
open bald_input_types (InputSectionId)
open AssembledTablesExample RootExamples
namespace TargetExamples
-- Some steps are for one of the two overflow modes only.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Global 0 is symbol 3 of each file. -/
def finds : Definitions Unit := ⟨fun _ _ s => ok (if s = 3#usize then some 0#usize else none),fun _ _ => ok global.def⟩
/-- The binding of names has kept no section for the global. -/
def recorded : Slice Std.U32 := .from [0#u32] (by simp; scalar_tac)
def words : Slice Std.U64 := .from [8#u64] (by simp; scalar_tac)
def blank : Slice GcTarget := .from [(0#u64 : Std.U64)] (by simp; scalar_tac)

theorem not_top {a : Nat} {ha} (h : a < 4294967295) : (num .Usize a ha = core.num.Usize.MAX) = False := by
  refine eq_false fun eq => ?_
  have := congrArg UScalar.val eq
  rw [UScalar.ofNatCore_val_eq] at this
  have top : 4294967295 ≤ (core.num.Usize.MAX : Std.Usize).val := by scalar_tac
  omega

theorem slotted : ((0#usize : Std.Usize) != NO_SLOT) = true := by
  have : (0#usize : Std.Usize) ≠ core.num.Usize.MAX := fun eq => (not_top (a := 0) (ha := (0#usize : Std.Usize).hBounds) (by decide)).mp eq
  rw [NO_SLOT]; simpa using this

theorem ran : ∃ out, file_targets finds files 1#u32 words () recorded (Slice.new _) blank = ok out := by
  refine ⟨?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [finds,recorded,words,blank,files,object,global,symbol,header,third,first_word,NO_SLOT,AHEAD,not_top,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,PreparedFileExample.divide,PreparedFileExample.remainder]
    simp only [slotted]
    -- The first is for the mode with overflow checks.
    first
    | forward [finds,recorded,words,blank,files,object,global,symbol,header,third,first_word,NO_SLOT,AHEAD,not_top,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,PreparedFileExample.divide,PreparedFileExample.remainder]
      rfl
    | rfl

/-- Another cache, which has nothing either. -/
def other : TargetCache := .from [((0#u64 : Std.U64),fun _ => 0#u64)] (by simp; scalar_tac)
theorem ran' : ∃ out, file_targets finds files 1#u32 words () recorded other blank = ok out := by
  refine ⟨?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [other,finds,recorded,words,blank,files,object,global,symbol,header,third,first_word,NO_SLOT,AHEAD,not_top,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,PreparedFileExample.divide,PreparedFileExample.remainder]
    simp only [slotted]
    -- The first is for the mode with overflow checks.
    first
    | forward [other,finds,recorded,words,blank,files,object,global,symbol,header,third,first_word,NO_SLOT,AHEAD,not_top,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,PreparedFileExample.divide,PreparedFileExample.remainder]
      rfl
    | rfl

def leads (n : Nat) : Option bald_resolve_types.Definition := if n = 3 then some global.def else none
theorem found_ : TargetRows.Finds finds files () recorded 1#u32 leads where
  none_ sym h := by
    have h := ok_injective h
    split at h
    · cases h
    · rename_i other
      exact ite_eq_right fun eq => other (UScalar.eq_of_val_eq (by simpa using eq))
  slot sym s h := by
    have h := ok_injective h
    split at h
    · rename_i third_
      cases h
      subst third_
      refine ⟨fun eq => ?_,global.def,rfl,rfl,fun r v is at_ kept => ?_⟩
      · have := slotted
        rw [eq] at this
        simp at this
      · simp [recorded] at at_
        exact absurd at_.symm kept
    · cases h
  known n r h := by
    unfold leads at h
    split at h
    · exact defined r (Option.some.inj h)
    · cases h
  few := by rw [files_]; decide

theorem honest (cache) : TargetTable.Honest finds files () recorded cache := fun _ _ h => by
  have : ok none = ok (some _) := h
  exact absurd (ok_injective this) (by simp)

/-- The global's slot has section 1 of file 0. -/
theorem targeted : ∃ out w, file_targets finds files 1#u32 words () recorded (Slice.new _) blank = ok out ∧ out.val[0]? = some w ∧
    (GcExpand.sectionOf w).map (fun t => (t.file.val,t.section.val)) = some (0,1) := by
  obtain ⟨out,run⟩ := ran
  have words_ : words.val = [8#u64] := by simp [words]
  obtain ⟨w,at_,is⟩ := TargetRows.table_exact found_ (honest _) (by rw [words_]; simp; scalar_tac) (by rw [words_]; simp only [blank,Slice.from_val]; decide)
    (by simp [blank]) run (n := 3) (by rw [words_]; decide) (by rw [words_]; decide)
  rw [words_] at at_
  refine ⟨out,w,run,at_,?_⟩
  rcases is with ⟨⟨obj,here,short⟩,_⟩ | is
  · have : files.val[1]? = some obj := here
    rw [files_] at this
    cases this
    rw [symbols_are] at short
    exact absurd short (by decide)
  · rw [is]
    simp [leads,TargetRows.home,global,files_,SymbolEdge.homeOf,symbols_are,symbol,SymbolEdge.home]

/-- Another cache gives the same table. -/
theorem agreed : ∃ out, file_targets finds files 1#u32 words () recorded (Slice.new _) blank = ok out ∧
    file_targets finds files 1#u32 words () recorded other blank = ok out := by
  obtain ⟨out,run⟩ := ran
  obtain ⟨out',run'⟩ := ran'
  refine ⟨out,run,?_⟩
  rw [run']
  exact congrArg ok (SameTargets.tables_agree ⟨fun _ _ _ a b => ok_injective (a.symm.trans b),fun _ _ _ _ _ a b c d => by
    cases ok_injective (a.symm.trans b); exact ok_injective (c.symm.trans d)⟩ words (by simp [words]; scalar_tac) (honest _) (honest _) run run').symm

#print axioms targeted
#print axioms agreed
end TargetExamples
