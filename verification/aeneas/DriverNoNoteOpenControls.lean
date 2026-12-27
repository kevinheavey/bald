import DriverNoNoteOpen

/-! An encoder that cannot write even one empty-payload property.
The actual loop reaches the error on a nonempty iterator. -/
namespace DriverNoNoteOpen.Controls
open Aeneas Aeneas.Std Result bald_output_notes

inductive Reject | writer

scoped instance reject : Foreign Reject where
  function0 _ _ _ _ := fail .panic

def prop : NoteBytes.Property := ⟨0#u32,0#u32,0#u32,.Empty,0#u64⟩

theorem notGrows : ¬ @NoteBytes.Grows Reject reject := by
  intro g
  obtain ⟨_,bad,_⟩ := g (alloc.vec.Vec.new _) prop (by
    change 0 + 8 ≤ Std.Usize.max
    scalar_tac)
  change (fail .panic : Result (alloc.vec.Vec Std.U8)) = ok _ at bad
  simp at bad

theorem rejects {xs : Slice NoteBytes.Property} {k : Nat} {p : NoteBytes.Property}
    (at_ : xs.val[k]? = some p) (bytes : alloc.vec.Vec Std.U8) :
    @properties_note_loop1.body Reject reject .X86_64 false ⟨xs,k⟩ bytes = fail .panic := by
  unfold properties_note_loop1.body
  simp only [FileParts.next_some at_,bind_ok,uncurry_apply_pair]
  have f : @add_property Reject reject bytes p false false = fail .panic := rfl
  simp [bald_elf_types.Arch.big_endian,f]

theorem sensitive (bytes : alloc.vec.Vec Std.U8) :
    let xs : Slice NoteBytes.Property := .from [prop] (by scalar_tac)
    @properties_note_loop1.body Reject reject .X86_64 false ⟨xs,0⟩ bytes = fail .panic ∧
    ∃ v, @properties_note_loop1.body Reject reject .X86_64 false ⟨xs,1⟩ bytes = ok v := by
  intro xs
  refine ⟨rejects (p := prop) rfl bytes,?_⟩
  unfold properties_note_loop1.body
  have last : 1 = xs.val.length := rfl
  rw [last]
  simp only [FileParts.next_none,bind_ok,uncurry_apply_pair]
  exact ⟨_,rfl⟩

#print axioms notGrows
#print axioms rejects
#print axioms sensitive
end DriverNoNoteOpen.Controls
