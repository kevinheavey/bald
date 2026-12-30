import ModuleNames
import ModuleSizes

/-! Two module-definition files, `LIBRARY a` with a stack of 1 and 2, and then `NAME d.x/b` with a stack of 3, each with an export to exclude. -/
open Aeneas Aeneas.Std Result bald_pe_definition_types
namespace ModuleExamples

def text (l : List Std.U8) (short : l.length ≤ 9 := by decide) : bstr.bstring.BString := ⟨.from l (by scalar_tac)⟩

def written (n : bstr.bstring.BString) (library : Bool) (stack : DefinitionSize) (left : Std.U8) : ModuleDefinition :=
  ⟨some n,library,none,stack,.Absent,none,none,alloc.vec.Vec.new _,alloc.vec.Vec.new _,.from [.from [left] (by scalar_tac)] (by scalar_tac),
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

def first := written (text [97#u8]) true (.WithCommit 1#u64 2#u64) 120#u8
def second := written (text [100#u8,46#u8,120#u8,47#u8,98#u8]) false (.Reserve 3#u64) 121#u8

/-- **Both files together:** the second one names the output and the reserve, the first one's commit stays, and both leave out a symbol. -/
theorem merged : ∃ c, ModuleDefinition.merge first second = ok c ∧ c.name = second.name ∧ c.library = false ∧ ModuleSizes.said c.stack = some (3#u64,none) ∧
    ModuleSizes.used c.stack = some (3#u64,some 2#u64) ∧ (c.excluded_symbols.val.map fun s => s.val.map (·.val)) = [[120],[121]] := by
  have none_ : ∀ T : Type, (alloc.vec.Vec.new T).val = [] := fun _ => rfl
  obtain ⟨c,run,name_,library,_,_,_,stack,used_,_,_,_,_,excluded,_⟩ := ModuleSizes.merge_exact first second (by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [first,second,written,none_]
    scalar_tac)
  exact ⟨c,run,by rw [name_]; rfl,by rw [library]; rfl,by rw [stack]; rfl,by rw [used_]; rfl,by rw [excluded]; simp [first,second,written]⟩

/-- **The output is `d.x/b.exe`**, since the dot is the directory's, and the import library names `b.dll` if the link is said to make a DLL. -/
theorem output : (∃ r, ModuleDefinition.output_name second = ok r ∧ r.map (·.bytes.val.map (·.val)) = some [100,46,120,47,98,46,101,120,101]) ∧
    ∃ r, ModuleDefinition.image_name second false true = ok r ∧ r.map (·.bytes.val.map (·.val)) = some [98,46,100,108,108] := by
  have room : ∀ n, second.name = some n → n.bytes.val.length + 4 ≤ Std.Usize.max := by
    intro n h
    cases h
    simp [text]; scalar_tac
  obtain ⟨r,run,is⟩ := ModuleNames.output_exact second room
  obtain ⟨i,run',is'⟩ := ModuleNames.image_exact second false true room
  have shown : ∀ {o : Option bstr.bstring.BString} {l}, o.map (·.bytes.val) = some l → o.map (·.bytes.val.map (·.val)) = some (l.map (·.val)) := by
    rintro (_ | o) l h
    · cases h
    · cases h; rfl
  exact ⟨⟨r,run,shown is⟩,i,run',shown is'⟩
#print axioms merged
#print axioms output

end ModuleExamples
