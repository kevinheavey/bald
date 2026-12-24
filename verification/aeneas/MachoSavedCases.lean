import MachoPatchSaved

/-! An archive member that was renamed twice, and its record in the log. -/
open Aeneas Aeneas.Std Result
open bald_macho_patch_saved bald_macho_patch_snapshot
namespace MachoSavedCases

def member (label : String) (content : Std.U64) : MemberRecord := ⟨label,content,⟨0#u64,false,false,false⟩,.Empty,.Unlinked 5#u64⟩

def vec {α} (l : List α) (h : l.length ≤ 2 := by simp) : alloc.vec.Vec α := ⟨.from l (by scalar_tac)⟩

/-- The name after both edits of the file are undone. -/
def X22 : Option String :=
  match (undo (.from [⟨"x",true,vec [member "c" 3#u64]⟩] (by simp; scalar_tac))
    (vec [(0#usize,vec [("a",1#u64,vec [])]),(0#usize,vec [("b",2#u64,vec [])])])).match with
  | .ok r => r.val[0]?.bind fun f => f.members.val[0]?.map (·.«name»)
  | _ => none

/-- The content that an edit saves. -/
def X23 : Option Nat :=
  match (saved (.from [member "a" 7#u64] (by simp; scalar_tac))).match with
  | .ok r => r.val[0]?.map (·.2.1.val)
  | _ => none

end MachoSavedCases
