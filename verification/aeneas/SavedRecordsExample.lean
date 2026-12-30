import MachoSavedRecords

/-! An archive with a linked member and one left out, each of which an edit changes, for which the assumptions about the log hold. -/
open Aeneas Aeneas.Std Result
open bald_macho_patch_saved bald_macho_patch_snapshot
open MachoSavedRecords
namespace SavedRecordsExample

def vec {α} (l : List α) (h : l.length ≤ 2 := by simp) : alloc.vec.Vec α := ⟨.from l (by scalar_tac)⟩
def linked (label : String) (content : Std.U64) : MemberRecord :=
  ⟨label,content,⟨0#u64,false,false,false⟩,.Empty,.Linked ⟨none,vec [⟨content,9#u64,true,[1#u8]⟩]⟩⟩
def left (label : String) : MemberRecord := ⟨label,3#u64,⟨0#u64,false,false,false⟩,.Empty,.Unlinked 5#u64⟩
def file (a b : String) (content : Std.U64) : FileRecord := ⟨"x",true,vec [linked a content,left b]⟩
def start : List FileRecord := [file "a" "b" 7#u64]

/-- **Both edits are undone.** The first renames the linked member and changes its section, and the second renames the other one. -/
theorem undone : ∃ first second r, saved (file "a" "b" 7#u64).members.deref = ok first ∧ saved (file "c" "b" 8#u64).members.deref = ok second ∧
    undo (.from [file "c" "d" 8#u64] (by scalar_tac)) (vec [(0#usize,first),(0#usize,second)]) = ok r ∧ r.val = start := by
  obtain ⟨first,save,_⟩ := saved_exact (file "a" "b" 7#u64).members.deref
  obtain ⟨second,save',_⟩ := saved_exact (file "c" "b" 8#u64).members.deref
  have same (a b c d : String) (x y : Std.U64) : SameFile (file a b x) (file c d y) :=
    ⟨rfl,rfl,.cons ⟨rfl,rfl,.linked rfl (.cons ⟨rfl,rfl⟩ .nil)⟩ (.cons ⟨rfl,rfl,.unlinked _⟩ .nil)⟩
  have one : Trial start [file "c" "b" 8#u64] [(0#usize,first)] := .edit (i := 0#usize) .begin (by decide) save (same ..)
  have two : Trial start [file "c" "d" 8#u64] [(0#usize,first),(0#usize,second)] := .edit (i := 0#usize) one (by decide) save' (same ..)
  obtain ⟨r,run,is⟩ := undo_exact two (vec [(0#usize,first),(0#usize,second)]) (.from [file "c" "d" 8#u64] (by scalar_tac)) rfl rfl
  exact ⟨first,second,r,save,save',run,is⟩

#print axioms undone
end SavedRecordsExample
