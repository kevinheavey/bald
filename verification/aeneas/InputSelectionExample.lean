import BinaryScope
import InputSelectionCases
import ScriptPlaces

/-! What the theorems about the search for inputs say of two directories, `/a` and `/b`, and one library, `/b/libx.a`. -/
open Aeneas Aeneas.Std Result CoreLink bald_input_selection
open LibraryReference (Bytes Honest candidates firstOf same_library archive_first)
open LinkReference.ScriptSource (usable library besides)
namespace InputSelectionExample

def there : String := "/b/libx.a"
def dir (d : Std.Usize) : String := if d.val = 0 then "/a" else "/b"

/-- A lookup that knows this one file. -/
def look (d : Std.Usize) (file : Std.Str) : Option String :=
  if (dir d ++ "/").toByteArray.data.toList ++ file.val.map (·.val.toUInt8) = there.toByteArray.data.toList then some there else none
def lookup : core.ops.function.FnMut Unit (Std.Usize × Std.Str) (Option String) :=
  ⟨⟨fun _ p => ok (look p.1 p.2)⟩,fun _ p => ok (look p.1 p.2,())⟩

private theorem same_bytes {a b : String} : a.toByteArray.data.toList = b.toByteArray.data.toList ↔ a = b :=
  ⟨fun h => String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h)),fun h => by rw [h]⟩

private theorem honest : Honest lookup dir (· == there) (fun _ => there) := by
  intro f d file w text
  refine ⟨(),?_⟩
  have : look d file = if (dir d ++ "/" ++ w) == there then some there else none := by
    unfold look
    unfold Bytes at text
    rw [text]
    have : (dir d ++ "/").toByteArray.data.toList ++ w.toByteArray.data.toList = (dir d ++ "/" ++ w).toByteArray.data.toList := by simp
    rw [this]
    simp only [same_bytes,beq_iff_eq]
  show ok (look d file,()) = _
  rw [this]

local instance : Disk (Except String) where
  present p := .ok (p == there)
  read _ := .ok .empty
  canonical p := .ok p
  fail e := .error e

/-- Both find `-lx` in the second directory, where only the archive is. -/
theorem library_found : ∃ paths reason, bald_input_selection.find InputSelectionCases.copy (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.Usize) lookup
      InputSelectionCases.dirs (toStr "x") false () = ok ((paths.find? (· == there)).map fun _ => there) ∧
    library (m := Except String) (fun _ => .ok true) (["/a","/b"]) "x" false = firstOf (· == there) paths reason :=
  same_library InputSelectionCases.copy _ lookup InputSelectionCases.dirs _ [0#usize,1#usize] rfl (by
      have := IteratorStream.slice InputSelectionCases.dirs
      rwa [show InputSelectionCases.dirs.val = [0#usize,1#usize] from Slice.from_val ..] at this) (toStr "x") "x" (by unfold Bytes; decide +kernel) false () (by decide +kernel)
    (by rw [show (toStr "x" : Std.Str).val.length = 1 by decide +kernel]; scalar_tac) dir (· == there) (fun _ => there) honest
    (fun p => by unfold usable; show (do let b ← Except.ok (p == there); _) = _; cases h : p == there <;> rfl) (by decide +kernel)

/-- A search for archives alone finds it too. -/
theorem only_archive : (candidates ["/a","/b"] ["libx.a"]).find? (· == there) = some there :=
  archive_first (so := "libx.so") (by decide +kernel) (by decide +kernel)

/-- The directory of the script `/usr/lib/libc.so`. -/
theorem directory : ∃ n : Std.Usize, script_directory (toStr "/usr/lib/libc.so") = ok n ∧
    if (toStr "/usr/lib/libc.so").val.take n.val = [] then besides "/usr/lib/libc.so" = "." else
      ((toStr "/usr/lib/libc.so").val.take n.val).map (·.val.toUInt8) = (besides "/usr/lib/libc.so").toByteArray.data.toList :=
  ScriptPlaces.directory_exact (by unfold Bytes; decide +kernel)

def nowhere : core.ops.function.FnMut (List (Nat × Nat)) (ScriptPlace Std.Usize Std.Usize Std.Usize) (Option (List (Nat × Nat))) :=
  ⟨⟨fun seen p => do let (r,_) ← InputSelectionCases.ask [] seen p; ok r⟩,InputSelectionCases.ask []⟩

/-- Bald looks next to a script, then in the working directory, then in both directories. -/
theorem places : find_script_input (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.Usize)
      nowhere 7#usize 8#usize InputSelectionCases.dirs [] =
    LibrarySearch.first nowhere [] (ScriptPlaces.places 7#usize 8#usize [0#usize,1#usize]) :=
  ScriptPlaces.places_in_order _ nowhere InputSelectionCases.dirs _ [0#usize,1#usize] rfl (by
    have := IteratorStream.slice InputSelectionCases.dirs
    rwa [show InputSelectionCases.dirs.val = [0#usize,1#usize] from Slice.from_val ..] at this) 7#usize 8#usize []

open BinaryScope (Event) in
/-- `-b binary` hides the input after it, and `-belf` ends that. -/
theorem scopes : ∃ v : alloc.vec.Vec Nat,
    (do let state ← [Event.input 1,.word (toStr "-b") (some (toStr "binary")),.input 2,.word (toStr "-belf") none,.input 3].foldlM BinaryScope.feed
          ((⟨none⟩ : wasm.BinaryProbeScope),alloc.vec.Vec.new Nat)
        state.1.finish state.2) = ok (⟨none⟩,v) ∧ v.val = [1,3] := by
  obtain ⟨v,run,is⟩ := BinaryScope.keeps_outside [Event.input 1,.word (toStr "-b") (some (toStr "binary")),.input 2,.word (toStr "-belf") none,.input 3]
    ⟨none⟩ (alloc.vec.Vec.new Nat) (by simp) (by simp [BinaryScope.count]; scalar_tac)
  exact ⟨v,run,is.trans (by decide +kernel)⟩

#print axioms library_found
#print axioms only_archive
#print axioms directory
#print axioms places
#print axioms scopes
end InputSelectionExample
