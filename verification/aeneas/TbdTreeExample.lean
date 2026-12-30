import TbdTree
import TbdExample

/-! The tree of a JSON stub of a library with two functions, as Bald and the Lean linker read it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_tbd_lines RustText
namespace TbdTreeExample
open TbdExample (keeper want versions)
set_option maxRecDepth 100000

abbrev Json := Lean.Json
def tree : Json := .mkObj [
  ("tapi_tbd_version",.num 5),
  ("main_library",.mkObj [
    ("target_info",.arr #[.mkObj [("target",.str "arm64-macos")]]),
    ("install_names",.arr #[.mkObj [("name",.str "/a")]]),
    ("exported_symbols",.arr #[.mkObj [("text",.mkObj [("global",.arr #[.str "_a"]),("weak",.arr #[.str "_w"])])]])])]
-- The Lean linker's parser gives this tree.
#guard (Lean.Json.parse "{\"tapi_tbd_version\":5,\"main_library\":{\"target_info\":[{\"target\":\"arm64-macos\"}],\"install_names\":[{\"name\":\"/a\"}],\"exported_symbols\":[{\"text\":{\"global\":[\"_a\"],\"weak\":[\"_w\"]}}]}}").toOption == some tree

set_option maxHeartbeats 0 in
run_def found : bald_macho_tbd_lines.tree.read (σ := Unit) true keeper tree (some want) ()

/-- **Both find one library with two names in it, and say the same about it.** -/
theorem tree_same : ∃ st l, MachoLink.Read.readTree tree = .ok [st] ∧ st.choose "a" ⟨.arm64,1⟩ false = some l ∧ found.lists.exports.val.length = 2 ∧ MachoLink.Bald.Stub.SameFile (fun _ => true) (bald_macho_tbd_lines.file found) [l] := by
  have some_ : (match MachoLink.Read.readTree tree with | .ok [st] => (match st.choose "a" ⟨.arm64,1⟩ false with | some _ => true | none => false) | _ => false) = true := by decide +kernel
  split at some_
  · rename_i st e
    split at some_
    · rename_i l c
      obtain ⟨_,h,same⟩ := tree_ok (keeper := keeper) (keep := ()) (asked := fun _ => true) (rt := true) ⟨fun _ => rfl,rfl⟩ (fun x => by cases x) versions (want := want) (link := ⟨.arm64,1⟩) ⟨by decide +kernel,by decide +kernel⟩
        found_run "a" e c
      cases h
      exact ⟨st,l,e,c,by decide +kernel,same⟩
    · cases some_
  · cases some_
#print axioms tree_same
end TbdTreeExample
