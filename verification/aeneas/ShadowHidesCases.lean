import ResolveExtractShadows

/-! A group of an object (0), an archive (1), an archive of two members (2 and 3), a library (4) and an object (5). The library has
name 1, and no object has it. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_shadows
namespace ShadowHidesCases

/-- The table of names, which `hides` doesn't read. -/
instance : Foreign Unit := ⟨Unit⟩

def words {T : Type} (l : List T) (h : l.length ≤ 9 := by decide) : alloc.vec.Vec T := alloc.vec.Vec.from l (by scalar_tac)
def order : bald_resolve_extract_shadows.bald_resolve_scan_order.ScanOrder :=
  ⟨words [6#u32,6#u32,6#u32,6#u32,6#u32,6#u32],none,words [],words [0#u32,1#u32,2#u32,2#u32,4#u32,5#u32],false,false,false,false⟩
def shadows : DsoShadows where
  original_ir := ⟨[]⟩
  plugin_inputs := ⟨[]⟩
  native_plugin_references := ⟨[]⟩
  plugin_version_aliases := ⟨[]⟩
  codegen_version_aliases := ⟨[]⟩
  first_read_libraries := ⟨[]⟩
  first := ⟨[(1#usize,4#usize)]⟩
  after_group := ⟨[]⟩
  active_inputs := words []
  regular := ⟨[]⟩
  lto_objects := ⟨0#usize,0#usize⟩
  lto_references := ⟨[]⟩
  codegen := ⟨[]⟩
  needed := ⟨[]⟩

/-- A reference to name 1, whose member is input `m - 1`. -/
def asks (m : Std.U32) («local» : Bool) (n : m.val ≠ 0 := by decide) : bald_resolve_extract_shadows.bald_resolve_extract_queue.QueueEntry (σ := Unit) :=
  let member : bald_resolve_extract_shadows.bald_resolve_lazy_providers.MemberIndex := ⟨⟨m,by scalar_tac⟩⟩
  ⟨⟨⟨⟨4#usize,by scalar_tac⟩⟩,()⟩,some member,member,false,false,false,«local»,false,false,false,false⟩

/-- The same with a library for `--as-needed`. -/
def lazily : DsoShadows := { shadows with first := ⟨[]⟩, needed := ⟨[(1#usize,⟨words [4#usize],none⟩)]⟩ }

def hidden (m : Std.U32) (file : Std.Usize) («local» : Bool) (n : m.val ≠ 0 := by decide) (shadows : DsoShadows := shadows) : Option Bool :=
  match (shadows.hides (asks m «local» n) file order true).match with
  | .ok b => some b
  | _ => none

/-- From archive member 3 back to 1, and on from 1 to 2. The library lies on the first way only. -/
def HidesGroup := [hidden 2#u32 3#usize false,hidden 3#u32 1#usize false]
/-- The same reference from the library itself on, which has been read, and from the object at the start. -/
def HidesRead := [hidden 2#u32 5#usize false,hidden 2#u32 0#usize false]
/-- For a name that its file hides only an object counts. -/
def HidesLocal := [hidden 2#u32 5#usize true,hidden 2#u32 5#usize false]
/-- From archive member 3 the scan comes to the library before member 1. From input 5 it would come to it only after the member. -/
def HidesNeeded := [hidden 2#u32 3#usize false (shadows := lazily),hidden 2#u32 5#usize false (shadows := lazily)]

end ShadowHidesCases
