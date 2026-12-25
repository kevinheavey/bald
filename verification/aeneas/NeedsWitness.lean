import ListedNeeds
import OwnVersions

/-! An example, so that the assumptions can hold together: two versions of one library, for three symbols and the other name of a copied variable, and a version script
with two named nodes and one without a name. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId)
open PartialLoop (Gives)
open ListedNeeds (assigned)
open VersionText (names_plain)
namespace NeedsWitness

inductive World : Type
instance kinds : Foreign World := by constructor <;> exact Unit

macro "blank" : tactic => `(tactic| repeat' first
  | exact (none : Option _) | exact false | exact (0#u8) | exact (0#u16) | exact (0#u32) | exact (0#u64) | exact (0#usize) | exact () | exact ""
  | exact (Slice.from [] (by simp)) | exact (alloc.vec.Vec.from [] (by simp)) | exact (⟨[]⟩ : std.collections.hash.set.HashSet _) | constructor!)

def anyLibrary : bald_dynamic.SharedObject (σ := World) := by blank
def anyGlobal : bald_resolve_types.Global (σ := World) := by blank

def bytes (l : List Std.U8) (h : l.length ≤ 4) : Slice Std.U8 := .from l (by scalar_tac)
def one : Slice Std.U8 := bytes [86#u8,49#u8] (by simp)
def two : Slice Std.U8 := bytes [86#u8,50#u8] (by simp)
def library : bald_dynamic.SharedObject (σ := World) := { anyLibrary with soname := ⟨bytes [99#u8] (by simp)⟩ }
def libraries : Slice (bald_dynamic.SharedObject (σ := World)) := .from [library] (by simp; scalar_tac)
def table : alloc.vec.Vec Std.U8 := .from [0#u8] (by simp; scalar_tac)

def uses : needs.Uses (σ := World) (Slice Std.U8) where
  lld := false
  provided := .from [.Ok (0#u32,one),.Err 1#u16,.Ok (0#u32,two)] (by simp; scalar_tac)
  dynsyms := .from [0#u32,1#u32,2#u32] (by simp; scalar_tac)
  globals := .from [anyGlobal,anyGlobal,anyGlobal] (by simp; scalar_tac)
  aliases := .from [some (0#u32,one),none] (by simp; scalar_tac)
  features := .from [] (by simp)

/-- The numbers, then for each library the place of its name and the numbers and places of its versions, and the strings. -/
def observed : Option (List Nat × List (Nat × List (Nat × Nat)) × List Nat) :=
  match (needs.assign Shared0SliceU8.Insts.Bald_layout_dyn_stringsNeedsName table libraries (.from [] (by simp)) 0#u16 uses).match with
  | .ok (.Ok (symbols,records),table) => some (symbols.val.map (·.val),
      records.val.map fun need => (need.soname_off.val,need.auxes.val.map fun r => (r.index.val,r.«name».val)),table.val.map (·.val))
  | _ => none

#guard observed == some ([0,2,1,3,2,1],[(7,[(3,4),(2,1)])],[0,86,49,0,86,50,0,99,0])

/-- The theorem holds for these symbols: the third one has the number of a record. -/
theorem numbered : Gives (needs.assign Shared0SliceU8.Insts.Bald_layout_dyn_stringsNeedsName table libraries (.from [] (by simp)) 0#u16 uses)
    fun r => ∀ symbols records, r.1 = .Ok (symbols,records) → symbols.val.length = 6 ∧ records.val ≠ [] := by
  refine Gives.imp (assigned names_plain table libraries _ 0#u16 uses (by simp [uses]) (by simp)) fun r good symbols records eq => ?_
  obtain ⟨l,is⟩ := good symbols records eq
  refine ⟨by rw [← is.numbers.length_eq]; simp [uses,LinkedVersions.asked],?_⟩
  obtain ⟨n,_,k,e,at_,_⟩ := (ListedNeeds.partners is.numbers).1 (.inl ((0#u32,one),true)) (by simp [uses,LinkedVersions.asked,LinkedVersions.firm,LinkedVersions.ofProvided])
  obtain ⟨_,_,need,h,_⟩ := is.leads k e at_
  exact List.ne_nil_of_mem h

/-- The names of the nodes. -/
def script : core.iter.traits.iterator.Iterator (List (Option (Slice Std.U8))) (Option (Slice Std.U8)) := { next := fun xs => ok (xs.head?,xs.tail) }
def nodes : List (Option (Slice Std.U8)) := [some one,none,some two]
/-- Only the record of the file. -/
def nothing : own.Own (Slice Std.U8) := ⟨.from [⟨1#u16,1#u16,0#u32,0#u32,.from [] (by simp)⟩] (by simp; scalar_tac),⟨[]⟩⟩

theorem defined : Gives (own.Own.define_nodes Shared0SliceU8.Insts.Bald_layout_dyn_stringsNeedsName script nothing table nodes (some 0#usize))
    fun r => ∀ numbers, r.1 = .Ok numbers → numbers.val.length = 3 := by
  refine Gives.imp (OwnVersions.nodes_numbered names_plain script nodes nodes (.cons rfl (.cons rfl (.cons rfl (.nil (t := []) rfl))))
    (has := nothing) (table := table) ⟨?_,?_,?_,?_⟩ (by simp [nothing]) _) fun r h numbers eq => (h numbers eq).2.2.1
  · intro i d h
    cases i with
    | zero => obtain rfl : _ = d := by simpa [nothing] using h
              rfl
    | succ i => simp [nothing] at h
  · intro n v h; simp [nothing,MapLooks.look] at h
  · simp [nothing]
  · intro i d h; simp [nothing] at h

#print axioms numbered
#print axioms defined
end NeedsWitness
