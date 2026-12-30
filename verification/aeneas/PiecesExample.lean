import EvaluateSorts
import PeImportPieces

/-! **Examples for the order of import pieces**: an object, and the members of MinGW's `libkernel32.a` that a program with `GetStdHandle` and `WriteFile` loads. That library is of the
older kind: `dlltool` makes one member for the front of a DLL's table, one for each function, and one for the end. The program refers to `WriteFile` first, so its member comes first. -/
open Aeneas Aeneas.Std Result bald_pe_section_order
open PeImportKey PeImportRole PeImportPieces PeNameSort
open StableLists (sorted)
namespace PiecesExample
set_option maxRecDepth 100000

def archive := Evaluate.text "libkernel32.a"
def dll := Evaluate.text "_head_lib64_libkernel32_a"

run_def write : import_key.import_key archive.deref dll.deref 1#u8 (Evaluate.text "libkernel32s01563.o").deref
run_def front : import_key.import_key archive.deref dll.deref 0#u8 (Evaluate.text "libkernel32h.o").deref
run_def last : import_key.import_key archive.deref dll.deref 2#u8 (Evaluate.text "libkernel32t.o").deref
run_def console : import_key.import_key archive.deref dll.deref 1#u8 (Evaluate.text "libkernel32s00743.o").deref

def keys : Slice (Option (alloc.vec.Vec Std.U8)) := .from [none,some write,some front,some last,some console] (by simp; scalar_tac)
def roles : Slice Std.U8 := .from [0#u8,1#u8,0#u8,2#u8,1#u8] (by simp; scalar_tac)

/-- The keys in Bald's order. -/
def inOrder : List (Slice Std.U8) := [front.deref,console.deref,write.deref,last.deref]
theorem in_order : core.slice.Slice.sort_unstable (Shared0A.Insts.CoreCmpOrd (Slice.Insts.CoreCmpOrd core.cmp.OrdU8))
    (.from [write.deref,front.deref,last.deref,console.deref] (by simp; scalar_tac)) = ok (.from inOrder (by simp [inOrder]; scalar_tac)) := by
  refine EvaluateSorts.builtin_ok (out := inOrder) bytes_order ?_ (by decide +kernel)
  rw [Slice.from_val]
  decide +kernel

run_def numbers : import_role.ranks .alone keys roles using in_order

private theorem keys_are : keys.val = [none,some write,some front,some last,some console] := Slice.from_val ..
private theorem roles_are : roles.val = [0#u8,1#u8,0#u8,2#u8,1#u8] := Slice.from_val ..

/-- The object, the front, `GetStdHandle`, `WriteFile` and the end get higher and higher numbers. -/
theorem ranked : Ranked keys.val roles.val numbers.val := by
  refine (ranks_ok numbers_run (by rw [keys_are,roles_are]; rfl) (by rw [roles_are]; decide) (by rw [keys_are]; simp; scalar_tac)).resolve_left fun h => ?_
  have := h.2 (some write) (by rw [keys_are]; simp)
  cases this

/-! Every member has a section `.idata$4` for the lookup table and one `.idata$5` for the address table. -/

run_def lookup : name_key (Evaluate.text ".idata$4").deref
run_def address : name_key (Evaluate.text ".idata$5").deref

/-- In one output section. -/
def group (key : Std.U64) : bald_pe_write_types.OutputSectionId × Std.U64 := (3#u32,key)
def row (object place : Std.U32) (key : Std.U64) : Row := (⟨object,place⟩,group key)
def rows : List Row := [row 1#u32 3#u32 lookup,row 1#u32 4#u32 address,row 2#u32 3#u32 lookup,row 2#u32 4#u32 address,row 3#u32 3#u32 lookup,row 3#u32 4#u32 address,
  row 4#u32 3#u32 lookup,row 4#u32 4#u32 address]
/-- No name here is longer than the eight bytes in its key. -/
def called (_ : bald_pe_write_types.InputSectionRef) : List Std.U8 := Evaluate.ascii ".idata$4"

theorem table (key : Std.U64) (imports : grouped_import_key key = ok true) : Table [] called numbers.val rows (group key) :=
  ⟨imports,fun _ _ _ _ _ _ => rfl,by decide +kernel⟩

theorem made : Made keys.val roles.val := by
  rw [keys_are,roles_are]
  intro i k at_
  have clean : 0#u8 ∉ archive.val ∧ 0#u8 ∉ dll.val := by decide +kernel
  match i with
  | 0 => simp at at_
  | 1 => cases at_; exact ⟨_,_,_,_,clean.1,clean.2,rfl,(key_ok write_run)⟩
  | 2 => cases at_; exact ⟨_,_,_,_,clean.1,clean.2,rfl,(key_ok front_run)⟩
  | 3 => cases at_; exact ⟨_,_,_,_,clean.1,clean.2,rfl,(key_ok last_run)⟩
  | 4 => cases at_; exact ⟨_,_,_,_,clean.1,clean.2,rfl,(key_ok console_run)⟩
  | i+5 => simp at at_

theorem lookup_counts : grouped_import_key lookup = ok true := by run_ok
theorem address_counts : grouped_import_key address = ok true := by run_ok

/-- **The members of the DLL are together in the lookup table:** the front, the functions and the end. -/
theorem members_together :
    let order := PeNameSort.order [] numbers.val called
    let part := fun n => sorted order ((rows.filter (mine keys.val archive.val dll.val (group lookup))).filter (at_ roles.val n))
    ∃ pre post, sorted order rows = pre ++ (part 0 ++ (part 1 ++ part 2)) ++ post ∧ ∀ x, x ∈ pre ∨ x ∈ post → mine keys.val archive.val dll.val (group lookup) x = false :=
  pieces (table _ lookup_counts) ranked made (by rw [roles_are]; decide) (by decide +kernel) (by decide +kernel)

theorem piece (i : Nat) (low : 0 < i) (high : i < 5) : IsPiece keys.val archive.val dll.val i := by
  rw [IsPiece,keys_are]
  match i with
  | 1 => exact ⟨_,_,_,rfl,key_ok write_run⟩
  | 2 => exact ⟨_,_,_,rfl,key_ok front_run⟩
  | 3 => exact ⟨_,_,_,rfl,key_ok last_run⟩
  | 4 => exact ⟨_,_,_,rfl,key_ok console_run⟩

/-- Those of one table. -/
theorem own (key : Std.U64) : rows.filter (mine keys.val archive.val dll.val (group key)) = rows.filter fun r => decide (r.2 = group key) := by
  refine List.filter_congr fun r mem => ?_
  have : 0 < r.1.object.val ∧ r.1.object.val < 5 := (show ∀ r ∈ rows, 0 < r.1.object.val ∧ r.1.object.val < 5 by decide +kernel) r mem
  unfold mine
  simp [piece _ this.1 this.2]

/-- **Both tables have the functions in the same order**, so each entry of the lookup table has its slot. -/
theorem same_order : (sorted (PeNameSort.order [] numbers.val called) ((rows.filter (mine keys.val archive.val dll.val (group lookup))).filter (at_ roles.val 1))).map (·.1.object.val) =
    (sorted (PeNameSort.order [] numbers.val called) ((rows.filter (mine keys.val archive.val dll.val (group address))).filter (at_ roles.val 1))).map (·.1.object.val) :=
  same_objects (table _ lookup_counts) (table _ address_counts) ranked (by rw [own,own]; decide +kernel)

#print axioms ranked
#print axioms members_together
#print axioms same_order
end PiecesExample
