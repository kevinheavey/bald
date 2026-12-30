import GotRecords
import GotRelative
import RelaBytes

/-! A file of 160 zeros with a GOT of two words: name 0 is at 0x1000 in this file, and the loader finds name 1. -/
open Aeneas Aeneas.Std Result bald_output_dyn_records bald_output_dyn_records.bald_got_key
open RelaTable
namespace GotRelativeExample

-- Which foreign types and functions there are depends on the rest of the workspace.
set_option linter.unusedTactic false in
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

def slice {T : Type} (l : List T) (h : l.length ≤ 256 := by decide) : Slice T := Slice.from l (by scalar_tac)

set_option linter.unusedTactic false in
open Classical in
/-- Name 1 is the only import, no target has a tag, a resolver or merged pieces, and `bytes_of` gives the bytes of a relocation. -/
noncomputable instance : Calls Unit := by
  constructor
  all_goals first
    | exact fun (_ : Slice bald_input_types.GlobalId) (_ : Std.Usize) => ok (.Sparse ⟨[1#u32]⟩)
    | exact fun _ _ (_ : GotTarget) => ok false
    | exact fun _ _ _ (_ : bald_input_types.InputSymbolId) => ok none
    | exact fun _ _ _ (_ : bald_input_types.GlobalId) => ok none
    | exact fun _ _ _ (_ : GotTarget × Std.I64) => ok (.Ok none)
    | exact fun {T} _ x => if h : T = bald_elf_abi.Rela then
        ok (.from (RelaBytes.row (h ▸ x).r_offset (h ▸ x).r_info (h ▸ x).r_addend) (by rw [RelaBytes.long]; scalar_tac)) else fail .panic
    | intros; exact fail .panic

theorem casts : GotRelative.Casts Unit := by
  intro r
  refine ⟨.from (RelaBytes.row r.r_offset r.r_info r.r_addend) (by rw [RelaBytes.long]; scalar_tac),dite_eq_left rfl,?_⟩
  rw [Slice.from_val]
  exact ⟨RelaBytes.long _ _ _,RelaBytes.read _ _ _⟩

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

def entries : List (GotEntry × Std.U64) := [(.Addr (.Global 0#u32),0#u64),(.Addr (.Global 1#u32),8#u64)]
def names : bald_resolve_types.Resolution (σ := Unit) := { (by blank : bald_resolve_types.Resolution (σ := Unit)) with values := .from [0x1000#u64,0#u64] (by scalar_tac) }
def layout : context.RelocationLayout (σ := Unit) := { (by blank : context.RelocationLayout (σ := Unit)) with
  arch := .X86_64, got_addr := 0x4000#u64, global_flags := slice [4#u8,0#u8], got := ⟨⟨[]⟩,none,.from entries (by simp [entries]; scalar_tac),0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩ }
def dynamic : context.RelocationInfo (σ := Unit) := by blank
def out : bald_parallel_write.image.ImageMut := ⟨{ (by blank : bald_parallel_write.SharedMut Std.U8) with ptr := slice (List.replicate 160 0#u8) (by simp) }⟩

/-- What `recorded` says. -/
def address (entry : GotEntry) : Option Std.U64 := match entry with
  | .Addr (.Global g) => if g = 0#u32 then some 0x1000#u64 else none
  | _ => none

abbrev decides := GotRelative.slots (slice []) names layout dynamic () (.Sparse ⟨[1#u32]⟩)

theorem are : ∀ x ∈ layout.got.entries.val, decides.recorded x.1 = ok (.Ok (address x.1)) := by
  rw [show layout.got.entries.val = entries from alloc.vec.Vec.from_val _ _]
  have value : names.values.get 0#u32 = ok 0x1000#u64 ∧ names.values.get 1#u32 = ok 0#u64 := by
    constructor <;> simp [names,bald_resolve_types.GlobalValues.get,bald_input_types.GlobalId.index,core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref]
  have flags : layout.global_flags.val = [4#u8,0#u8] := Slice.from_val _ _
  have imports : decides.imports.contains 0#u32 = ok false ∧ decides.imports.contains 1#u32 = ok true := by
    constructor <;> simp [GotRelative.slots,bald_layout_types.GlobalSet.contains,std.collections.hash.set.HashSet.contains,std.collections.hash.set.search,core.borrow.Borrow.Blanket.borrow,
      bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]
  intro x mem
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact GotRecords.recorded (s := decides) (entry := .Addr (.Global 0#u32)) (t := .Global 0#u32) (value := 0x1000#u64) (moves := true) (addend := 0#i64) (merged := none) (size := none) rfl (by rfl)
      ⟨false,4#u8,imports.1,by show layout.global_flags.val[0]? = _; rw [flags]; rfl,value.1,by decide⟩ rfl rfl
  · exact GotRecords.recorded (s := decides) (entry := .Addr (.Global 1#u32)) (t := .Global 1#u32) (value := 0#u64) (moves := false) (addend := 0#i64) (merged := none) (size := none) rfl (by rfl)
      ⟨true,0#u8,imports.2,by show layout.global_flags.val[1]? = _; rw [flags]; rfl,value.2,by decide⟩ rfl rfl

/-- **One relocation**, for the word at 0x4000, with the address of name 0. -/
theorem example_relative : ∃ out' next, got.write_relative out (slice []) names layout dynamic () 16#usize = ok (.Ok (),out',next) ∧ next.val = 40 ∧
    Holds out.bytes.ptr.val out'.bytes.ptr.val 16 [⟨0x4000,8,0,0x1000⟩] := by
  have all : layout.got.entries.val = entries := alloc.vec.Vec.from_val _ _
  have long : out.bytes.ptr.val.length = 160 := by rw [show out.bytes.ptr.val = List.replicate 160 0#u8 from Slice.from_val _ _]; rfl
  have rows : layout.got.entries.val.filterMap (GotRelative.relative address layout.got_addr.val) = [⟨0x4000,8,0,0x1000⟩] := by rw [all]; decide
  have run := GotRelative.written casts (layout := layout) (dynamic := dynamic) (files := slice []) (resolution := names) (tags := ()) (imports := .Sparse ⟨[1#u32]⟩) rfl rfl are
    (by rw [all]; decide) out 16#usize (by rw [rows,long]; decide)
  rw [rows] at run
  exact run

#print axioms example_relative
end GotRelativeExample
