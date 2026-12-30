import LayoutDynSections

/-! The record for a library with a table of packed relocations, for which all other functions give fixed answers. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_sections
namespace LayoutRecordCases

instance types : Foreign Unit := by constructor <;> exact Unit

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact false | exact none | exact 0#u64 | exact 0#u32 | exact 0#usize | exact 0#u8 | exact alloc.vec.Vec.new _ | exact Slice.new _ | exact default | exact ⟨[]⟩ | exact Nat.zero_le _ | constructor!)

/-- The words of flags are those that were asked for, and 8 for binding at once. -/
instance calls : Calls Unit := by
  constructor <;> first
    | exact fun (_ : bald_got_types.GotTable) (_ : Bool × Bool × Bool × bald_elf_types.Arch) (now _ : Bool) (old modern : Std.U64) => ok (if now then 8#u64 ||| old else old,modern)
    | (intros; first
      | exact ok false | exact ok 0#u64 | exact ok 0#usize | exact ok () | (refine ok (.Ok ?_); any; done) | (refine ok ?_; any; done) | exact fail .panic)

def metadata : bald_layout_types.DynamicMetadata := by any
def plan : DynamicSectionPlan := by any
def opts : bald_layout_dyn_options.DynamicOutputOptions := by any
def outsecs : bald_layout_script_types.OutSecs := by any
def resolution : bald_resolve_types.Resolution := by any
def got : bald_got_types.GotTable := by any
def iplt : bald_iplt_table.IpltTable := by any

/-- Ten relocations for the load address, of which seven can be packed. -/
def plan' : DynamicSectionPlan := { plan with relr_ok := true, counts := { plan.counts with relative := 10#u64, relative_unpackable := 3#u64 } }
/-- `-z now -z origin -z nodelete -z unique` -/
def opts' : bald_layout_dyn_options.DynamicOutputOptions := { opts with shared := true, policy := { opts.policy with now := true, dt_flags := 1#u64, dt_flags_1 := 0x88#u64, gnu_flags_1 := 1#u64 } }
def record := configure_dynamic_sections (σ := Unit) metadata outsecs resolution got iplt plan' opts'

def seen (f : bald_layout_types.DynInfo → Nat) : Option Nat := match record.match with
  | .ok (.Ok (info,_),_,_) => some (f info)
  | _ => none
def RecordUnique := seen (·.layout.gnu_flags_1.val)
def RecordNow := seen (·.layout.dt_flags.val)
def RecordCount := seen (·.layout.relacount.val)
end LayoutRecordCases
