import LayoutBuildOptions
import DynamicFlagsCases

/-! The record for a library with a table of packed relocations, for which all other functions give fixed answers. -/
open Aeneas Aeneas.Std Result bald_layout_build_options bald_layout_dyn_sections
namespace LayoutRecordCases
export DynamicFlagsCases (FlagsNegative FlagsArm FlagsPic FlagsKeep)

instance types : Foreign Unit := by constructor <;> exact Unit

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact false | exact none | exact 0#u64 | exact 0#u32 | exact 0#usize | exact 0#u8 | exact alloc.vec.Vec.new _ | exact Slice.new _ | exact default | exact ⟨[]⟩ | exact Nat.zero_le _ | constructor!)

/-- Everything that the record doesn't depend on is empty. -/
instance calls : Calls Unit := by
  constructor <;> (intros; first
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

/-- The options of the whole link: this one also has `-Bsymbolic`. -/
def options : bald_layout_options.Options := by any
def options' : bald_layout_options.Options := { options with
  image := { options.image with shared := true }
  dynamic := { options.dynamic with now := true, dt_flags := 1#u64, dt_flags_1 := 0x88#u64, gnu_flags_1 := 1#u64 }
  symbols := { options.symbols with bsymbolic := .All } }
def scan : bald_layout_dyn_scan.ScanOptions := by any

def seen (f : bald_layout_types.DynInfo → Nat) : Option Nat := match record.match with
  | .ok (.Ok (info,_),_,_) => some (f info)
  | _ => none
def RecordUnique := seen (·.layout.gnu_flags_1.val)
def RecordNow := seen (·.layout.dt_flags.val)
def RecordCount := seen (·.layout.relacount.val)

/-- A list of the names that stay open. -/
def listed : bald_layout_options.Options := { options' with symbols := { options'.symbols with dynamic_list := some (by any) } }
def chosen (o : bald_layout_options.Options) (f : bald_layout_dyn_options.DynamicOutputOptions → Bool) : Option Bool := match (dynamic_options o scan).match with
  | .ok r => some (f r.output)
  | _ => none
/-- With a list, a library isn't symbolic. -/
def OptionList := chosen listed (·.symbolic)
def OptionSymbolic := chosen options' (·.symbolic)
end LayoutRecordCases
