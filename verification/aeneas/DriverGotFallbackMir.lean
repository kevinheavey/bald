import DriverSlotsDispatch

/-! Additional regions of the same collect projection as DriverSlotsDispatch.
The promoted comparisons at blocks 59 and 99 are against Arch::M68k
and Arch::Ppc64V1 in inputs.rs.
The projection treats promoted constants and field numbers as in the source. -/
namespace LinkReference.Equivalence.DriverGotFallback.Mir
open Aeneas.Control Boolean Data Control_bald_layout_dyn_inputs

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def get := at? data_fn_collect
private def arch := "bald_elf_types::{bald_elf_types::Arch}::"

/-- Checked multiplication has an extra intermediate result. -/
def checked := get 64 "_54.3" == some (.use (.move "_78" .u64))

private def tmp (i : Nat) := "_" ++ toString (if checked then i else i - 1)

theorem initialization :
    get 40 "_52" = some (.use (.move "_11.per_file_got" .other)) ∧
    get 40 "_55" = some (.use (.copy "_7.arch" .other)) ∧
    get 40 "_54" = some (.call "bald_got_types::{bald_got_types::GotTable}::new"
      [.move "_55" .other]) ∧
    bool_fn_collect.edge? 40 = some (.jump 41) ∧
    get 41 "_54.6" = some (.use (.bool true)) ∧
    get 41 "_59" = some (.use (.copy "_7.prepare.binding.lld" .bool)) ∧
    get 41 "_58" = some (.construct "()<bool, bool>" none [.move "_59" .bool,.move "_60" .bool]) ∧
    get 41 "_56" = some (.use (.copy "_58.0" .bool)) ∧
    get 41 "_61" = some (.use (.copy "_7.arch" .other)) ∧
    get 62 "_75" = some (.use (.copy "_61" .other)) ∧
    get 62 "_62" = some (.call (arch ++ "got_reserved") [.move "_75" .other]) ∧
    bool_fn_collect.edge? 62 = some (.jump 63) ∧
    bool_fn_collect.edge? 63 = some (.jump 64) ∧
    get 64 "_76" = some (.use (.copy "_62" .u64)) ∧
    get 64 "_77" = some (.use (.copy "_54.4" .u64)) ∧
    (if checked then get 64 "_78" =
      some (.binary (.mul .panic) (.copy "_76" .u64) (.copy "_77" .u64))
    else get 64 "_54.3" =
      some (.binary (.mul .wrap) (.move "_76" .u64) (.move "_77" .u64))) := by
  decide +kernel

/-- Reach the default word count before the multiply. The architecture-specific
special cases jump to the multiply without visiting block 62. -/
def defaultPath (arm loong aarch m68k : Bool) := project bool_fn_collect {
  entry := 41
  inputs := [("_58.0", .input "lld")]
  external := fun pc w => match w.value with
    | .call name _ =>
      if pc == 43 && name == arch ++ "is_arm" then some (.const arm)
         else if pc == 49 && name == arch ++ "is_loongarch" then some (.const loong)
         else if pc == 54 && name == arch ++ "is_aarch64" then some (.const aarch)
         else if pc == 59 && name.endsWith "::eq" then some (.const m68k) else none
    | _ => none
  stop := fun pc => match pc with
    | 62 => some (.value true)
    | 64 => some (.value false)
    | _ => none }

theorem useDefault (lld : Bool) :
    (defaultPath false false false false).map (Expr.eval fun _ => lld) = some true := by
  cases lld <;> decide +kernel

/-- At fixed addresses the descriptor bit is false for x86-64.
The lld input is the same one used for the fourth policy bit. -/
def directPath (descriptor x86 : Bool) := project bool_fn_collect {
  entry := 97
  inputs := [(tmp 79,.const false),("_56",.input "lld")]
  external := fun pc w => match w.value with
    | .call name _ => if pc == 99 && name.endsWith "::eq" then some (.const descriptor)
      else if pc == 104 && name == arch ++ "is_x86_64" then some (.const x86) else none
    | _ => none
  stop := fun pc => if pc == 110 then some (.place (tmp 101)) else none }

theorem direct (lld : Bool) :
    (directPath false true).map (Expr.eval fun _ => lld) = some (!lld) := by
  cases lld <;> decide +kernel

private def arg (i : Nat) := Arg.move (tmp i) .other

theorem reservation :
    get 113 (tmp 119) = some (.call
      "bald_iplt_table::{impl core::default::Default for bald_iplt_table::IpltTable}::default" []) ∧
    get 115 (tmp 128) = some (.other "&_52") ∧
    get 115 (tmp 127) = some (.other ("&(*" ++ tmp 128 ++ ")")) ∧
    get 115 (tmp 126) = some (.call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
      [arg 127]) ∧
    get 116 (tmp 125) = some (.other
      ("&(*" ++ tmp 126 ++ ") with_metadata(read " ++ tmp 126 ++ ".metadata)")) ∧
    get 117 (tmp 139) = some (.other ("&mut " ++ tmp 119)) ∧
    get 117 (tmp 138) = some (.other ("&two-phase-mut (*" ++ tmp 139 ++ ")")) ∧
    get 117 (tmp 124) = some (.call "bald_layout_ifunc_aliases::stubs::gather"
      [arg 125,arg 129,arg 133,arg 134,arg 138,arg 140]) ∧
    get 119 (tmp 122) = some (.use (.copy
      ("(" ++ tmp 124 ++ " as variant core::option::Option::Some)._0.0") .other)) ∧
    get 121 (tmp 154) = some (.other
      ("&(*" ++ tmp 122 ++ ") with_metadata(read " ++ tmp 122 ++ ".metadata)")) ∧
    get 121 (tmp 153) = some (.call "core::slice::{[T]}::len" [arg 154]) ∧
    get 122 (tmp 152) = some (.binary .ge (.move (tmp 153) .usize) (.int .usize 64)) ∧
    bool_fn_collect.edge? 122 = some (.branch (.move (tmp 152) .bool) 123 135) ∧
    bool_fn_collect.edge? 135 = some (.jump 136) ∧
    get 326 (tmp 514) = some (.other ("&" ++ tmp 119)) ∧
    get 326 (tmp 516) = some (.use (.copy "_7.arch" .other)) ∧
    get 326 (tmp 517) = some (.use (.copy "_56" .bool)) ∧
    get 326 (tmp 518) = some (.use (.copy (tmp 79) .bool)) ∧
    get 330 (tmp 522) = some (.use (.copy (tmp 106) .bool)) := by
  decide +kernel

def reserve := project bool_fn_collect {
  entry := 121
  external := fun _ w => match w.value with
    | .binary .ge (.move _ .usize) (.int .usize 64) => some (.input "large")
    | _ => none
  stop := fun pc => match pc with
    | 123 => some (.value true)
    | 135 => some (.value false)
    | _ => none }

theorem bypass : reserve.map (Expr.eval fun _ => decide (0 ≥ (64 : Nat))) = some false := by
  decide +kernel

#print axioms direct
#print axioms bypass
#print axioms initialization
#print axioms useDefault
#print axioms reservation
end LinkReference.Equivalence.DriverGotFallback.Mir
