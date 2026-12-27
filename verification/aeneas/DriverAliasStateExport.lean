import Control_bald_resolve_run

/-! Operand checks for bind=*::alias and finish=bald_resolve_run::resolve_finish
with -control-data. These identify the fields to connect at the resolver
boundary. They do not assert reachability of settle or success of resolution. -/
namespace bald_script_gc_roots.DriverAliasState
open Aeneas.Control.Data Control_bald_resolve_run

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def operand (table : Table) (pc : Nat) (place : String) (i : Nat) : Option Arg := do
  match ← at? table pc place with
  | .construct _ _ args | .call _ args => args[i]?
  | _ => none

theorem bind_aliases :
    at? data_fn_bind 0 "_6" = some (.use (.copy "(*_1).inputs.options" .other)) ∧
    at? data_fn_bind 0 "_13" =
      some (.other "&(*(*_6).defsym_aliases) with_metadata(read (*_6).defsym_aliases.metadata)") ∧
    operand data_fn_bind 0 "_12" 0 = some (.move "_13" .other) ∧
    at? data_fn_bind 0 "_9" = some (.call "bald_resolve_defsym::resolve_defsym_aliases"
      [.move "_10" .other,.move "_11" .other,.move "_12" .other,.move "_18" .other,
       .move "_19" .other,.move "_23" .other,.move "_25" .other]) ∧
    at? data_fn_bind 1 "_8" = some (.use (.move "_9.1" .other)) ∧
    at? data_fn_bind 4 "_28" = some (.use (.move "_8" .other)) ∧
    at? data_fn_bind 5 "(*_1).alias_globals" = some (.use (.move "_28" .other)) := by decide

/-- Resolution field 11 is defsym_aliases. Its two neighbors are
linker_aliases and has_common. -/
theorem export_aliases :
    at? data_fn_finish 122 "_297" = some (.use (.move "_253.alias_globals" .other)) ∧
    at? data_fn_finish 160 "_424" = some (.use (.move "_297" .other)) ∧
    operand data_fn_finish 167 "_401" 11 = some (.move "_424" .other) ∧
    operand data_fn_finish 199 "_0" 0 = some (.move "_401" .other) := by decide

#print axioms bind_aliases
#print axioms export_aliases
end bald_script_gc_roots.DriverAliasState
