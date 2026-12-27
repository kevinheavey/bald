import Control_bald_resolve_run

/-! Use the BinderResult selections with -control-data merge -control-data finish.
Follow the returned place back through the aggregate and its field temporaries.
A missing or ambiguous write has no interpretation. -/
namespace LinkReference.Equivalence.DriverFinishFields
open Aeneas.Control Data Control_bald_resolve_run
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def sites : View Nat where
  emit pc _ := if pc ∈ [57,58,121,122,132,133,134,152,153,154,155,156,157,158,159,
      160,161,162,163,164,165,166,167,199,353,473] then [pc] else []

def normal := [57,58,121,122,132,133,134,152,153,154,155,156,157,158,159,
  160,161,162,163,164,165,166,167,199]

theorem routes (w : List Nat) : Returns fn_finish sites w ↔
    w ∈ [[473],[57,58,121,122,132,133,134,353],normal] := by
  apply traces_exact (budget := 450)
  rfl

inductive Source where
  | localVar (name : String)
  | flag (name : String)
  | keys | empty | absent | discarded | rejected | length | cloned
  deriving DecidableEq, Repr

private def source (writes : List Write) (a : Arg) : Option Source := do
  let .move p _ := a | none
  let [w] := writes.filter (·.place == p) | none
  match w.value with
  | .use (.move x .other) => some (.localVar x)
  | .use (.copy x .bool) => some (.flag x)
  | .other "&(*_117)" => some .keys
  | .construct ty (some 0) [] => if ty.startsWith "core::option::Option<" then some .absent else none
  | .call "alloc::vec::{alloc::vec::Vec<T>}::new" [] => some .empty
  | .call "std::collections::hash::map::{impl core::default::Default for std::collections::hash::map::HashMap<K, V, S, alloc::alloc::Global>}::default" [] =>
    some .discarded
  | .call "bald_resolve_types::{impl core::default::Default for bald_resolve_types::RejectedSymbols}::default" [] =>
    some .rejected
  | .call "alloc::vec::{alloc::vec::Vec<T>}::len" [.move "_428" .other] => some .length
  | .call "alloc::vec::{impl core::clone::Clone for alloc::vec::Vec<T>}::clone" [.move "_437" .other] =>
    some .cloned
  | _ => none

/-- Follow Ok's payload, in declaration order, on the normal suffix. -/
def decode (t : Table) : Option (List Source) := do
  let some (.construct ty (some 0) [.move p .other]) := Data.at? t 199 "_0" | none
  guard (ty.startsWith "core::result::Result<bald_resolve_types::Resolution<")
  let some (.construct name none args) := Data.at? t 167 p | none
  guard (name.startsWith "bald_resolve_types::Resolution<")
  let rows ← (List.range' 152 16).mapM t.row?
  args.mapM (source rows.flatten)

def operands : List Source :=
  [.empty,.empty,.empty,.keys,.localVar "_118",.localVar "_129",.localVar "_289",
   .localVar "_120",.localVar "_298",.localVar "_300",.localVar "_296",.localVar "_297",
   .flag "_123",.flag "_350",.localVar "_288",.length,.localVar "_291",.localVar "_299",
   .cloned,.localVar "_302",.empty,.empty,.empty,.rejected,.localVar "_293.provides",
   .localVar "_293.locals",.absent,.localVar "_293.originals",.discarded,.absent,.absent,
   .empty,.empty,.absent,.absent,.empty]

theorem decoded : decode data_fn_finish = some operands := by decide +kernel

/-- Sources of the loans, including the very same globals that determine
undefined_tail, and the in-place sort before both uses of absolute_defined. -/
theorem loans :
    (["_282","_283","_284","_285","_287"].map (Data.at? data_fn_finish 121)) =
      [.some (.other "&mut _120"),some (.other "&mut _118"),some (.other "&mut _129"),
       some (.other "&(*_117)"),some (.other "&mut _253")] ∧
    Data.at? data_fn_finish 160 "_428" = some (.other "&_118") ∧
    Data.at? data_fn_finish 161 "_436" = some (.other "&mut _302") ∧
    Data.at? data_fn_finish 162 "_433" =
      some (.call "core::slice::{[T]}::sort_unstable" [.move "_434" .other]) ∧
    Data.at? data_fn_finish 163 "_437" = some (.other "&_302") := by decide +kernel

theorem returnedRest :
    (["_288","_289","_290","_291","_292","_293","_294","_295","_296","_297",
      "_298","_299","_300","_301","_302"].map (Data.at? data_fn_finish 122)) =
    ["_253.undefined","_253.file_globals","_253.errors","_253.positional_history",
     "_253.tls_candidates","_253.injected","_253.dynamic_defaults","_253.classified",
     "_253.linker_aliases","_253.alias_globals","_295.start_stop_defined",
     "_295.strong_dynamic_references","_295.start_stop_renamed","_295.tls_candidates",
     "_295.absolute_defined"].map (fun p => some (.use (.move p .other))) ∧
    Data.at? data_fn_finish 133 "_352" = some (.other "&_292") ∧
    Data.at? data_fn_finish 133 "_351" =
      some (.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_352" .other]) ∧
    Data.at? data_fn_finish 134 "_350" = some (.not (.move "_351" .bool)) := by decide +kernel

#print axioms routes
#print axioms decoded
#print axioms loans
#print axioms returnedRest
end LinkReference.Equivalence.DriverFinishFields
