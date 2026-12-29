import DriverGroupStateControl

/-! Check the enumerate borrow and the two indexed resolver calls.
Ignore region numbers in tuple types, retain the ordered typed fields.
The meaning of Vec indexing and the resolver remains external. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
open Aeneas.Control Aeneas.Control.Data Control_bald_input

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def bindings (word : List Nat) : List Write :=
  word.flatMap fun pc => ((data_fn_groups.row? pc).getD []).filter fun w =>
    w.place = "_134" ∨ w.place = "_135"

def yielded : List Write :=
  [⟨"_134", .use (.copy "(_131 as variant core::option::Option::Some)._0.0" .usize)⟩,
   ⟨"_135", .use (.move "(_131 as variant core::option::Option::Some)._0.1" .other)⟩]

theorem borrow (replace : Bool) (t : Tail) :
    bindings (startRow replace ++ endRow t) = yielded := by
  have a : bindings (startRow replace) = yielded := by cases replace <;> decide +kernel
  have b : bindings (endRow t) = [] := by
    cases t with
    | search v => cases v <;> decide +kernel
    | _ => decide +kernel
  unfold bindings at *
  rw [List.flatMap_append,a,b,List.append_nil]

def tuple (pc : Nat) (place : String) : Option (List Arg) := do
  let .construct _ none fields ← at? data_fn_groups pc place | none
  return fields

def indexName := "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index"

def positions (pc : Nat) (locals : List String) : Bool :=
  locals.all fun p => at? data_fn_groups pc p == some (.use (.copy "_134" .usize))

theorem indexedCalls :
    positions 199 ["_154"] ∧ positions 201 ["_171"] ∧
    positions 293 ["_263","_264","_267"] ∧ positions 295 ["_284"] ∧
    data_fn_groups.row? 200 = some [
      ⟨"_157", .other "&_52"⟩, ⟨"_159", .other "&(*_1)"⟩,
      ⟨"_163", .use (.copy "_134" .usize)⟩, ⟨"_162", .other "&(*_3)[copy _163]"⟩,
      ⟨"_161", .other "&(*_162)"⟩, ⟨"_167", .other "&_11"⟩, ⟨"_168", .use (.copy "_134" .usize)⟩,
      ⟨"_166", .call indexName [.move "_167" .other, .move "_168" .usize]⟩] ∧
    data_fn_groups.row? 294 = some [
      ⟨"_270", .other "&_52"⟩, ⟨"_272", .other "&(*_1)"⟩,
      ⟨"_276", .use (.copy "_134" .usize)⟩, ⟨"_275", .other "&(*_3)[copy _276]"⟩,
      ⟨"_274", .other "&(*_275)"⟩, ⟨"_280", .other "&_11"⟩, ⟨"_281", .use (.copy "_134" .usize)⟩,
      ⟨"_279", .call indexName [.move "_280" .other, .move "_281" .usize]⟩] ∧
    at? data_fn_groups 201 "_165" = some (.other "&(*_166)") ∧
    at? data_fn_groups 201 "_164" = some (.other "&(*_165)") ∧
    at? data_fn_groups 295 "_278" = some (.other "&(*_279)") ∧
    at? data_fn_groups 295 "_277" = some (.other "&(*_278)") ∧
    tuple 201 "_160" = some [.move "_161" .other,.move "_164" .other] ∧
    tuple 295 "_273" = some [.move "_274" .other,.move "_277" .other] ∧
    at? data_fn_groups 201 "_170" = some (.other "&_15") ∧
    at? data_fn_groups 201 "_169" = some (.other "&(*_170)") ∧
    at? data_fn_groups 295 "_283" = some (.other "&_246") ∧
    at? data_fn_groups 295 "_282" = some (.other "&(*_283)") ∧
    tuple 201 "_158" = some [.move "_159" .other,.move "_160" .other,
      .move "_169" .other,.move "_171" .usize] ∧
    tuple 295 "_271" = some [.move "_272" .other,.move "_273" .other,
      .move "_282" .other,.move "_284" .usize] := by decide +kernel

/-- The guard and range use the same limit and the same local vector
as the refresh stores. The expansion closures capture the override and
the searched context respectively. -/
theorem retryInputs :
    at? data_fn_groups 197 "_147" = some (.use (.copy "_118" .other)) ∧
    at? data_fn_groups 199 "_151" =
      some (.use (.copy "(_146 as variant core::option::Option::Some)._0" .bool)) ∧
    at? data_fn_groups 202 "_173" = some (.other "&_151") ∧
    at? data_fn_groups 202 "_175" = some (.other "&_134") ∧
    (tuple 202 "_172").map (List.take 3) =
      some [.move "_173" .other,.move "_174" .other,.move "_175" .other] ∧
    at? data_fn_groups 216 "_192" = some (.other "&_135") ∧
    at? data_fn_groups 271 "_227" = some (.other "&_113") ∧
    at? data_fn_groups 272 "_229" = some (.other "&_134") ∧
    at? data_fn_groups 272 "_224" =
      some (.call "core::slice::{[T]}::partition_point" [.move "_225" .other,.move "_228" .other]) ∧
    data_fn_groups.row? 275 = some [⟨"_233",.use (.copy "_224" .usize)⟩,
      ⟨"_232",.binary .eq (.move "_233" .usize) (.int .usize 0)⟩] ∧
    data_fn_groups.row? 288 = some [⟨"_247",.other "&_15"⟩,⟨"_252",.other "&_113"⟩,
      ⟨"_254",.use (.copy "_224" .usize)⟩,
      ⟨"_253",.construct "core::ops::range::RangeTo<usize>" none [.move "_254" .usize]⟩,
      ⟨"_251",.call indexName [.move "_252" .other,.move "_253" .other]⟩] ∧
    at? data_fn_groups 291 "_246" =
      some (.call "bald_input_libsearch::{bald_input_libsearch::LibrarySearch<'a>}::extended"
        [.move "_247" .other,.move "_248" .other]) ∧
    at? data_fn_groups 296 "_287" = some (.other "&_256") ∧
    tuple 296 "_285" = some [.move "_286" .other,.move "_287" .other] := by decide +kernel

#print axioms retryInputs
#print axioms borrow
#print axioms indexedCalls
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
