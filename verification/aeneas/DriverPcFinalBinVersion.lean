import DriverPcFinalBinMode
import DriverRouteEvidenceArgs
import Control_bald_args_state
import Control_bald_args_parse_c
import Control_bald_args_build_elf

/-! The only direct linker_version edit in handle is the two str
comparisons at bb55/57. Length alone excludes both literals, even for
argv elements consumed elsewhere. This is the local effect of reaching
those tests, not a translation of argv dispatch or of unrelated handlers.
Track ScriptState slot 15 (zero based), build_elf_args' short circuit,
then BinFinishOptions slot 0 at the next option boundary. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Control_bald_args_state Control_bald_args_parse_c Control_bald_args_build_elf
open Control_bald_layout_build_options
open LinkReference.Equivalence.DriverRouteEvidence.Witness (args)

def field (t : Table) (pc : Nat) (slot : String) (n : Nat) : Option Arg := do
  let .construct _ none fields ← Data.at? t pc slot | none
  fields[n]?

def flagRows : Path :=
  [
    (55,[⟨"_15", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_212", .other "&bald_args_parse_c::handle::{promoted_const#11} with_metadata(const 23usize)"⟩,
      ⟨"_16", .call "core::str::traits::{impl core::cmp::PartialEq<str> for str}::eq" [(.copy "_15" .other), (.move "_212" .other)]⟩]),
    (56,[]),
    (57,[⟨"_13", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_213", .other "&bald_args_parse_c::handle::{promoted_const#12} with_metadata(const 24usize)"⟩,
      ⟨"_14", .call "core::str::traits::{impl core::cmp::PartialEq<str> for str}::eq" [(.copy "_13" .other), (.move "_213" .other)]⟩]),
    (58,[])]

def buildRows : Path :=
  [
    (1,[⟨"_35", .other "&mut _18.control"⟩,
      ⟨"_36", .use (.copy "_22.keep_text_section_prefix" .bool)⟩,
      ⟨"(*_35).keep_text_section_prefix", .use (.move "_36" .bool)⟩,
      ⟨"_37", .use (.copy "_22.separate_code" .other)⟩,
      ⟨"(*_35).separate_code", mv 37⟩,
      ⟨"_38", .use (.copy "_22.max_page_size" .other)⟩,
      ⟨"(*_35).max_page_size", mv 38⟩,
      ⟨"_40", .use (.copy "_16.linker_version" .bool)⟩]),
    (3,[⟨"_39", .use (.bool false)⟩])]

def defaultVersion : Option Bool := do
  guard (decide (field data_fn_default 24 "_0" 15 = some (.move "_16" .bool)))
  let .call "core::default::{impl core::default::Default for bool}::default" [] ←
    Data.at? data_fn_default 15 "_16" | none
  return default

def noEdit :=
  verify (book fn_handle) data_fn_handle (some 61) flagRows 55
    [bit "_16" false,bit "_14" false]

/-- Reject ambiguous lengths. Longer or shorter str cannot match,
irrespective of the promoted literal's contents. -/
def preserveVersion (xs : List String) (initial : Bool) : Option Bool := do
  guard (xs.all fun x => x.utf8ByteSize != 23 && x.utf8ByteSize != 24)
  guard noEdit
  return initial

/-- Follow the mode into the returned BinOptions on the no-fragment
edge, and the independent script and order options into BinFinishOptions.
The intervening unrelated fields are outside this operand projection. -/
def optionCopies : Bool :=
  decide (field data_fn_bin_options 47 "_2" 2 = some (.move "_9" .other)) &&
  decide (fn_bin_options[47]?.map (fun b => b.map (·.exit)) =
    some (some (.switch (.variant "_2.fragment") [("core::option::Option::Some",48)] (some 60)))) &&
  accepts fn_bin_options data_fn_bin_options [(60,[⟨"_0", .use (.copy "_2" .other)⟩])] 60 [] &&
  decide (Data.at? data_fn_bin_finish_options 0 "_8" =
    some (.use (.copy "(*_1).script.sections" .other))) &&
  decide (Data.at? data_fn_bin_finish_options 0 "_11" =
    some (.other "&(*(*_1).symbols.section_ordering) with_metadata(read (*_1).symbols.section_ordering.metadata)")) &&
  decide (Data.at? data_fn_bin_finish_options 0 "_12" =
    some (.use (.copy "(*_1).symbols.section_ordering_script" .other))) &&
  decide (field data_fn_bin_finish_options 17 "_0" 5 = some (.move "_8" .other)) &&
  decide (field data_fn_bin_finish_options 17 "_0" 8 = some (.move "_11" .other)) &&
  decide (field data_fn_bin_finish_options 17 "_0" 9 = some (.move "_12" .other)) &&
  decide (Data.at? data_fn_build_elf_args 0 "_16" = some (.use (.move "_1.script" .other))) &&
  decide (Data.at? data_fn_build_elf_args 4 "(*_35).linker_version" =
    some (.use (.move "_39" .bool))) &&
  decide (Data.at? data_fn_bin_finish_options 0 "_2" =
    some (.use (.copy "(*(*_1).image.control).linker_version" .bool))) &&
  decide (field data_fn_bin_finish_options 17 "_0" 0 = some (.move "_2" .bool))

def linkerVersion (xs : List String) : Option Bool := do
  let initial ← defaultVersion
  let b ← preserveVersion xs initial
  guard optionCopies
  guard (verify (book fn_build_elf_args) data_fn_build_elf_args (some 4)
    buildRows 1 [bit "_40" b])
  boolAt data_fn_build_elf_args 3 "_39"

theorem startVersion : defaultVersion = some false := by decide +kernel
theorem handleMiss : noEdit = true := by
  simp only [noEdit,fn_handle,book_append]
  decide +kernel

theorem untouched (b : Bool) : preserveVersion args b = some b := by
  rw [preserveVersion,handleMiss]; rfl

theorem version : linkerVersion args = some false := by
  have h : verify (book fn_build_elf_args) data_fn_build_elf_args (some 4)
      buildRows 1 [bit "_40" false] = true := by
    simp only [fn_build_elf_args,book_append]
    decide +kernel
  have c : optionCopies = true := by decide +kernel
  unfold linkerVersion
  rw [startVersion]
  simp only [Option.bind_eq_bind, Option.bind, untouched, c, h]
  rfl

#print axioms startVersion
#print axioms handleMiss
#print axioms untouched
#print axioms version
end DriverPcFinalBin
