import DriverPcFinalBinRoute
import Control_bald_layout_bin_types

/-! Distinguish paths outside the certificate from failures in Rust. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Control_bald_layout_bin Control_bald_layout_bin_types

open Control_bald_layout_script_merge

/-- Reverse only the plan is_none branch, retaining the original
discriminant, complete operand table and caller observations. -/
private def flipped := fn_plan.set! 1
  (some ⟨[],.switch (.value "move _9") [("true",5),("false",2)] none⟩)

theorem planMutation :
    accepts flipped data_fn_plan planRows 0 [bit "_9" true] = false := by decide +kernel

theorem otherPaths :
    planPath true = false ∧ replayPath true = false ∧
    restorePath true = false ∧ finishPath false true = false ∧
    auxPath false false = false ∧
    preserveVersion ["--enable-linker-version"] false = none := by decide +kernel

/-- A present script cannot follow the certified no-script edge. -/
theorem scriptChanged :
    verify (book fn_bin_finish) data_fn_bin_finish (some 1112)
      [(1083,[])] 1083 [opt "_13.script" true] = false := by
  simp only [fn_bin_finish,book_append]
  decide +kernel

/-- Follow the actual borrow. The array local is _39 with overflow
checks and _38 without. Require the same argument at get_default_sec. -/
private def appendName : Option Rhs := do
  let t := data_fn_append_linker_version
  guard (decide (Data.at? t 0 "_2" = some (.call
    "bald_layout_script_types::{bald_layout_script_types::OutSecs}::get_default_sec"
    [.move "_3" .other,.move "_4" .other,.int .u64 0,.read "bald_elf_types::SHT_PROGBITS" .u32])))
  let .other "unsize_cast<&'57 [u8], 8usize>(move _5)" ← Data.at? t 0 "_4" | none
  let .other "&(*_6)" ← Data.at? t 0 "_5" | none
  let .other borrow ← Data.at? t 0 "_6" | none
  match borrow with
  | "&_38" => Data.at? t 0 "_38"
  | "&_39" => Data.at? t 0 "_39"
  | _ => none

/-- Taking the other option actually borrows the constructed Bin mutably
and invokes the .comment helper. Its effect is outside this projection. -/
theorem appendEdge :
    verify (book fn_bin_finish) data_fn_bin_finish (some 1207)
      [(1204,[⟨"_1652", .use (.copy "_13.linker_version" .bool)⟩]),
       (1205,[⟨"_1654", .other "&two-phase-mut _1628"⟩,
         ⟨"_1653", .call "bald_layout_bin_types::{bald_layout_bin_types::Bin<'link>}::append_linker_version"
           [.move "_1654" .other]⟩]),(1206,[])] 1204 [bit "_1652" true] = true ∧
    appendName =
      some (.array ([46,99,111,109,109,101,110,116].map fun n : Int => Arg.int .u8 n)) := by
  simp only [fn_bin_finish,book_append]
  decide +kernel

private def swapped : Table :=
  data_fn_bin_finish.withRow 1185 ([⟨"_1629", mv 16⟩,⟨"_1630", mv 15⟩] ++
    ((data_fn_bin_finish.row? 1185).getD []).drop 2)

theorem swapDetected :
    (fields swapped).map (·.take 2) = some [.localVal "_16",.localVal "_15"] ∧
    fields swapped ≠ some sources := by decide +kernel

#print axioms planMutation
#print axioms otherPaths
#print axioms scriptChanged
#print axioms appendEdge
#print axioms swapDetected
end DriverPcFinalBin
