import Observe
import LinkPartialMir
import LinkRollbackMir
import LinkMappedMir
import Control_bald_input_cache_io
import Control_bald_output_stage
import Control_bald_elf_replace_again

open Aeneas.Control Observe

namespace CacheWrites
open LinkPartial.Mir Control_bald_input_cache_io

private def loopView : Region := { entry := 1, iteration := true }

private def sites : List (Site Event) :=
  [(3, "Result::Ok", .done), (4, "::write_at", .syscall),
   (7, "ErrorKind::WriteZero", .zero), (8, "Result::Err", .failure),
   (10, "RangeFrom { start: move _20 }", .slice), (11, "copy _3 panic.+ copy _21", .advance),
   (17, "drop_glue", .again), (19, "Result::Err", .failure)]

private def tests : List (Arms Event) :=
  [yesNo 2 .empty .remaining, (6, [("0usize", .noProgress), ("*", .progress)]),
   yesNo 14 .interrupted .error]

-- In the ordinary case restored=false and cache=None. Read the value
-- assigned to _12 on the first part of the path, then follow its test.
private def loaded (p : Program) (file time sizeTime : Bool) : Option Bool := do
  let first := [(0, "false"), (3, bit file), (4, bit time)]
  let some [[hit]] := words p { choices := [first], stop := [11] }
      [(5, "const true", true), (6, "::is_some_and", false), (9, "const false", false)] []
    | none
  let some [[out]] := words p { choices := [(11, bit hit) :: first] }
      [(12, "::eq", sizeTime), (14, "const false", false)] [] | none
  return out

private def agrees (p : Program) : Bool :=
  [false, true].all fun f => [false, true].all fun t => [false, true].all fun s =>
    loaded p f t s == some (ordinary f t s)

def run : IO Unit := do
  require fn_interrupted [(0, "ErrorKind::Interrupted")]
  require fn_at [(0, "::write_at"), (0, "_6 = copy _3")]
  require fn_write [(4, "_9 = copy _3"), (11, "_3 = move _23"), (13, "promoted_const")]
  check "write_all_at" fn_write paths sites tests loopView
  require fn_loaded [(0, "_13 = copy _3"), (2, "::eq"), (4, "_23 = move _24 == move _25"),
    (5, "_12 = const true"), (6, "_12 ←"), (6, "::is_some_and"), (9, "_12 = const false"),
    (11, "_30 = copy _12"), (12, "::eq"), (14, "_0 = const false")]
  unless agrees fn_loaded do throw (IO.userError "loaded-output gate")
  for pc in [6, 14] do
    if let some ws := words (← swapped fn_write pc) loopView sites tests then
      if same ws paths then throw (IO.userError s!"unchanged write loop at {pc}")
  for pc in [3, 11] do
    if agrees (← swapped fn_loaded pc) then throw (IO.userError s!"unchanged output gate at {pc}")

end CacheWrites

namespace Swap
open LinkRollback Control_bald_output_stage

private def sites : List (Site Event) :=
  [(0, "::symlink_metadata", .stat), (17, "::exchange", .exchange),
   (59, "::rename", .aside), (94, "::rename", .undo)] ++
  [27, 63, 91, 135].map (·, "::rename", .install) ++
  [21, 107].map (·, "Result::Ok", .saved) ++
  [31, 67, 139].map (·, "Result::Ok", .vacant) ++
  [10, 81, 96, 157].map (·, "Result::Err", .failed) ++
  [33, 69, 114, 141].map (·, "::from_residual", .failed)

private def tests : List (Arms Event) :=
  [result 1 .exists .statError, (3, [("true", .directory)]), result 18 .swapped .err,
   (60, [("*", .moved), ("Err", .err)]), (92, [("*", .installed), ("Err", .err)]),
   (26, [("true", .vanished)]), (62, [("true", .vanished)])] ++
  [29, 65, 137].map (branch · .installed .err)

def run : IO Unit := do
  require fn_rename [(0, "::kind"), (1, "::eq"), (3, "::symlink_metadata"), (4, "::is_ok")]
  check "output swap" fn_swap Mir.swap sites tests
  check "restore absent" fn_restore Mir.restore
    [(0, "::hard_link", .link), (4, "::remove_file", .unlink),
     (6, "::from_residual", .failed)] [branch 2 .linked .err]
  for pc in [1, 3, 18, 26, 29, 60, 62, 65, 92, 137] do
    if let some ws := words (← swapped fn_swap pc) {} sites tests then
      if same ws Mir.swap then throw (IO.userError s!"undetected rename branch bb{pc}")

end Swap

namespace Mapped
open LinkMapped Control_bald_elf_replace_again

private def audit (s : Services) (parallel written : Bool) : IO Unit := do
  -- The worker and Drop are separate Charon bodies, checked below.
  let sites : List (Site Event) :=
    [(1, "::scope", .spawn), (1, "::scope", .write), (1, "::scope", .join),
     (5, "::call_once", .write), (6, "::stage_image", .stage), (21, "::publish", .publish),
     (26, "const false", .cancel), (28, "Result::Err", .failure),
     (32, "::publish_stage", if s.staged then .save else .cancel),
     (36, "Result::Err", .failure), (40, "drop_glue", .discard),
     (41, "_1.pending = const false", .clear),
     (42, "UNPUBLISHED", if s.staged && s.saved then .stamp else .unpublished),
     (43, "Result::Ok", .ok)]
  let choices := [(0, bit parallel), (14, bit (!written)), (16, bit s.required),
    (18, bit (!s.staged)), (23, bit (!s.published)), (33, bit s.required), (34, bit s.saved)]
  check "write_and_publish" fn_write [mir s parallel written] sites [] { choices := [choices] }

def run : IO Unit := do
  require fn_stage [(0, "::stage_for_patch"), (5, "pending: const true")]
  require fn_filter [(0, "_0 = copy (*_1._0)")]
  require fn_write [(10, "::is_some"), (12, "::settle_written"), (13, "::is_err"), (17, "::is_none"),
    (22, "::is_err"), (31, "::is_some"), (41, "::filter")]
  check "worker" fn_worker [[Event.spawn, .write, .join]]
    [(0, "::spawn", .spawn), (1, "::call_once", .write), (2, "::join", .join)]
  require fn_worker [(3, "::unwrap_or"), (4, "_0 = (move _9, move _12)")]
  require fn_spawn [(0, "::stage_image")]
  require fn_discard [(0, "pending")]
  let bools := [false, true]
  for pending in bools do
    check "drop" fn_discard [if pending then [Event.discard] else []]
      [(1, "::discard", .discard)] [] { choices := [[(0, bit pending)]] }
  for req in bools do
    for staged in bools do
      for published in bools do
        for saved in bools do
          for parallel in bools do
            for written in bools do audit ⟨req, staged, published, saved⟩ parallel written

end Mapped

def main : IO Unit := do
  CacheWrites.run
  Swap.run
  Mapped.run
  IO.println "Checked cache writes, output swap, restoration and 64 mapped publication outcomes."
