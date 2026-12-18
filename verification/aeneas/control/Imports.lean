import Control_bald_elf_replace_dynsym
import DynImportsMir
import Decision

/-! Version allocation and strength. The table lookup, byte loads and set
membership results are inputs. Follow every normal outcome of those calls. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_elf_replace_dynsym
open Relr.Dynamic.Incremental Observe

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Imports

structure Constants where
  first : Nat
  mask : Nat
  step : Nat
  limit : Nat
  fresh : Nat
  weak : BitVec 16
  deriving Repr, DecidableEq

private def contains := "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::contains"
private def checked := "core::num::{u16}::checked_add"

/-- Read constants from their typed use sites. All six projections of a raw
index must use the same mask. Reject changes of operation, width or operand. -/
def constants : Option Constants := do
  let some (.construct "bald_elf_replace_dynsym::imports::Requirements" none
      [_, .int .u16 (.ofNat start), _, _]) := at? data_fn_read 1 "_2" | none
  let some (.binary .and (.move "_95" .u16) (.int .u16 (.ofNat mask))) :=
    at? data_fn_read 70 "_94" | none
  for (t, pc, out, src) in [(data_fn_require, 5, "_21", "_22"),
      (data_fn_index, 0, "_0", "_4"), (data_fn_retain, 0, "_6", "_7"),
      (data_fn_weaken, 9, "_25", "_26"), (data_fn_editable, 0, "_8", "_9")] do
    guard (at? t pc out == some (.binary .and (.move src .u16) (.int .u16 mask)))
  let some (.call name [.move "_94" .u16, .int .u16 (.ofNat step)]) :=
    at? data_fn_read 70 "_93" | none
  guard (name == checked)
  guard (at? data_fn_read 73 "_89" == some (.call
    "core::cmp::impls::{impl core::cmp::Ord for u16}::max" [.move "_90" .u16, .move "_91" .u16]))
  guard (at? data_fn_read 74 "_2.next" == some (.use (.move "_89" .u16)))
  guard (at? data_fn_require 6 "_27" == some (.call checked [.move "_28" .u16, .int .u16 step]))
  let some (.binary .lt (.move "_5" .u16) (.int .u16 (.ofNat limit))) :=
    at? data_fn_limit 0 "_0" | none
  let some (.construct "bald_elf_replace_dynsym::imports::Version" none
      [.move "_51" .u32, .int .u16 (.ofNat flags), .move "_53" .u16, .move "_54" .u32, _]) :=
    at? data_fn_require 19 "_50" | none
  for t in [data_fn_bare, data_fn_editable] do
    guard (at? t 0 "_4" == some (.call contains [.move "_5" .other, .move "_6" .other]))
    guard (at? t 1 "_0" == some (.not (.move "_4" .bool)))
  guard (at? data_fn_stays 2 "_0" == some (.use (.bool true)))
  guard (at? data_fn_stays 3 "_0" == some (.call contains [.move "_8" .other, .move "_9" .other]))
  let some (.not (.int .u16 (.ofNat weak))) := at? data_fn_weaken 11 "_28" | none
  guard (at? data_fn_weaken 11 "_20" == some (.binary .and (.move "_27" .u16) (.move "_28" .u16)))
  guard (at? data_fn_weaken 12 "_20" == some (.binary .or (.move "_29" .u16) (.int .u16 weak)))
  guard (at? data_fn_weaken 13 "(*_19).flags" == some (.use (.move "_33" .u16)))
  return ⟨start, mask, step, limit, flags, BitVec.ofNat 16 weak⟩

theorem policies :
    ∃ c, constants = some c ∧ c.first = Mir.start ∧
      (∀ n raw, max n ((raw &&& c.mask) + c.step) = Mir.scan n raw) ∧
      (∀ raw, raw &&& c.mask = Mir.reuse raw) ∧
      (∀ n, (if n + c.step < c.limit then some (n, n + c.step, c.fresh) else none) = Mir.allocate n) ∧
      (∀ had, (!had) = Mir.bare had) ∧
      (∀ used bare : Bool, (if used then true else bare) = Mir.keep used bare) ∧
      (∀ old perm strong, (if !(perm : Bool) then
        (if (strong : Bool) then old &&& ~~~c.weak else old ||| c.weak) else old) =
        Mir.flags old perm strong) := by
  refine ⟨⟨2,32767,1,32768,0,2⟩, ?_, rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  decide +kernel

end Imports

def main : IO Unit := do
  -- Found version, rejected next index, name too large, existing provider,
  -- no first provider. A failed provider lookup happens after extending the
  -- string table and does not publish a new version.
  sequences "require" fn_require 5 (fun b =>
    [(4, arm (b 0) "Some" "*"), (9, residual (b 1)), (14, residual (b 2)),
      (20, arm (b 3) "Some" "None"), (23, residual (b 4))])
    (fun b =>
      if b 0 then ["reuse"] else if b 1 then ["limit"] else
      ["advance"] ++ (if b 2 then ["name error"] else
        ["append", "nul", "create"] ++
        (if b 3 then ["existing", "publish"] else
         if b 4 then ["no provider"] else ["library", "publish"])))
    [(5, "(*_20).index", "reuse"), (58, "::from_residual", "limit"),
     (10, "(*_1).next = move _24", "advance"), (55, "::from_residual", "name error"),
     (15, "::extend_from_slice", "append"), (16, "const 0u8", "nul"),
     (19, "flags: const 0u16", "create"), (47, "::push", "existing"),
     (43, "::from_residual", "no provider"), (30, "::push", "library"),
     (49, "(*_1).changed = const true", "publish")] {} [4,9,14,20,23]
  require fn_require [(2, "::position"), (3, "::and_then"), (7, "::filter")]
  require fn_loads [(1, "::any")]
  require fn_find [(3, "::find")]
  require fn_had [(2, "::flat_map"), (3, "::map"), (4, "::filter"), (5, "::collect")]
  require fn_keep [(3, "::sum"), (14, "::retain"), (8, "::retain"), (12, "::sum"),
    (13, "(*_1).changed = copy (*_1).changed | move _28")]
  require fn_nonempty [(0, "::is_empty"), (1, "_0 = ~(move _4)")]
  decisions "keep" fn_stays 1 (fun b => [(1, bit (b 0))])
    (fun b => [Mir.keep (b 0) false, Mir.keep (b 0) true])
    [(2, "const true", [true,true]), (3, "::contains", [false,true])] {} [1]
  require fn_weaken [(3, "::filter"), (9, "::contains"), (13, "(*_19).flags = move _33")]
  sequences "weak flag" fn_weaken 2 (fun b =>
    [(7, arm (b 0) "Some" "None"), (10, bit (b 1))])
    (fun b => if b 0 then [Mir.flags 2 false (b 1), 3] else [])
    [(11, "_20 = move _27 & move _28", (0 : BitVec 16)),
     (12, "_20 = move _29 | const 2u16", 2), (13, "(*_1).changed", 3)]
    {entry := 6, iteration := true} [7,10]
  IO.println "Checked version operands, 32 allocation paths, retention and weak-flag updates."
