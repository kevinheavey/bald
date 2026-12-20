import Aeneas.Control.Boolean
import Control_bald_layout_script_pass
import DynPlaceScriptMir
import Operands

/-! Recover the short-table guard and the conditional floor write in
`assign`. Counts are inputs at the cut. As in the placement model,
the cast and checked additions must succeed. -/
open Aeneas.Control.Boolean Aeneas.Control.Data Control_bald_layout_script_pass
open Relr.Dynamic.Place.Script

namespace HeaderFloor
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def minimum (a b : String) := Rhs.call "core::cmp::impls::{impl core::cmp::Ord for u64}::min"
  [.move a .u64,.move b .u64]

def operands (t : Table) := Observe.writes t [
  (0,"_20",.use (.copy "_1.lld" .bool)),
  (39,"_126",.use (.int .u64 0)),
  (61,"_153",.use (.copy "_96" .other)),
  (61,"_155",.use (.copy "_107" .u64)),
  (61,"_156",.use (.copy "_95" .u64)),
  (61,"_157",.binary (.add .panic) (.copy "_155" .u64) (.copy "_156" .u64)),
  (61,"_154",.use (.move "_157" .u64)),
  (61,"_152",.call "core::option::{core::option::Option<T>}::unwrap_or"
    [.move "_153" .other,.move "_154" .u64]),
  (78,"_187",.use (.copy "_126" .u64)),
  (78,"_158",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::max"
    [.move "_159" .u64,.move "_187" .u64]),
  (157,"_363",.use (.copy "_301" .usize)),
  (157,"_362",.cast .u64 (.move "_363" .usize)),
  (157,"_364",.use (.copy "_333" .u64)),
  (157,"_365",.binary (.add .panic) (.copy "_362" .u64) (.copy "_364" .u64)),
  (157,"_361",.use (.move "_365" .u64)),
  (158,"_369",.other "&_96"),
  (158,"_368",.call "core::option::{core::option::Option<T>}::is_none" [.move "_369" .other]),
  (160,"_370",.use (.copy "_158" .u64)),
  (160,"_372",.use (.copy "_361" .u64)),
  (160,"_373",.use (.copy "_152" .u64)),
  (160,"_371",minimum "_372" "_373"),
  (161,"_366",.binary .lt (.move "_370" .u64) (.move "_371" .u64)),
  (164,"_375",.use (.copy "_366" .bool)),
  (430,"_620",.use (.copy "_361" .u64)),
  (430,"_621",.use (.copy "_152" .u64)),
  (430,"_619",minimum "_620" "_621"),
  (431,"_126",.use (.move "_619" .u64))]

def deficit : Region where
  entry := 157
  stop pc := if pc == 164 then some (.place "_366") else none
  inputs := [("_20",.input "lld")]
  external pc w := match pc, w.place with
    | 158, "_368" => some (.input "implicit")
    | 161, "_366" => some (.input "below")
    | _, _ => none

def update : Region where
  entry := 429
  stop pc := if pc == 430 then some (.value true)
             else if pc == 432 then some (.value false) else none
  inputs := [("_366",.input "short")]

def recover (g : Graph) (r : Region) : Option Expr := do
  guard (operands g.writes)
  guard (g.edge? 164 == some (.branch (.move "_375" .bool) 190 165))
  guard (g.edge? 430 == some (.jump 431) && g.edge? 431 == some (.jump 432))
  project g r

private def bindInputs (lld implicitHeaders : Bool) (headers actual capacity : Nat) : String → Bool
  | "lld" => lld
  | "implicit" => implicitHeaders
  | "below" => decide (headers < min actual capacity)
  | _ => false

theorem short_eq (lld implicitHeaders : Bool) (headers actual capacity : Nat) :
    (recover bool_fn_assign deficit).map
        (Expr.eval (bindInputs lld implicitHeaders headers actual capacity)) =
      some (Mir.shortTable lld implicitHeaders headers (min actual capacity)) := by
  have tree : recover bool_fn_assign deficit = some
      (.branch (.input "lld") (.branch (.input "implicit") (.input "below") (.const false))
        (.const false)) := by decide +kernel
  rw [tree]
  cases lld <;> cases implicitHeaders <;> rfl

theorem floor_eq (short : Bool) (actual capacity prior : Nat) :
    (recover bool_fn_assign update).map (fun e =>
      if e.eval (fun name => name == "short" && short) then min actual capacity else prior) =
    some (Mir.headerFloor short (min actual capacity) prior) := by
  have tree : recover bool_fn_assign update = some
      (.branch (.input "short") (.const true) (.const false)) := by decide +kernel
  rw [tree]
  cases short <;> rfl

#print axioms short_eq
#print axioms floor_eq
end HeaderFloor
