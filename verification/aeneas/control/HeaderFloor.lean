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
  (43,"_131",.use (.int .u64 0)),
  (65,"_159",.use (.copy "_96" .other)),
  (65,"_161",.use (.copy "_107" .u64)),
  (65,"_162",.use (.copy "_95" .u64)),
  (65,"_163",.binary (.add .panic) (.copy "_161" .u64) (.copy "_162" .u64)),
  (65,"_160",.use (.move "_163" .u64)),
  (65,"_158",.call "core::option::{core::option::Option<T>}::unwrap_or"
    [.move "_159" .other,.move "_160" .u64]),
  (82,"_193",.use (.copy "_131" .u64)),
  (82,"_164",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::max"
    [.move "_165" .u64,.move "_193" .u64]),
  (166,"_372",.use (.copy "_308" .usize)),
  (166,"_371",.cast .u64 (.move "_372" .usize)),
  (166,"_373",.use (.copy "_340" .u64)),
  (166,"_374",.binary (.add .panic) (.copy "_371" .u64) (.copy "_373" .u64)),
  (166,"_370",.use (.move "_374" .u64)),
  (167,"_378",.other "&_96"),
  (167,"_377",.call "core::option::{core::option::Option<T>}::is_none" [.move "_378" .other]),
  (169,"_379",.use (.copy "_164" .u64)),
  (169,"_381",.use (.copy "_370" .u64)),
  (169,"_382",.use (.copy "_158" .u64)),
  (169,"_380",minimum "_381" "_382"),
  (170,"_375",.binary .lt (.move "_379" .u64) (.move "_380" .u64)),
  (173,"_384",.use (.copy "_375" .bool)),
  (468,"_636",.use (.copy "_370" .u64)),
  (468,"_637",.use (.copy "_158" .u64)),
  (468,"_635",minimum "_636" "_637"),
  (469,"_131",.use (.move "_635" .u64))]

def deficit : Region where
  entry := 166
  stop pc := if pc == 173 then some (.place "_375") else none
  inputs := [("_20",.input "lld")]
  external pc w := match pc, w.place with
    | 167, "_377" => some (.input "implicit")
    | 170, "_375" => some (.input "below")
    | _, _ => none

def update : Region where
  entry := 467
  stop pc := if pc == 468 then some (.value true)
             else if pc == 470 then some (.value false) else none
  inputs := [("_375",.input "short")]

def recover (g : Graph) (r : Region) : Option Expr := do
  guard (operands g.writes)
  guard (g.edge? 173 == some (.branch (.move "_384" .bool) 195 174))
  guard (g.edge? 468 == some (.jump 469) && g.edge? 469 == some (.jump 470))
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
