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
  (65,"_158",.use (.copy "_96" .other)),
  (65,"_160",.use (.copy "_107" .u64)),
  (65,"_161",.use (.copy "_95" .u64)),
  (65,"_162",.binary (.add .panic) (.copy "_160" .u64) (.copy "_161" .u64)),
  (65,"_159",.use (.move "_162" .u64)),
  (65,"_157",.call "core::option::{core::option::Option<T>}::unwrap_or"
    [.move "_158" .other,.move "_159" .u64]),
  (82,"_192",.use (.copy "_131" .u64)),
  (82,"_163",.call "core::cmp::impls::{impl core::cmp::Ord for u64}::max"
    [.move "_164" .u64,.move "_192" .u64]),
  (164,"_370",.use (.copy "_306" .usize)),
  (164,"_369",.cast .u64 (.move "_370" .usize)),
  (164,"_371",.use (.copy "_338" .u64)),
  (164,"_372",.binary (.add .panic) (.copy "_369" .u64) (.copy "_371" .u64)),
  (164,"_368",.use (.move "_372" .u64)),
  (165,"_376",.other "&_96"),
  (165,"_375",.call "core::option::{core::option::Option<T>}::is_none" [.move "_376" .other]),
  (167,"_377",.use (.copy "_163" .u64)),
  (167,"_379",.use (.copy "_368" .u64)),
  (167,"_380",.use (.copy "_157" .u64)),
  (167,"_378",minimum "_379" "_380"),
  (168,"_373",.binary .lt (.move "_377" .u64) (.move "_378" .u64)),
  (171,"_382",.use (.copy "_373" .bool)),
  (449,"_625",.use (.copy "_368" .u64)),
  (449,"_626",.use (.copy "_157" .u64)),
  (449,"_624",minimum "_625" "_626"),
  (450,"_131",.use (.move "_624" .u64))]

def deficit : Region where
  entry := 164
  stop pc := if pc == 171 then some (.place "_373") else none
  inputs := [("_20",.input "lld")]
  external pc w := match pc, w.place with
    | 165, "_375" => some (.input "implicit")
    | 168, "_373" => some (.input "below")
    | _, _ => none

def update : Region where
  entry := 448
  stop pc := if pc == 449 then some (.value true)
             else if pc == 451 then some (.value false) else none
  inputs := [("_373",.input "short")]

def recover (g : Graph) (r : Region) : Option Expr := do
  guard (operands g.writes)
  guard (g.edge? 171 == some (.branch (.move "_382" .bool) 193 172))
  guard (g.edge? 449 == some (.jump 450) && g.edge? 450 == some (.jump 451))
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
