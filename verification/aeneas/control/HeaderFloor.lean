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
  (164,"_371",.use (.copy "_307" .usize)),
  (164,"_370",.cast .u64 (.move "_371" .usize)),
  (164,"_372",.use (.copy "_339" .u64)),
  (164,"_373",.binary (.add .panic) (.copy "_370" .u64) (.copy "_372" .u64)),
  (164,"_369",.use (.move "_373" .u64)),
  (165,"_377",.other "&_96"),
  (165,"_376",.call "core::option::{core::option::Option<T>}::is_none" [.move "_377" .other]),
  (167,"_378",.use (.copy "_164" .u64)),
  (167,"_380",.use (.copy "_369" .u64)),
  (167,"_381",.use (.copy "_158" .u64)),
  (167,"_379",minimum "_380" "_381"),
  (168,"_374",.binary .lt (.move "_378" .u64) (.move "_379" .u64)),
  (171,"_383",.use (.copy "_374" .bool)),
  (466,"_635",.use (.copy "_369" .u64)),
  (466,"_636",.use (.copy "_158" .u64)),
  (466,"_634",minimum "_635" "_636"),
  (467,"_131",.use (.move "_634" .u64))]

def deficit : Region where
  entry := 164
  stop pc := if pc == 171 then some (.place "_374") else none
  inputs := [("_20",.input "lld")]
  external pc w := match pc, w.place with
    | 165, "_376" => some (.input "implicit")
    | 168, "_374" => some (.input "below")
    | _, _ => none

def update : Region where
  entry := 465
  stop pc := if pc == 466 then some (.value true)
             else if pc == 468 then some (.value false) else none
  inputs := [("_374",.input "short")]

def recover (g : Graph) (r : Region) : Option Expr := do
  guard (operands g.writes)
  guard (g.edge? 171 == some (.branch (.move "_383" .bool) 193 172))
  guard (g.edge? 466 == some (.jump 467) && g.edge? 467 == some (.jump 468))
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
