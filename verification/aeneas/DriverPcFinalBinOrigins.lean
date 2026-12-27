import DriverPcFinalBinRows

/-! Pull back the operands of the actual Ok(Bin) to the cut. Read the
constructor in declaration order. The compiler stages the fields in
three different rows, in a *different* order. Follow the two merge
tuple projections as well. Remaining local names denote values at the
cut; script outputs are identified by their producing instructions. -/
namespace DriverPcFinalBin
open Aeneas.Control Aeneas.Control.Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Control_bald_layout_bin

def place : Arg → Option String
  | .copy x _ | .move x _ => some x
  | _ => none

def staged (t : Table) (x : String) :=
  Data.at? t 1185 x <|> Data.at? t 1186 x <|> Data.at? t 1187 x

def tupleSource (t : Table) (idx : Nat) : Option String := do
  let .construct _ none fields ← Data.at? t 1165 "_1592" | none
  let reg ← place (← fields[idx]?)
  let .use v ← Data.at? t 1165 reg | none
  place v

inductive Origin where
  | localVal (slot : String)
  | classSpills
  | mergeBlocks
  | aux
  | scriptData
  | fills
  deriving DecidableEq, Repr

open Origin

def origin (t : Table) (arg : Arg) : Option Origin := do
  let rhs ← staged t (← place arg)
  match rhs with
  | .call "bald_script_class_spill_types::{impl core::default::Default for bald_script_class_spill_types::ClassSpills}::default" [] =>
      return classSpills
  | .call "core::convert::{impl core::convert::Into<U> for T}::into" [v] =>
      let .use (.move "_1543.dots" _) ← staged t (← place v) | none
      return aux
  | .use v =>
      let x ← place v
      match x with
      | "_1595" => return mergeBlocks
      | "_1543.data" => return scriptData
      | "_1543.fills" => return fills
      | "_1590" | "_1591" =>
        let .use (.move component _) ← Data.at? t 1167 x | none
        let idx ← match component with
          | "_1592.0" => some 0
          | "_1592.1" => some 1
          | _ => none
        return localVal (← tupleSource t idx)
      | _ => return localVal x
  | _ => none

def fields (t : Table) : Option (List Origin) := do
  let .construct _ (some 0) [v] ← Data.at? t 1207 "_0" | none
  let .use bin ← Data.at? t 1207 (← place v) | none
  let .construct _ none args ← Data.at? t 1187 (← place bin) | none
  args.mapM (origin t)

/-- OutSecs, placements, candidates, merge, writes, many, commons,
common and TLS ids, plans, spills, script blocks/aux/data/fills,
order targets, metadata, stack, warnings, EH, hosted and deletions. -/
def sources : List Origin :=
  [localVal "_15",localVal "_16",localVal "_17",localVal "_516",localVal "_518",
   localVal "_517",localVal "_599",localVal "_636",localVal "_637",localVal "_18",
   classSpills,mergeBlocks,aux,scriptData,fills,localVal "_425",localVal "_1377",
   localVal "_24",localVal "_25",localVal "_26",localVal "_947",localVal "_468"]

theorem returnSlots : fields data_fn_bin_finish = some sources := by decide +kernel

#print axioms returnSlots
end DriverPcFinalBin
