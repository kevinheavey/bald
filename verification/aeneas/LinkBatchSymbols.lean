import LinkBatchLookup
import LinkDispatchInput

/-! Project the selected definitions once per input object. Both replays
use the input symbol number to read the same table. Unused symbols need
not resolve. A missing definition at an active site is never a zero. -/
open Aeneas Aeneas.Std Result Relr.Elf Relr.Elf.Objects
open Relr.Extracted.Reader LinkLayout LinkObjects LinkPlan LinkReference.Extracted
namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open bald_resolve_binding.bald_resolve_types

structure Symbols where
  firstGlobal : Std.Usize
  rows : List (Option Destination)
  fits : rows.length ≤ Std.Usize.max

private def choose (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (idx : Nat) (f : FileInfo) (n : Nat) : Option Destination :=
  let key := symbolAt idx f n
  match (select j l g key.1 key.2).match with
  | .ok (.resolved t) => some t
  | _ => none

def collect (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (idx : Nat) (f : FileInfo) : Symbols :=
  ⟨scalar ((f.sections[f.table]?).map (·.info) |>.getD f.symbols.size),
    (List.range (count f)).map (choose select j l g idx f),
    by simp [count]⟩

variable {select : SelectorFn} {j : Job} {l : Layout} {g : Global}
  {idx : Nat} {f : FileInfo} {x : Action} {t : Destination}

theorem collected (indexed : x.indexed idx f)
    (found : select j l g x.symbol x.weak = ok (.resolved t)) :
    (collect select j l g idx f).rows[x.row.sym.val]? = some (some t) := by
  simp [collect,indexed.1,choose,indexed.2,found]

namespace Symbols
open Dispatch.Values bald_output_apply_merge.bald_input_types

def flag (t : Destination) : Std.U8 := if t.weak_undefined then 64#u8 else 0#u8

def slice {α : Type} (s : Symbols) (p : Destination → α) : Slice α :=
  .from (s.rows.map fun o => p (o.getD Binding.nullTarget)) (by simpa using s.fits)

variable {s : Symbols} {n : Std.U32}

theorem entry {α : Type} (p : Destination → α) (hit : s.rows[n.val]? = some (some t)) :
    (s.slice p).val[n.val]? = some (p t) := by
  simp [slice,hit]

def table (s : Symbols) (first : Bool) (file : ObjectFile) : Dispatch.Values.Table :=
  ⟨first,file,s.slice (·.address),s.slice flag⟩

def input (first : Bool) (file : ObjectFile) (hit : s.rows[n.val]? = some (some t)) :
    Input n t.address := by
  refine ⟨s.table first file,entry _ hit,flag t,entry _ hit,?_⟩
  cases isWeak : t.weak_undefined <;> simp only [flag,isWeak] <;> decide

theorem reads (first : Bool) (file : ObjectFile) (hit : s.rows[n.val]? = some (some t)) :
    fetch (s.table first file) n = ok (some t.address) :=
  fetch_eq (input first file hit)

end Symbols
end LinkReference.Batch
