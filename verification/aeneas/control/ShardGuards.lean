import Aeneas.Control.Boolean
import Control_bald_layout_bin_merge_core
import Control_bald_shard_exact
import DynShardMir
import Operands

/-! Occupied slots in the two merge tables. The Boolean projection follows
both successors. The operand checks identify the external predicates at
the cut, including the alignment mask, byte equality and the hit result.
They assume successful operations on a valid, initialized slot. -/
open Aeneas.Control.Boolean Aeneas.Control.Data Relr.Dynamic.Shard
namespace ShardGuards
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev fast := Control_bald_layout_bin_merge_core.bool_fn_lookup
abbrev exactTable := Control_bald_shard_exact.bool_fn_lookup

private def stopAt (hit miss pc : Nat) : Option Output :=
  if pc == hit then some (.value true)
  else if pc == miss then some (.value false) else none

private def alignment (pc : Nat) (slot : String) (k : Nat) : List Observe.Definition :=
  let n := fun i => "_" ++ toString (k + i)
  [(pc,n 3,.use (.copy (slot ++ ".out") .u32)),
   (pc,n 2,.cast .u64 (.move (n 3) .u32)),
   (pc,n 5,.use (.copy "_4" .u64)),
   (pc,n 6,.binary (.sub .panic) (.copy (n 5) .u64) (.int .u64 1)),
   (pc,n 4,.use (.move (n 6) .u64)),
   (pc,n 1,.binary .and (.move (n 2) .u64) (.move (n 4) .u64)),
   (pc,n 0,.binary .eq (.move (n 1) .u64) (.int .u64 0))]

private def hit (pc : Nat) (slot out tmp : String) : List Observe.Definition :=
  [(pc,tmp,.use (.copy (slot ++ ".out") .u32)),
   (pc,out,.cast .u64 (.move tmp .u32)),
   (pc,"_0",.construct "()<u64, bool>" none [.move out .u64,.bool false])]

def fastInputs := [
    (0,"_6",Rhs.use (.copy "_2.0" .u64)),
    (0,"_7",.use (.copy "_2.1" .u64)),
    (18,"_76",.use (.copy "(*_70).hash" .u64)),
    (18,"_77",.use (.copy "_6" .u64)),
    (18,"_75",.binary .eq (.move "_76" .u64) (.move "_77" .u64)),
    (19,"_79",.use (.copy "(*_70).hash2" .u64)),
    (19,"_80",.use (.copy "_7" .u64)),
    (19,"_78",.binary .eq (.move "_79" .u64) (.move "_80" .u64)),
    (20,"_83",.use (.copy "(*_70).len" .u32)),
    (20,"_82",.cast .usize (.move "_83" .u32)),
    (20,"_85",.other "&(*_3) with_metadata(read _3.metadata)"),
    (20,"_84",.call "core::slice::{[T]}::len" [.move "_85" .other]),
    (21,"_81",.binary .eq (.move "_82" .usize) (.move "_84" .usize)),
    (22,"_86",.use (.constant "const CHECK_ALIGN"))] ++
  alignment 23 "(*_70)" 87 ++ hit 26 "(*_70)" "_94" "_95"

def exactInputs := [
    (0,"_6",Rhs.use (.copy "_2.0" .u64)),
    (22,"_71",.use (.copy "(*_66).hash" .u64)),
    (22,"_72",.use (.copy "_6" .u64)),
    (22,"_70",.binary .eq (.move "_71" .u64) (.move "_72" .u64)),
    (23,"_73",.use (.constant "const CHECK_ALIGN")),
    (27,"_82",.other "&(*(*_66).bytes) with_metadata(read (*_66).bytes.metadata)"),
    (27,"_83",.other "&(*_3) with_metadata(read _3.metadata)"),
    (27,"_81",.call "core::slice::cmp::{impl core::cmp::PartialEq<[U]> for [T]}::eq"
      [.move "_82" .other,.move "_83" .other])] ++
  alignment 24 "(*_66)" 74 ++ hit 29 "(*_66)" "_84" "_85"

def fastRegion : Region where
  entry := 18
  stop := stopAt 26 31
  external pc w := match pc, w.place with
    | 18, "_75" => some (.input "first")
    | 19, "_78" => some (.input "second")
    | 21, "_81" => some (.input "length")
    | 22, "_86" => some (.input "strict")
    | 23, "_87" => some (.input "aligned")
    | _, _ => none

def exactRegion : Region where
  entry := 22
  stop := stopAt 29 33
  external pc w := match pc, w.place with
    | 22, "_70" => some (.input "first")
    | 23, "_73" => some (.input "strict")
    | 24, "_74" => some (.input "aligned")
    | 27, "_81" => some (.input "bytes")
    | _, _ => none

def recover (g : Graph) (inputs : List Observe.Definition) (r : Region) : Option Expr := do
  guard (Observe.writes g.writes inputs)
  project g r

private def bindInputs (first second len strict : Bool) (off align : Nat) (bytes : Bool) :
    String → Bool
  | "first" => first
  | "second" => second
  | "length" => len
  | "strict" => strict
  | "aligned" => off &&& (align-1) == 0
  | "bytes" => bytes
  | _ => false

theorem fast_eq (first second len strict : Bool) (off align : Nat) :
    (recover fast fastInputs fastRegion).map
      (Expr.eval (bindInputs first second len strict off align false)) =
    some (Mir.fastHit first second len strict off align) := by
  have tree : recover fast fastInputs fastRegion = some
      (.branch (.input "first")
        (.branch (.input "second")
          (.branch (.input "length")
            (.branch (.input "strict")
              (.branch (.input "aligned") (.const true) (.const false))
              (.const true)) (.const false)) (.const false)) (.const false)) := by decide +kernel
  rw [tree]
  simp [Expr.eval, bindInputs, Mir.fastHit] <;> grind

theorem exact_eq (same strict : Bool) (off align : Nat) (left right : List Nat) :
    (recover exactTable exactInputs exactRegion).map
      (Expr.eval (bindInputs same false false strict off align (left == right))) =
    some (Mir.hit same strict off align left right) := by
  let bytes : Expr := .branch (.input "bytes") (.const true) (.const false)
  have tree : recover exactTable exactInputs exactRegion = some
      (.branch (.input "first")
        (.branch (.input "strict") (.branch (.input "aligned") bytes (.const false)) bytes)
        (.const false)) := by decide +kernel
  rw [tree]
  simp [bytes, Expr.eval, bindInputs, Mir.hit] <;> grind

#print axioms fast_eq
#print axioms exact_eq
end ShardGuards
