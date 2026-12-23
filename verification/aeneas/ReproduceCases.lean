import Reproduce

/-! Take the first group of short command lines, and replay the words of Mach-O options. -/
open Aeneas Aeneas.Std Result
open bald_reproduce arguments
namespace ReproduceCases

def words (w : List Std.Str) : Slice Std.Str := if h : w.length ≤ Usize.max then Slice.from w h else Slice.new _

/-- An option that owns `n` words when another word follows it. -/
def owner : core.ops.function.FnOnce Std.Usize (Std.Str × Option Std.Str) Std.Usize :=
  ⟨fun n p => ok (if p.2.isSome then n else 0#usize)⟩

/-- Whether the group is a literal tail, its number of words, and the words left. -/
def take (w : List Std.Str) (delimiter : Bool) (n : Std.Usize) : Option (Option (Bool × Nat) × Nat) :=
  match (next_group owner (words w) delimiter n).match with
  | .ok (g,left) => some (g.map (fun | .Words _ v => (false,v.val.length) | .LiteralTail v => (true,v.val.length)),left.val.length)
  | _ => none

def GroupTail := (take [toStr "--",toStr "a",toStr "b"] true 1#usize,take [toStr "--",toStr "a",toStr "b"] false 1#usize)
def GroupNext := take [toStr "-o",toStr "--",toStr "b"] true 1#usize
def GroupEnd := take [toStr "-platform_version",toStr "a",toStr "b"] true 3#usize

def role (head : Std.Str) : Option (Option Bool) :=
  match (MachOOperands.for_option head).match with
  | .ok r => some (r.map fun | .SectionInput => true | .Literals => false)
  | _ => none

def MachoRole := [role (toStr "-sectcreate"),role (toStr "-segcreate"),role (toStr "-segprot"),role (toStr "-o")]

def replayed (index : Std.Usize) : Option Nat :=
  match (MachOOperands.SectionInput.replay (⟨fun _ _ => ok (toStr "archived")⟩ : core.ops.function.FnOnce Unit Std.Str Std.Str) index (toStr "a") ()).match with
  | .ok s => some (Slice.val s).length
  | _ => none

def MachoFile := [replayed 0#usize,replayed 1#usize,replayed 2#usize]

end ReproduceCases
