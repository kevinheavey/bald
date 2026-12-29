import DriverInputGroupsGuards

/-! Resume DriverInputGroupsControl.row through both stores. Observe
the discriminant at 216 after the first replacement and at 299 after
the second. Each path ends on the back edge to the iterator. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
open Aeneas.Control Control_bald_input

inductive Tail where
  | one
  | noDirs
  | search (success : Bool)

def iteration (replace : Bool) (t : Tail) : View Nat :=
  let base := match t with
    | .one => row true replace
    | .noDirs => row false replace
    | .search _ => row false replace false
  { base with
    stop := fun _ => false
    onEdge := fun pc c =>
      match t with
      | .search b => if pc = 299 then (if c = good b then some [] else none)
                     else base.onEdge pc c
      | _ => base.onEdge pc c }

def startRow (replace : Bool) : List Nat :=
  [53,54,189,190,191,192,193,194,197,198] ++
  if replace then [199,200,201,202,203,204,205,206,207,208] else [215]

def endRow : Tail → List Nat
  | .one => (kept true).drop 11
  | .noDirs => (kept false).drop 11
  | .search b =>
    [216,220,222,223,254,255,256,262,263,267,268,271,272,273,274,275,277,278,279,
     286,288,289,290,291,292,293,294,295,296,297,298,299] ++
    (if b then [300,301] else []) ++ [302,303,304,305,306]

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem paths (replace : Bool) (t : Tail) (word : List Nat) :
    Returns fn_groups (iteration replace t) word ↔ word = startRow replace ++ endRow t := by
  have h : traces fn_groups (iteration replace t) 70 = some [startRow replace ++ endRow t] := by
    cases t with
    | search b => cases replace <;> cases b <;> decide +kernel
    | _ => cases replace <;> decide +kernel
  rw [traces_exact h, List.mem_singleton]

#print axioms paths
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
