import FreedLoop

/-! Projection of the two file windows in link_freed.py. Each includes
one unchanged byte on either side. The new sections lie outside both. -/
open ReplacedLink (Layout Placed Did)
open FreedWrites (Range write)
namespace FreedExample

def before : List UInt8 := [0xc3,0xc3,0xc3,0x77,0xa1,0xb2,0xb2,0xb2,0x55]

def piece (start : Nat) (bytes : List UInt8) (runs : Bool) : Placed Unit UInt8 :=
  ⟨⟨bytes,[],fun _ _ _ => none,fun _ _ => rfl,1,true,!runs,runs⟩,
    start,bytes.length,start,start + bytes.length⟩

def gone := [piece 1 [0xc3] true,piece 4 [0xa1] false,piece 5 [0xb2,0xb2,0xb2] false]

def layout : Layout Unit UInt8 :=
  ⟨[],fun _ => 0,[],fun j => if j = 1 then some 0xcc else if 4 ≤ j ∧ j < 8 then some 0 else before[j]?,
    fun _ _ _ => 0,0,none⟩

def store (file : List UInt8) (a : Nat) (bs : List UInt8) : Option (List UInt8) :=
  some (if bs.isEmpty then file else AnyOrder.put file (a,bs))

def data (a _size : Nat) : Bool := 4 ≤ a && a < 8

def expected : List UInt8 := [0xc3,0xcc,0xc3,0x77,0,0,0,0,0x55]

theorem filled : Did layout gone [] (before[·]?) (expected[·]?) := by
  have stores : FreedLoop.Stores id store id := by
    intro state a bytes next ok
    exact (Option.some.inj ok).symm
  have run : FreedLoop.run data 0xcc 0 store (2^64 - 1) (gone.map FreedLoop.extent) before =
      some expected := by decide
  refine FreedLoop.applied data id 0xcc 0 store id (fresh := []) stores ?_ ?_ ?_ ?_ run ?_ ?_ ?_ ?_ ?_
  · simp [gone,piece]
  · simp [gone,piece]
  · simp [gone,piece,data]
  · simp [gone,piece,layout,Placed.Has]
    grind
  · decide
  · simp
  · simp
  · simp
  · simp

/-- On these windows equality tests all three obligations, including
every outside byte and the exclusive ends of the sections. -/
theorem exact_windows (actual : List UInt8) :
    Did layout gone [] (before[·]?) (actual[·]?) ↔ actual = expected := by
  refine ⟨fun d => ?_,fun h => h.symm ▸ filled⟩
  apply List.ext_getElem?
  intro j
  by_cases h : ∃ p ∈ gone, p.Has j
  · obtain ⟨p,m,hit⟩ := h
    have gap : ∀ q ∈ layout.placed, ¬q.Has j := by simp [layout]
    exact (d.cleared p m j hit gap).trans (filled.cleared p m j hit gap).symm
  · have no : ∀ p ∈ gone, ¬p.Has j := fun p m hit => h ⟨p,m,hit⟩
    exact (d.nothing j no (by simp) (by simp [layout])).trans
      (filled.nothing j no (by simp) (by simp [layout])).symm

-- File edges, empty writes at the join and at EOF, a skipped range,
-- adjacent code and data, then a later store into the vacated code.
example :
    let rs : List Range := [⟨0,2,true,false⟩,⟨2,0,true,false⟩,⟨2,1,false,false⟩,
      ⟨3,1,true,true⟩,⟨4,1,false,true⟩,⟨5,0,false,true⟩]
    rs.filterMap (write (0xcc : UInt8) 0) = [(0,[0xcc,0xcc]),(3,[0xcc]),(4,[0])] ∧
    (rs.filterMap (write (0xcc : UInt8) 0) ++ [(0,[0xeb])]).foldl AnyOrder.put [1,2,3,4,5] =
      [0xeb,0xcc,3,0xcc,0] := by decide

/-- The fills touch both ends of a six-byte file. Two subsequent
copies reuse part of each old range and meet at the empty piece. -/
def old := [piece 0 [1,2,3] true,piece 3 [4,5,6] false]
def fresh := [piece 2 [7] true,piece 3 [] false,piece 3 [8,9] false]
def next : Layout Unit UInt8 :=
  ⟨[],fun _ => 0,fresh,fun j => if j < 3 then some 0xcc else some 0,fun _ _ _ => 0,0,none⟩

theorem reused :
    Did next old fresh (([1,2,3,4,5,6] : List UInt8)[·]?) (([0xcc,0xcc,7,8,9,0] : List UInt8)[·]?) := by
  have stores : FreedLoop.Stores id store id := by
    intro state a bytes after ok
    exact (Option.some.inj ok).symm
  have run : FreedLoop.run (fun _ _ => true) 0xcc 0 store 3 (old.map FreedLoop.extent)
      [1,2,3,4,5,6] = some [0xcc,0xcc,0xcc,0,0,0] := by decide
  refine FreedLoop.applied _ id 0xcc 0 store id (fresh := fresh) stores ?_ ?_ ?_ ?_ run ?_ ?_ ?_ ?_ ?_
  · simp [old,piece]
  · simp [old,piece]
  · simp
  · simp [old,piece,next,Placed.Has]
    grind
  · decide
  · exact fun _ m => m
  · simp [fresh,piece,ReplacedLink.Clear]
  · simp [fresh,piece]
  · simp [fresh,piece]

-- A failed conversion sends an empty slice. An eligible store that
-- fails aborts, and a skipped range never calls that same failing store.
example : FreedLoop.run data 0xcc 0 store 2 [(1,3,true)] before = some before := by decide
example : FreedLoop.run data 0xcc 0 (fun _ _ _ => none) 8 [(1,1,true)] before = none := by decide
example : FreedLoop.run data 0xcc 0 (fun _ _ _ => none) 8 [(1,1,false)] before = some before := by decide

#print axioms reused
#print axioms filled
#print axioms exact_windows
end FreedExample
