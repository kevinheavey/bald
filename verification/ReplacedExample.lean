import ReplacedRooms

/-! A patch for which all that the theorems about moved sections assume holds at once, so they are not about nothing.

`g` stays at 0. `f` was at 10 and grew. The patch gives it room in a segment that it adds, at 200, and `f` stores the address of
`g` in its first byte. -/
namespace ReplacedLink.Example
open PatchedLink (Image Written)

inductive Name | f | g

def g : Source Name Nat := ⟨[1,2],[],fun _ _ _ => none,fun _ _ => rfl,1,true,false,true⟩
def small : Source Name Nat := ⟨[5,5],[],fun _ _ _ => none,fun _ _ => rfl,2,true,false,true⟩
def grown : Source Name Nat where
  bytes := [6,6,6]
  reads := [.g]
  field p _ k := if k = 0 then some (p .g) else none
  only _ same := by funext k; simp only [same .g (List.mem_singleton.mpr rfl)]
  align := 2
  loaded := true
  written := false
  runs := true

def stays : Placed Name Nat := ⟨g,0,2,0,2⟩
def was : Placed Name Nat := ⟨small,10,2,10,12⟩
def now : Placed Name Nat := ⟨grown,200,4,100,104⟩

def text : Segment := ⟨0,50,0,50,false,true⟩
def added : Segment := ⟨200,50,100,50,false,true⟩
def rest : Image Nat := fun j => if j < 150 then some 0 else none

def old : Layout Name Nat := ⟨[text],fun | .f => 10 | .g => 0,[stays,was],rest,fun _ _ _ => 9,0,none⟩
def new : Layout Name Nat := ⟨[text,added],fun | .f => 200 | .g => 0,[stays,now],rest,fun _ _ _ => 9,0,none⟩

theorem moves : Moves old new [stays] [was] [now] where
  before := .refl _
  after := .refl _
  segments := by simp [old,new]
  same := ⟨rfl,rfl,rfl⟩
  rest _ _ _ := rfl

theorem sound_ : Sound old where
  apart := by simp [old,Clear,stays,was]
  stamp := by simp [old]
  suits := by simp [old,stays,was,g,small]; exact ⟨⟨by simp,fun _ => ⟨text,by simp,by simp [text]⟩⟩,⟨by decide,fun _ => ⟨text,by simp,by simp [text]⟩⟩⟩

theorem free : Free new [stays] [now] where
  stays := by simp [Clear,stays,now]
  apart := by simp
  stamp := by simp [new]
  suits := by simp only [List.mem_singleton,forall_eq]; exact ⟨by decide,fun _ => ⟨added,by simp [new],by simp [added,now,grown]⟩⟩

theorem follows : Follows old new [stays] := by simp [Follows,stays,g]

/-- The file that the patch leaves: `f` has the address of `g`, two bytes of its own and one of filling. -/
def after : Image Nat := fun j =>
  if j = 0 then some 1 else if j = 1 then some 2 else if j = 100 then some 0 else if j = 101 ∨ j = 102 then some 6
  else if j = 103 then some 9 else rest j

theorem did : Did new [was] [now] old.written.image after where
  wrote := by
    simp only [List.mem_singleton,forall_eq,Placed.Has,now]
    intro j h
    obtain rfl | rfl | rfl | rfl : j = 100 ∨ j = 101 ∨ j = 102 ∨ j = 103 := by omega
    all_goals rfl
  cleared := by
    simp only [List.mem_singleton,forall_eq,Placed.Has,was]
    intro j h _
    obtain rfl | rfl : j = 10 ∨ j = 11 := by omega
    all_goals rfl
  nothing := by
    simp only [List.mem_singleton,forall_eq,Placed.Has,was,now]
    intro j a b _
    by_cases h : j < 2
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals rfl
    · have none_ : old.written.pieces.find? (·.Has j) = none := by
        rw [List.find?_eq_none]
        intro p hp
        simp only [Layout.written,old,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl
        · have : ¬(0 ≤ j ∧ j < 2) := by omega
          exact fun h => this (of_decide_eq_true h)
        · have : ¬(10 ≤ j ∧ j < 12) := by omega
          exact fun h => this (of_decide_eq_true h)
      show after j = old.written.plain j
      rw [Written.plain,none_]
      simp only [after,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 100 by omega,show ¬(j = 101 ∨ j = 102) by omega,show j ≠ 103 by omega,
        ite_false]
      rfl

/-- `replaced` applies, and says which bytes a full link has at the new place of `f`. -/
theorem applies : Sound new ∧ after = new.written.image := replaced moves sound_ free follows rfl did

/-! Two objects have the inline function `h`, and each its own copy of the text that `h` uses, at 20 and at 30. The patch keeps the
copy of `h` that reads the text at 30. A full link would choose the other. -/

def reads (n : Name) : Source Name Nat where
  bytes := [7]
  reads := [n]
  field p _ k := if k = 0 then some (p n) else none
  only _ same := by funext k; simp only [same n (List.mem_singleton.mpr rfl)]
  align := 1
  loaded := true
  written := false
  runs := true

def kept : Placed Name Nat := ⟨reads .g,0,1,0,1⟩
def chosen (p : Placed Name Nat) : Placed Name Nat := { p with source := reads .f }
def patched : Layout Name Nat := ⟨[text],fun | .f => 20 | .g => 30,[kept],rest,fun _ _ _ => 9,0,none⟩

theorem like : ∀ p ∈ patched.placed, Similar patched (fun _ => .g) (fun _ => 2) p (chosen p) := by
  simp only [patched,List.mem_singleton,forall_eq]
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,?_⟩
  simp only [chosen,reads,List.mem_singleton,forall_eq]
  refine .inr ⟨fun k h => ?_,?_⟩
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals exact ⟨rfl,by simp [Layout.at,text,Layout.written,Written.image,Written.plain,PatchedLink.stamped,kept,Placed.piece,
      PatchedLink.Piece.Has,rest]⟩
  · simp [text]

/-- The two files are not the same: the first byte is the address of the one text or of the other. -/
theorem differ : patched.written.plain 0 = some 30 ∧ (patched.choose chosen).written.plain 0 = some 20 := ⟨rfl,rfl⟩
theorem like_applies : Sound patched → Sound (patched.choose chosen) := (similar like).1

end ReplacedLink.Example

namespace ReplacedRooms.Example

/-- Object 0 leaves a range with a name and a plain one, and a segment has an unused end. -/
def land : Land where
  named := [⟨10,20⟩]
  plain k := if k = 0 then [⟨30,40⟩] else []
  spare := [⟨200,250⟩]
  own k := by split <;> simp
  others j k ne a ha b hb := by split at ha <;> split at hb <;> simp_all
  between k a ha b hb := by split at ha <;> simp_all [Apart]
  ends := by simp
  beyond := by
    simp only [List.mem_singleton,forall_eq]
    exact ⟨by simp [Apart],fun k a ha => by split at ha <;> simp_all [Apart]⟩
  fixed k i := if k = 0 ∧ i = 7 then some ⟨50,58⟩ else none
  alone := by intro j i k n a b ha hb; split at ha <;> split at hb <;> simp_all
  aside := by
    intro k i a ha
    split at ha <;> simp at ha
    subst ha
    exact ⟨by simp [Apart],fun j r hr => by split at hr <;> simp_all [Apart],by simp [Apart]⟩

/-- One claim of each kind: a thread-local block at the end of the segment, a section that stays, one in the plain range, one in the
segment, and section 7, whose place means something. -/
theorem lays : Lays land ⟨0,[⟨50,58⟩,⟨200,204⟩,⟨32,36⟩,⟨10,14⟩,⟨240,250⟩],[⟨36,40⟩],[⟨204,240⟩],8⟩ := by
  refine .claim (.claim (.claim (.claim (.claim .start (.fresh _ ⟨240,250⟩ [] [] ⟨200,250⟩ ⟨200,240⟩ rfl ?_ ?_ ?_)) (.stays _ ⟨10,14⟩ ⟨10,20⟩ ?_ ?_ ?_)) (.again _ ⟨32,36⟩ ⟨30,40⟩ [⟨36,40⟩] ?_ ?_ ?_ ?_))
    (.fresh _ ⟨200,204⟩ [] [] ⟨200,240⟩ ⟨204,240⟩ rfl ?_ ?_ ?_)) (.fixed _ ⟨50,58⟩ 7 ?_ ?_)
  all_goals simp [land,Within,Apart]

theorem applies : [Span.mk 50 58,⟨200,204⟩,⟨32,36⟩,⟨10,14⟩,⟨240,250⟩].Pairwise Apart := (claimed_free lays).1

end ReplacedRooms.Example

#print axioms ReplacedLink.Example.applies
#print axioms ReplacedLink.Example.like_applies
#print axioms ReplacedRooms.Example.applies
