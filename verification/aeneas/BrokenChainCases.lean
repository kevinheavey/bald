import ElfReplaceImportsKept

/-! Section 0 of object 1 defines the name x. Section 5 of object 2 calls x, and its own chain is intact. -/
open Aeneas Aeneas.Std Result bald_elf_replace_imports_kept
namespace BrokenChainCases

def copyNat : core.marker.Copy Nat := { cloneInst := { clone := fun k => ok k } }
def sameNat : core.cmp.PartialEq Nat Nat where
  eq a b := ok (decide (a = b))
  ne a b := ok (decide (a ≠ b))
def pure {A B : Type} (f : A → B) : core.ops.function.Fn Unit A B where
  FnMutInst := { FnOnceInst := ⟨fun _ a => ok (f a)⟩, call_mut := fun _ a => ok (f a,()) }
  call _ a := ok (f a)

def x : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from [120#u8] (by simp; scalar_tac)
def none_ : Slice Std.Usize := .from [] (by simp)

def refs : rescue.References Unit Nat where
  defined _ k _ := ok (some (if k = 1 then alloc.vec.Vec.from [x] (by simp; scalar_tac) else alloc.vec.Vec.new _),())
  «local» _ _ _ := ok (some none_,())
  callers _ k _ := ok (some (if k = 2 then .from [5#usize] (by simp; scalar_tac) else none_),())

/-- Sections are remembered by their owner and index. -/
def first : core.ops.function.FnMut (List (Std.U32 × Std.Usize)) (Std.U32 × Std.Usize) Bool where
  FnOnceInst := ⟨fun s p => ok (decide (p ∉ s))⟩
  call_mut s p := ok (decide (p ∉ s),p :: s)

def owner (k : Nat) : Std.U32 := if k = 1 then 1#u32 else 2#u32

def ChainCaller : Option Bool :=
  match (rescue.walk copyNat sameNat refs (pure fun _ => false) (pure fun _ => .from [1,2] (by simp; scalar_tac)) (pure owner)
    (pure fun p => decide (p = (2#u32,5#usize))) first (1,1#u32,0#usize) () ⟨(),(),(),()⟩ []).match with
  | .ok (.Ok b,_) => some b
  | _ => none

/-- The section on top was visited before. -/
def ChainDuplicate : Option Nat :=
  match (rescue.Frontier.next copyNat sameNat first
    ⟨alloc.vec.Vec.from [(1,1#u32,3#usize),(1,1#u32,4#usize)] (by simp; scalar_tac),9#u16⟩ [(1#u32,4#usize)]).match with
  | .ok (.Ok (some s),_,_) => some s.2.2.val
  | _ => none

/-- A caller whose chain is broken too waits with its owner. -/
def ChainOwner : List (Nat × Nat × Nat) :=
  match (rescue.Frontier.follow copyNat sameNat (pure fun _ => false) ⟨alloc.vec.Vec.new _,9#u16⟩ (2,2#u32,5#usize) ()).match with
  | .ok (_,f) => f.pending.val.map fun s => (s.1,s.2.1.val,s.2.2.val)
  | _ => []

/-- Only an object laid out again uses the name. -/
def UseRetained : Option Bool :=
  match (Uses.wanted (pure fun _ => false) (pure fun _ => true) (⟨fun _ _ => ok false⟩ : core.ops.function.FnOnce Unit Unit Bool)
    (⟨(),()⟩ : Uses Unit Unit) (.from [102#u8] (by simp; scalar_tac)) ()).match with
  | .ok b => some b
  | _ => none

end BrokenChainCases
