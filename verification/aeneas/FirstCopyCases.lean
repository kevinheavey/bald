import ElfReplaceFirstCopy

/-! Four files with the places 5, 2, 9 and 2 more, and answers of which one is missing. -/
open Aeneas Aeneas.Std Result bald_elf_replace_first_copy
namespace FirstCopyCases

def answer {A B : Type} (f : A → B) : core.ops.function.Fn Unit A B where
  FnMutInst := { FnOnceInst := ⟨fun _ a => ok (f a)⟩, call_mut := fun _ a => ok (f a,()) }
  call _ a := ok (f a)

/-- The first of files with these places, 9 if nothing tells. -/
def earliest (places : List (Option Nat)) (count : Std.Usize) : Nat :=
  match (first (answer fun p => do pure (decide ((← places[p.1.val]?.join) < (← places[p.2.val]?.join)))) count ()).match with
  | .ok (.Ok k) => k.val
  | _ => 9

def FirstLater := [earliest [some 5,some 2,some 9,some 4] 4#usize,earliest [some 1,some 2] 2#usize]
def FirstUntold := earliest [some 5,none,some 1] 3#usize

/-- 1 for yes, 0 for no, 9 if nothing tells. -/
def any (told : List (Option Bool)) (count : Std.Usize) : Nat :=
  match (any_before (answer fun i => told[i.val]?.join) count ()).match with
  | .ok (.Ok b) => b.toNat
  | _ => 9

def AnyUntold := [any [some false,none] 2#usize,any [none,some true] 2#usize,any [some false] 1#usize]
end FirstCopyCases
