import ElfReplaceChurn

/-! Commands whose codegen units changed. -/
open Aeneas Aeneas.Std Result bald_elf_replace_churn
namespace RelinkUnitsCases

instance : Foreign Unit := by constructor <;> intros <;> exact Unit
instance : Calls Unit := by constructor <;> intros <;> exact fail .undef

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- The units are the same, but something else of the command changed. -/
def RelinkUnitsHash : Option Bool :=
  value (only_units_differ (3#u64,4#u64) (some ⟨⟨7#u64,by decide⟩⟩) ⟨7#u64,5#u64⟩)

def exact : core.cmp.Eq Std.U64 := { partialEqInst := core.cmp.PartialEqU64 }
def copy : core.marker.Copy Std.U64 := ⟨core.clone.CloneU64⟩
def hash : core.hash.Hash Std.U64 := ⟨fun _ _ s => ok s⟩
def slice {T : Type} (a b : T) : Slice T := .from [a,b] (by simp; scalar_tac)

/-- Two inputs have one stable name. -/
def RelinkAlike : Option Bool :=
  (value (by_name copy exact hash copy (slice 1#u64 2#u64) (slice 9#u64 9#u64))).map Option.isSome

/-- An object that is no codegen unit came. -/
def RelinkCame : Option Bool :=
  (value (came (slice (toStr "a.o") (toStr "b.o")) (slice (toStr "a.o") (toStr "b.o")) ⟨[(toStr "a.o",toStr "a.o")]⟩)).map fun
    | .Ok _ => true
    | .Err _ => false

def bytes (b : Std.U8) : alloc.vec.Vec Std.U8 := .from [b] (by simp; scalar_tac)

/-- The first of two symbols is one that an earlier library has. -/
def RelinkApart : Option Bool :=
  (value (apart ⟨[bytes 1#u8]⟩ (.from [bytes 1#u8,bytes 2#u8] (by simp; scalar_tac)))).map (·.1)

end RelinkUnitsCases
