import CopyOwners
import ChangedNames

/-! Ordinary default-visible function promotions. The caller of Rust
`select_owner` has validated the functions and their relocations, and
enumerates every nonlocal definition with the requested byte spelling.
A weak row is not a strong owner. Two strong rows in the same object
still collide. -/
open Aeneas Aeneas.Std Result
open ChangedNames (Meaning)
namespace IncrementalElfNames

abbrev File := Std.U32
abbrev Spelling := List Std.U8

/-- Absolute symbol table index, physical section and section-relative value. -/
structure Def where
  sym : Std.U32
  sec : Std.U32
  value : Std.U64
  weak : Bool

/-- The file id is stable across the edit. Its index in the object slice
passed to strong_owner can differ. -/
structure Row where
  file : File
  symbol : Def

def Row.place (r : Row) : Meaning File :=
  .place (r.file,r.symbol.sec.val) (Int.ofNat r.symbol.value.val)

def Row.candidate (slot : File → Std.Usize) (r : Row) : CopyOwners.Definition :=
  ⟨slot r.file,r.symbol.weak,false,false,false,false⟩

def strong (rows : List Row) := rows.filter fun r => !r.symbol.weak

/-- Ordinary command order, without multiple definitions or archive reordering.
The empty case here models a strong request. -/
def resolve (rows : List Row) : Option (Meaning File) :=
  match strong rows with
  | [] => some (rows.head?.map Row.place |>.getD .missing)
  | [r] => some r.place
  | _ => none

private def outcome : List Std.Usize → Option (Option Std.Usize)
  | [] => some none
  | [x] => some (some x)
  | _ => none

private theorem count (slot : File → Std.Usize) (rows : List Row) (owner : Option Std.Usize) :
    CopyOwners.patch (rows.map (Row.candidate slot)) owner =
      ok (outcome (owner.toList ++ (strong rows).map (fun r => slot r.file))) := by
  induction rows generalizing owner with
  | nil => cases owner <;> rfl
  | cons r rs ih =>
    cases h : r.symbol.weak with
    | true =>
      have next : bald_elf_replace_copies.select_owner owner (slot r.file) 2#u8 = ok (.Ok owner) := rfl
      simpa [CopyOwners.patch,Row.candidate,strong,h,next] using ih owner
    | false =>
      cases owner with
      | none =>
        have next : bald_elf_replace_copies.select_owner none (slot r.file) 1#u8 =
            ok (.Ok (some (slot r.file))) := rfl
        simpa [CopyOwners.patch,Row.candidate,strong,h,next] using ih (some (slot r.file))
      | some o =>
        have next : bald_elf_replace_copies.select_owner (some o) (slot r.file) 1#u8 = ok (.Err ()) := rfl
        simp [CopyOwners.patch,Row.candidate,strong,h,next,outcome]

/-- Model the final missing-owner error of strong_owner as well as the
duplicate error from the translated fold. -/
def promote (slot : File → Std.Usize) (rows : List Row) : Result (Option Std.Usize) := do
  let answer ← CopyOwners.patch (rows.map (Row.candidate slot)) none
  ok answer.join

theorem accepted {slot : File → Std.Usize} {rows : List Row} {k : Std.Usize} :
    promote slot rows = ok (some k) ↔ ∃ r, strong rows = [r] ∧ slot r.file = k := by
  unfold promote
  rw [count]
  cases strong rows with
  | nil => simp [outcome]
  | cons r rs => cases rs <;> simp [outcome]

/-- The same winning slot in the strict full-link binding fold. -/
theorem binding {slot : File → Std.Usize} {rows : List Row} {k : Std.Usize}
    (run : promote slot rows = ok (some k)) :
    CopyOwners.fullLink (rows.map (Row.candidate slot)) .undef none = some (some k) := by
  obtain ⟨r,one,rfl⟩ := accepted.mp run
  have eq := count slot rows none
  rw [CopyOwners.owner_exact,one] at eq
  simpa [outcome] using eq

theorem lost (slot : File → Std.Usize) (rows : List Row)
    (weak : ∀ r ∈ rows, r.symbol.weak = true) : promote slot rows = ok none := by
  have empty : strong rows = [] := by
    simpa [strong,List.filter_eq_nil_iff] using weak
  unfold promote
  rw [count,empty]
  simp [outcome]

#print axioms accepted
#print axioms binding
#print axioms lost
end IncrementalElfNames
