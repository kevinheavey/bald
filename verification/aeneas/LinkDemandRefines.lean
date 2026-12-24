import Resize
import GlobalSize
import LinkDemandMir

open Aeneas Aeneas.Std Result bald_elf_replace
namespace LinkDemand.Extracted
abbrev Symbol := bald_elf_replace_elf.Symbol
abbrev Pinned := bald_elf_replace_copies.entry.Pinned

open bald_elf_replace_image in
theorem eligible (s : bald_elf_replace_image.bald_elf_replace_elf.Symbol) :
    bald_elf_replace_image.eligible s =
      ok (Mir.eligible (s.info.val / 16) (s.other.val % 4) s.shndx.val) := by
  let b : Std.U8 := ⟨s.info.bv.ushiftRight 4⟩
  have shift : s.info >>> 4#i32 = ok b := rfl
  have hv : b.val = s.info.val / 16 := by
    change (s.info.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have vis : (s.other &&& 3#u8).val = s.other.val % 4 := by
    change (s.other.val &&& (2^2-1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have eq {t} (x y : UScalar t) : x = y ↔ x.val = y.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp only [bald_elf_replace_image.eligible, Mir.eligible,
    bald_elf_replace_image.bald_elf_replace_elf.Symbol.binding,
    bald_elf_replace_image.bald_elf_replace_elf.Symbol.visibility,
    bald_elf_replace_image.bald_elf_replace_elf.STV_DEFAULT, bald_elf_types.STB_LOCAL,
    bald_elf_types.SHN_UNDEF,shift,lift,bind_ok]
  split_ifs <;> simp [eq,hv,vis,bne_iff_ne] at * <;> grind

/-- Standard Option::is_none_or with the extracted closure. -/
def check (p : Pinned) (old : Option Symbol) : Result Bool :=
  match old with
  | none => ok true
  | some s => patch.closure_31.Insts.CoreOpsFunctionFnOnceTupleShared8SymbolBool.call_once p s

theorem changed (p : Pinned) (old : Option Symbol) :
    check p old = ok (Mir.resized (old.map fun s => s.size.val) p.size.val) := by
  cases old with
  | none => rfl
  | some s =>
    have eq (a b : Std.U64) : a = b ↔ a.val = b.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    simp [check,Mir.resized,patch.closure_31.Insts.CoreOpsFunctionFnOnceTupleShared8SymbolBool.call_once]
    exact Bool.eq_iff_iff.mpr (by simp [eq])

/-- The rows are in the iteration order of the flattened definition maps.
Keys denote exact byte spellings. Model the two independent membership
and image lookups, preserving the order and multiplicity of pushes. -/
def scan (seen : List Nat) (old : Nat → Option Symbol) :
    List (Nat × Pinned) → Result (List Nat)
  | [] => ok []
  | (k,p) :: rs => do
    if seen.contains k then scan seen old rs
    else
      let add ← check p (old k)
      let rest ← scan seen old rs
      ok (if add then k :: rest else rest)

theorem pending (seen : List Nat) (old : Nat → Option Symbol) (rs : List (Nat × Pinned)) :
    scan seen old rs = ok (Mir.pending Prod.fst (fun r => r.2.size.val)
      (fun k => (old k).map fun s => s.size.val) rs seen) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,p⟩
    cases held : seen.contains k <;>
      simp only [scan,held,changed,ih,Mir.pending,List.filter_cons,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,↓reduceIte,bind_ok]
    split <;> simp

#print axioms eligible
#print axioms changed
#print axioms pending
end LinkDemand.Extracted
