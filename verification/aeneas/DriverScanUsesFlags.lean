import DriverProductionFlags
import Batteries.Tactic.OpenPrivate

/-! Follow a single global ID through the ordered flag traversal.
A fixed link still processes local IFUNC definitions. -/
open Aeneas Aeneas.Std Result bald_reloc AllPaths
namespace LinkReference.Equivalence.DriverScanUses
open DriverProductionFlags
open bald_input_types (GlobalId)
open bald_resolve_types (Global Resolution)
variable {ρ : Type} [Foreign ρ]

private theorem indexId {n : Nat} (lt : n < 2^UScalarTy.Usize.numBits)
    (small : n < 2^32) {id : GlobalId}
    (got : GlobalId.from_usize_unchecked (Std.Usize.ofNatCore n lt) = ok id) :
    id.val = n := by
  have fits : Std.Usize.ofNatCore n lt ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
    rw [UScalar.le_equiv,Std.Usize.ofNatCore,UScalar.ofNatCore_val_eq]
    simp [U32.rMax]
    omega
  have cut : GlobalId.from_usize_unchecked (Std.Usize.ofNatCore n lt) =
      ok (UScalar.cast .U32 (Std.Usize.ofNatCore n lt)) := by
    have check := Straight.holds _ fits
    clear fits
    simp only [GlobalId.from_usize_unchecked,lift,bind_ok, *]
  rw [cut,ok.injEq] at got
  rw [← got,UScalar.cast_val_eq,Std.Usize.ofNatCore,UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt small

/-- The index is already a GlobalId from the file's symbol map. Thus
no bound on the total length or promise about unchecked casts is needed. -/
theorem indexed (p : FlagPolicy (σ := ρ)) (n : Nat) (gs : List Global) :
    Every (collect p n gs) fun flags => ∀ i (id : GlobalId) g, id.val = n + i →
      gs[i]? = some g → ∃ f, flags[i]? = some f ∧ global_flags_of p (id,g) false = ok f := by
  induction gs generalizing n with
  | nil => exact Every.value (by simp)
  | cons g gs ih =>
    rw [collect]
    split
    · rename_i lt
      refine Every.step fun k hk => ?_
      simp only [lookup,bind_ok]
      refine Every.step fun f hf => Every.step fun fs hs => Every.value ?_
      intro i id z pos hit
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
        subst z
        have small : n < 2^32 := by rw [Nat.add_zero] at pos; rw [← pos]; scalar_tac
        have eq : k = id := UScalar.eq_of_val_eq ((indexId lt small hk).trans pos.symm)
        exact ⟨f,rfl,eq ▸ hf⟩
      | succ i => exact ih (n+1) fs hs i id z (by omega) hit
    · intro _ h
      simp at h

theorem symType (s : bald_elf_abi.Sym) :
    bald_elf_abi.Sym.sym_type s = ok 10#u8 ↔ s.st_info.val % 16 = 10 := by
  change ok (s.st_info &&& 15#u8) = ok 10#u8 ↔ _
  rw [ok.injEq,UScalar.eq_equiv,UScalar.val_and]
  exact iff_of_eq (congrArg (· = 10) (Nat.and_two_pow_sub_one_eq_mod s.st_info.val 4))

open private of_section Part Part.own from GlobalFlags in
/-- No sortedness of assignment tables or restriction on absolute
symbols is involved. Bit 16 detects precisely the unswept IFUNC case. -/
theorem sectionBits {files : Slice bald_input_types.ObjectFile} {r : Resolution (σ := ρ)}
    {publish : Bool} {id : GlobalId} {g : Global} {o s f}
    (defn : g.def = .Section o) (here : GlobalFlags.Symbol files o s)
    (call : global_flags_of (policy files r publish) (id,g) false = ok f) :
    f &&& 1#u8 = 0#u8 ∧ (f &&& 16#u8 ≠ 0#u8 ↔
      (do let i ← GlobalId.index id; swept r i) = ok false ∧ s.st_info.val % 16 = 10) := by
  refine ⟨(classify _ rfl id g f call).mpr (by simp [GlobalFlags.Library,defn]),?_⟩
  have part : Part files r (policy files r publish).weak id g false f := by
    apply of_section files r _ id g false o defn
    have vis : bald_resolve_types.Global.impl.visibility g = ok g.visibility := rfl
    simpa [global_flags_of,definition_flags,GlobalFlags.interposable,GlobalFlags.relaxable,
      GlobalFlags.base,GlobalFlags.dynamic,defn,vis,policy] using call
  refine (Part.own part).trans ?_
  simp only [GlobalFlags.Own,defn,Bool.false_eq_true,false_implies,true_and]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨s,here,(symType s).mpr h⟩⟩
  rintro ⟨t,atT,ht⟩
  rw [here.unique atT]
  exact (symType t).mp ht

#print axioms indexed
#print axioms symType
#print axioms sectionBits
end LinkReference.Equivalence.DriverScanUses
