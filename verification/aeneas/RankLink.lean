import LayoutBuiltinStep
import Straight
import NameTests

/-! The rank that GNU ld's x86-64 links give a section in the end: ifunc slots that startup code fills join the RELRO run, and
tables of other targets leave it. `.bss` comes after other data even if the file stores it. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_step
open Relr.Dynamic.Merge NameTests
namespace RankLink
-- The two builds of the crate do not need the same steps.
set_option linter.unusedSimpArgs false

def slots : List Name := [str ".igot",str ".igot.plt",str ".iplt"]
def tables : List Name := [str ".toc",str ".got2"]

/-- The rank, from the one of the name, the flags and the type. -/
def linked (now : Bool) (n : Name) (flags r : Nat) : Nat :=
  if flags &&& 3 = 3 ∧ (now && slots.contains n) = true then 34 else if r = 34 ∧ tables.contains n = true then 37 else if r = 37 ∧ n = str ".bss" then 40 else r

private theorem slots_eq : slots = [[46,105,103,111,116],[46,105,103,111,116,46,112,108,116],[46,105,112,108,116]] := by decide
private theorem tables_eq : tables = [[46,116,111,99],[46,103,111,116,50]] := by decide

/-- The rules of x86-64 links in GNU mode. -/
structure Native (now : Bool) (rules : relro.RankRules) : Prop where
  gnu : rules.lld = false
  now : rules.now = now
  ppc64 : rules.ppc64 = false
  ppc32 : rules.ppc32 = false
  aarch64 : rules.aarch64 = false

theorem foreign {now : Bool} {rules : relro.RankRules} (native : Native now rules) (n : Slice Std.U8) :
    Among tables n (relro.foreign_table n rules) := by
  rw [tables_eq]
  unfold relro.foreign_table
  simp only [native.ppc64,native.ppc32]
  among

theorem stored (r : Std.U32) (n : Slice Std.U8) :
    Gives (fun v => v.val = if r.val = 37 ∧ bytes n = str ".bss" then 40 else r.val) (relro.stored_bss r n) := by
  have word : str ".bss" = [46,98,115,115] := by decide
  have same : (r = 37#u32) = (r.val = 37) := by rw [UScalar.eq_equiv]; rfl
  rw [word]
  unfold relro.stored_bss
  refine .either (fun e => ?_) (fun e => ⟨_,rfl,by rw [ite_eq_right fun x => e (same ▸ x.1)]⟩)
  refine Gives.next (P := fun b => b = [[46,98,115,115]].contains (bytes n)) ?_ fun b is => ?_
  · change Among [[46,98,115,115]] n _
    among
  · subst is
    refine .either (fun k => ⟨_,rfl,?_⟩) (fun k => ⟨_,rfl,?_⟩)
    · rw [ite_eq_left ⟨same ▸ e,by simpa using k⟩]; rfl
    · rw [ite_eq_right fun x => k (by simpa using x.2)]

theorem linked_exact {now : Bool} {rules : relro.RankRules} (native : Native now rules) (r : Std.U32) (n : Slice Std.U8) (flags : Std.U64)
    (ty : Std.U32) : Gives (fun v => v.val = linked now (bytes n) flags.val r.val) (relro.linked_rank r n flags ty rules) := by
  have shift : ∀ (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64), 1#u64 <<< k = ok ⟨1#64 <<< k.toNat⟩ := fun k h => Straight.shl _ _ h
  have a : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rw [shift _ (by decide)]; rfl
  have w : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rw [shift _ (by decide)]; rfl
  have mask : (2#u64 ||| 1#u64 : Std.U64) = 3#u64 := by decide
  have both : (flags &&& 3#u64 = 3#u64) = (flags.val &&& 3 = 3) := by rw [UScalar.eq_equiv]; simp only [UScalar.val_and]; rfl
  have same : (r = 34#u32) = (r.val = 34) := by rw [UScalar.eq_equiv]; rfl
  have rest : (now && slots.contains (bytes n)) = false ∨ ¬ flags.val &&& 3 = 3 →
      Gives (fun v => v.val = linked now (bytes n) flags.val r.val)
        (if r = 34#u32 then do let b ← relro.foreign_table n rules; if b then ok 37#u32 else relro.stored_bss r n else relro.stored_bss r n) := by
    intro no
    have no' : ¬(flags.val &&& 3 = 3 ∧ (now && slots.contains (bytes n)) = true) := by
      rintro ⟨h,k⟩; rcases no with e|e
      · rw [e] at k; cases k
      · exact e h
    unfold linked
    rw [ite_eq_right no']
    refine .either (fun e => ?_) (fun e => ?_)
    · refine (foreign native n).next fun b is => ?_
      subst is
      refine .either (fun h => ⟨_,rfl,?_⟩) (fun h => ?_)
      · rw [ite_eq_left ⟨same ▸ e,h⟩]; rfl
      · rw [ite_eq_right fun x => h x.2]; exact stored r n
    · rw [ite_eq_right fun x => e (same ▸ x.1)]; exact stored r n
  unfold relro.linked_rank
  simp only [native.gnu,native.now,native.ppc64,native.aarch64,Bool.false_eq_true,↓reduceIte,a,w,lift,bind_ok,mask]
  refine .either (fun h => ?_) (fun h => rest (.inr (both ▸ h)))
  cases now with
  | false => exact rest (.inl rfl)
  | true =>
    simp only [↓reduceIte]
    refine Gives.next (P := fun b => b = slots.contains (bytes n)) ?_ fun b is => ?_
    · change Among slots n _
      rw [slots_eq]
      among
    · subst is
      refine .either (fun k => ⟨_,rfl,?_⟩) (fun k => rest (.inl (by simpa using k)))
      unfold linked; rw [ite_eq_left ⟨both ▸ h,by simpa using k⟩]; rfl

#print axioms linked_exact
end RankLink
