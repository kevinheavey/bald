import ResolveExtractPipeline
import GroupTrack

/-! What `GroupPasses` notes of a name when it reads one symbol: the flags of the name, and whether GNU ld's list of undefined names grows. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_group_passes
open bald_resolve_extract_pipeline.bald_resolve_group_growing
namespace GroupNotes
open GroupTrack (Flag)
deriving instance DecidableEq for Reference
set_option maxRecDepth 100000

/-- What `note_reference` does. -/
def refer (f : Std.U8) (k : Reference) : Bool × Std.U8 :=
  if f &&& DEFINED != 0#u8 then (false, f) else match k with
  | .Strong => if f &&& WEAK_DEFINED != 0#u8 then (false, f) else if f &&& SEEN = 0#u8 then (true, (f ||| SEEN) &&& ~~~WEAK_ONLY)
    else if f &&& WEAK_ONLY != 0#u8 then (true, (f ||| SEEN) &&& ~~~WEAK_ONLY) else (false, f)
  | .Weak => if f &&& WEAK_DEFINED != 0#u8 then (false, f) else if f &&& SEEN = 0#u8 then (false, f ||| (SEEN ||| WEAK_ONLY)) else (false, f)
  | .Common =>
    let g := (f ||| COMMON) &&& ~~~WEAK_DEFINED
    if f &&& WEAK_DEFINED != 0#u8 then (false, (g ||| SEEN) &&& ~~~WEAK_ONLY) else if g &&& SEEN = 0#u8 then (true, (g ||| SEEN) &&& ~~~WEAK_ONLY) else (false, g)

/-- What `note_definition` does. -/
def defineAs (f : Std.U8) (weak : Bool) : Std.U8 :=
  if weak then if f &&& (DEFINED ||| COMMON) = 0#u8 then f ||| WEAK_DEFINED else f else (f ||| DEFINED) &&& ~~~WEAK_DEFINED

theorem defines (f : Std.U8) (weak : Bool) : note_definition f weak = ok (defineAs f weak) := by
  unfold note_definition defineAs
  cases weak
  · simp [lift]
  · simp only [ite_true, lift, bind_ok]; split <;> rfl

theorem refers (f : Std.U8) (k : Reference) : note_reference f k = ok (refer f k) := by
  have eq a b : Reference.Insts.CoreCmpPartialEqReference.eq a b = ok (decide (a = b)) := by cases a <;> cases b <;> simp [Reference.Insts.CoreCmpPartialEqReference.eq, Discriminant.read_discriminant, Reference.read_discriminant]
  have ne a b : core.cmp.PartialEq.ne.trait_default Reference.Insts.CoreCmpPartialEqReference a b = ok (!decide (a = b)) := by simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, eq]
  unfold note_reference refer
  simp only [eq, ne, lift, bind_ok]
  cases k <;> simp only [reduceCtorEq, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;>
    repeat' first
      | rfl
      | split

def has (f b : Std.U8) : Bool := f &&& b != 0#u8

/-- These flags say what is noted of a name. A name with a definition can also be marked as a common one that has had a strong reference:
then nothing more grows the list for it, either. -/
def Fits (f : Std.U8) (a : Flag) : Bool :=
  if a.defined then has f DEFINED || has f WEAK_DEFINED || (has f COMMON && has f SEEN && !has f WEAK_ONLY)
  else !has f DEFINED && !has f WEAK_DEFINED && has f SEEN == a.seen && has f WEAK_ONLY == a.weak

def flag (n : Fin 8) : Flag := ⟨n.val.testBit 0, n.val.testBit 1, n.val.testBit 2⟩
theorem flags {P : Flag → Prop} (h : ∀ n, P (flag n)) (a : Flag) : P a := by
  obtain ⟨x, y, z⟩ := a
  have := h ⟨(if x then 1 else 0) + (if y then 2 else 0) + (if z then 4 else 0), by cases x <;> cases y <;> cases z <;> decide⟩
  cases x <;> cases y <;> cases z <;> exact this

/-- The flags are few enough to try all. -/
theorem all {P : Std.U8 → Flag → Prop} [∀ f n, Decidable (P f (flag n))] (h : ∀ (n : Fin 8) (f : Fin 256), P ⟨BitVec.ofFin f⟩ (flag n)) (f : Std.U8) (a : Flag) : P f a :=
  flags (P := P f) (fun n => h n f.bv.toFin) a

/-- A strong reference is noted as such. -/
theorem strong_fits (f : Std.U8) (a : Flag) : Fits f a = true → (refer f .Strong).1 = a.strong.2 ∧ Fits (refer f .Strong).2 a.strong.1 = true :=
  all (P := fun f a => Fits f a = true → (refer f .Strong).1 = a.strong.2 ∧ Fits (refer f .Strong).2 a.strong.1 = true) (by decide +kernel) f a

theorem weak_fits (f : Std.U8) (a : Flag) : Fits f a = true → (refer f .Weak).1 = false ∧ Fits (refer f .Weak).2 a.ask = true :=
  all (P := fun f a => Fits f a = true → (refer f .Weak).1 = false ∧ Fits (refer f .Weak).2 a.ask = true) (by decide +kernel) f a

/-- A common symbol is noted as a strong reference, or not at all. -/
theorem common_fits (f : Std.U8) (a : Flag) : Fits f a = true → ((refer f .Common).1 = a.strong.2 ∧ Fits (refer f .Common).2 a.strong.1 = true) ∨
    ((refer f .Common).1 = false ∧ Fits (refer f .Common).2 a = true) :=
  all (P := fun f a => Fits f a = true → ((refer f .Common).1 = a.strong.2 ∧ Fits (refer f .Common).2 a.strong.1 = true) ∨
    ((refer f .Common).1 = false ∧ Fits (refer f .Common).2 a = true)) (by decide +kernel) f a

/-- A definition is noted as such, or not at all behind a common symbol. -/
theorem define_fits (f : Std.U8) (weak : Bool) (a : Flag) : Fits f a = true → Fits (defineAs f weak) a.define = true ∨ Fits (defineAs f weak) a = true := by
  cases weak
  · exact all (P := fun f a => Fits f a = true → Fits (defineAs f false) a.define = true ∨ Fits (defineAs f false) a = true) (by decide +kernel) f a
  · exact all (P := fun f a => Fits f a = true → Fits (defineAs f true) a.define = true ∨ Fits (defineAs f true) a = true) (by decide +kernel) f a

/-- Only a name with weak references so far has this flag, unless a definition makes it idle. -/
theorem weak_only (f : Std.U8) (a : Flag) : Fits f a = true → a.defined = false → has f WEAK_ONLY = a.weak :=
  all (P := fun f a => Fits f a = true → a.defined = false → has f WEAK_ONLY = a.weak) (by decide +kernel) f a

theorem fits_none : Fits 0#u8 {} = true := by decide +kernel
theorem fits_seen : Fits SEEN { seen := true } = true := by decide +kernel
#print axioms defines
#print axioms refers
#print axioms strong_fits
#print axioms weak_fits
#print axioms common_fits
#print axioms define_fits
end GroupNotes
