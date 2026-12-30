import MachoLiveRootCases
import PartialLoop

/-! What an object keeps although nothing refers to it (`object_roots`): what the command shows to other images, what the assembler was told to keep, and
the sections that dyld finds by their type. Bald may keep more, so all of this says what is among the roots. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_live_roots
open PartialLoop (bound)
namespace MachoLiveRooted
set_option linter.unusedSimpArgs false
-- Only one of the two modes has an assertion.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Object := bald_macho_input.MachoObject (σ := σ)
abbrev Symbol := bald_macho_types.Nlist64

def external (y : Symbol) : Bool := y.n_type.val &&& 1 != 0
def inside (y : Symbol) : Bool := y.n_type.val &&& 0xe == 0xe
def stab (y : Symbol) : Bool := y.n_type.val &&& 0xe0 != 0
def hidden (y : Symbol) : Bool := y.n_type.val &&& 0x10 != 0
def weak (y : Symbol) : Bool := inside y && y.n_desc.val &&& 0x80 != 0
/-- A weak definition that a linker may hide. -/
def auto (y : Symbol) : Bool := weak y && y.n_desc.val &&& 0x40 != 0
/-- `.no_dead_strip`, or a global with REFERENCED_DYNAMICALLY. -/
def pin (y : Symbol) : Bool := y.n_desc.val &&& 0x20 != 0 || external y && y.n_desc.val &&& 0x10 != 0
/-- Storage that the linker makes, or a number. -/
def common (y : Symbol) : Bool := external y && y.n_type.val &&& 0xe == 0 && y.n_sect.val == 0 && y.n_value.val != 0
def absolute (y : Symbol) : Bool := y.n_type.val &&& 0xe == 2

private theorem ok_injective {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

omit [Foreign σ] [Calls σ] in
private theorem bit {ty : UScalarTy} (a m z : UScalar ty) (h : z.val = 0) : ((a &&& m) != z) = (a.val &&& m.val != 0) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, UScalar.eq_equiv, UScalar.val_and, h]

theorem ext_is (y : Symbol) : bald_macho_types.Nlist64.is_ext y = ok (external y) := by
  unfold bald_macho_types.Nlist64.is_ext bald_macho_types.N_EXT; simp only [lift, bind_ok, bind_tc_ok]; rw [bit _ _ _ rfl]; rfl

theorem stab_is (y : Symbol) : bald_macho_types.Nlist64.is_stab y = ok (stab y) := by
  unfold bald_macho_types.Nlist64.is_stab bald_macho_types.N_STAB; simp only [lift, bind_ok, bind_tc_ok]; rw [bit _ _ _ rfl]; rfl

theorem hidden_is (y : Symbol) : bald_macho_types.Nlist64.is_private_ext y = ok (hidden y) := by
  unfold bald_macho_types.Nlist64.is_private_ext bald_macho_types.N_PEXT; simp only [lift, bind_ok, bind_tc_ok]; rw [bit _ _ _ rfl]; rfl

private theorem kind (y : Symbol) (m : Std.U8) : (y.n_type &&& bald_macho_types.N_TYPE = m) ↔ y.n_type.val &&& 0xe = m.val := by
  unfold bald_macho_types.N_TYPE; rw [UScalar.eq_equiv, UScalar.val_and]; rfl

theorem inside_is (y : Symbol) : bald_macho_types.Nlist64.is_defined_sect y = ok (inside y) := by
  unfold bald_macho_types.Nlist64.is_defined_sect bald_macho_types.Nlist64.n_type_field inside
  simp only [bind_ok]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, kind]
  unfold bald_macho_types.N_SECT; rfl

theorem absolute_is (y : Symbol) : bald_macho_types.Nlist64.is_absolute y = ok (absolute y) := by
  unfold bald_macho_types.Nlist64.is_absolute bald_macho_types.Nlist64.n_type_field absolute
  simp only [bind_ok]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, kind]
  unfold bald_macho_types.N_ABS; rfl

theorem weak_is (y : Symbol) : bald_macho_types.Nlist64.is_weak_def y = ok (weak y) := by
  unfold bald_macho_types.Nlist64.is_weak_def weak bald_macho_types.N_WEAK_DEF
  simp only [inside_is, lift, bind_ok, bind_tc_ok]
  cases inside y with
  | false => rfl
  | true => simp only [ite_true, Bool.true_and]; rw [bit _ _ _ rfl]; rfl

theorem common_is (y : Symbol) : bald_macho_types.Nlist64.is_common y = ok (common y) := by
  unfold bald_macho_types.Nlist64.is_common bald_macho_types.Nlist64.n_type_field common
  simp only [ext_is, bind_ok, bind_tc_ok, kind]
  have zero : bald_macho_types.N_UNDF.val = 0 := by unfold bald_macho_types.N_UNDF; rfl
  rw [zero]
  have sect : (y.n_sect = 0#u8) ↔ y.n_sect.val = 0 := by rw [UScalar.eq_equiv]; rfl
  have value : (y.n_value != 0#u64) = (y.n_value.val != 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, UScalar.eq_equiv]; rfl
  rw [value]
  cases external y <;> by_cases a : y.n_type.val &&& 0xe = 0 <;> by_cases b : y.n_sect.val = 0 <;> simp [a, b, sect]

theorem pin_is (y : Symbol) : pinned y = ok (pin y) := by
  unfold pinned pin bald_macho_types.N_NO_DEAD_STRIP bald_macho_types.REFERENCED_DYNAMICALLY
  simp only [ext_is, lift, bind_ok, bind_tc_ok]
  rw [bit _ _ _ rfl, bit _ _ _ rfl]
  show (if (y.n_desc.val &&& 0x20 != 0) = true then _ else _) = _
  cases (y.n_desc.val &&& 0x20 != 0) <;> cases external y <;> simp <;> rfl

variable {A L : Type} {instA : core.ops.function.Fn A Std.Usize Bool} {instL : core.ops.function.Fn L Std.Usize Bool}

/-- What a function that the object asks says about each row. -/
def Answers {F : Type} (inst : core.ops.function.Fn F Std.Usize Bool) (f : F) (tells : Nat → Bool) : Prop := ∀ k b, inst.call f k = ok b → b = tells k.val

/-- What the command and the symbol say about row `k`: other images can find it. -/
def shown (N : Names A L) (asked : Nat → Bool) (k : Nat) (y : Symbol) : Bool := external y && !hidden y && (N.auto_hidden || !auto y) && asked k

theorem shown_is {N : Names A L} {asked} (answers : Answers instA N.asked asked) {k : Std.Usize} {y : Symbol} {b} (run : exported instA instL y k N = ok b) :
    b = shown N asked k.val y := by
  unfold exported at run
  have two : (y.n_desc &&& bald_macho_types.N_WEAK_REF != 0#u16) = (y.n_desc.val &&& 0x40 != 0) := by
    rw [bit _ _ _ rfl]; unfold bald_macho_types.N_WEAK_REF; rfl
  simp only [ext_is, hidden_is, weak_is, lift, bind_ok, bind_tc_ok, two] at run
  unfold shown auto
  revert run
  cases external y <;> cases hidden y <;> cases N.auto_hidden <;> cases weak y <;> cases (y.n_desc.val &&& 0x40 != 0) <;> simp <;>
    first | exact fun h => h.symm | exact fun h => h | exact fun h => answers _ _ h

/-- The number of a row's name. -/
def Called (names : bald_macho_names.ObjectNames) (called : Nat → Nat → Nat) : Prop := ∀ (o k : Std.Usize) i n,
  bald_macho_ids.InputSymbolId.from_indices_unchecked o k = ok i → bald_macho_names.ObjectNames.get names i = ok n → UScalar.val n = called o.val k.val

abbrev Atom := bald_macho_ids.AtomId
/-- What the table of names has for a name. -/
def entry (N : Names A L) (n : Nat) : Option (Option (Atom × Bool)) := N.definitions.targets.val[n]?

def Is (a : Atom) (o s : Nat) : Prop := UScalar.val a.object = o ∧ UScalar.val a.section = s

/-- Another definition replaces the one in this atom. -/
def Loses (N : Names A L) (n o s : Nat) : Prop := ∃ e, entry N n = some e ∧ ∀ a b, e = some (a, b) → ¬Is a o s

private theorem cut {i : Std.Usize} (lt : i.val < 2^32) : (UScalar.cast .U32 i : Std.U32).val = i.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using lt)

/-- Making an atom of its numbers. -/
theorem atom_exact {o s : Std.Usize} (few : o.val < 2^32 ∧ s.val < 2^32) {a} (run : bald_macho_ids.AtomId.from_indices_unchecked o s = ok a) : Is a o.val s.val := by
  unfold bald_macho_ids.AtomId.from_indices_unchecked at run
  obtain ⟨o1, h1, run⟩ := bound run
  obtain ⟨s1, h2, run⟩ := bound run
  have h1 : o1.val = o.val := by
    simp only [bald_macho_ids.ObjectId.from_usize_unchecked, lift, bind_ok, bind_tc_ok] at h1
    first
      | (rw [← ok_injective h1]; exact cut few.1)
      | (obtain ⟨_, _, h1⟩ := bound h1; rw [← ok_injective h1]; exact cut few.1)
  have h2 : s1.val = s.val := by
    simp only [bald_macho_ids.InputSectionId.from_usize_unchecked, lift, bind_ok, bind_tc_ok] at h2
    first
      | (rw [← ok_injective h2]; exact cut few.2)
      | (obtain ⟨_, _, h2⟩ := bound h2; rw [← ok_injective h2]; exact cut few.2)
  simp only [bald_macho_ids.AtomId.new] at run
  cases ok_injective run
  exact ⟨h1, h2⟩

theorem is_one {a b : Atom} {o s : Nat} (h1 : Is a o s) (h2 : Is b o s) : a = b := by
  cases a; cases b
  simp only [Is] at h1 h2
  congr 1
  · exact (UScalar.eq_equiv _ _).mpr (h1.1.trans h2.1.symm)
  · exact (UScalar.eq_equiv _ _).mpr (h1.2.trans h2.2.symm)

private theorem got_entry {N : Names A L} {n : bald_macho_names.NameId} {i} (hi : bald_macho_names.NameId.index n = ok i) {o}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option (Atom × Bool))) (alloc.vec.Vec.deref N.definitions.targets) i = ok o) :
    o = entry N (UScalar.val n) := by
  simp only [bald_macho_names.NameId.index] at hi
  cases ok_injective hi
  have same : (UScalar.cast .Usize n : Std.Usize).val = UScalar.val n := by simp
  have run := ok_injective run
  rw [← run]
  unfold entry
  rw [← same]
  exact (Slice.getElem?_Usize_eq (alloc.vec.Vec.deref N.definitions.targets) (UScalar.cast .Usize n)).trans (by simp [alloc.vec.Vec.deref])

theorem leads_exact {N : Names A L} {n o} (run : bald_macho_live_definitions.Definitions.leads N.definitions n = ok o) :
    o = ((entry N (UScalar.val n)).join).map (·.1) := by
  unfold bald_macho_live_definitions.Definitions.leads at run
  obtain ⟨i, hi, run⟩ := bound run
  obtain ⟨e, he, run⟩ := bound run
  rw [← got_entry hi he]
  rcases e with _ | _ | ⟨a, b⟩ <;> exact (ok_injective run).symm

theorem is_weak_exact {N : Names A L} {n o} (run : bald_macho_live_definitions.Definitions.is_weak N.definitions n = ok o) :
    o = true ↔ ∃ a, entry N (UScalar.val n) = some (some (a, true)) := by
  unfold bald_macho_live_definitions.Definitions.is_weak at run
  obtain ⟨i, hi, run⟩ := bound run
  obtain ⟨e, he, run⟩ := bound run
  rw [← got_entry hi he]
  rcases e with _ | _ | ⟨a, _ | _⟩ <;> cases ok_injective run <;> simp

theorem loses_exact {N : Names A L} {n a o s b} (is : Is a o s) (run : bald_macho_live_definitions.Definitions.loses N.definitions n a = ok b) :
    b = true ↔ Loses N (UScalar.val n) o s := by
  unfold bald_macho_live_definitions.Definitions.loses at run
  obtain ⟨i, hi, run⟩ := bound run
  obtain ⟨e, he, run⟩ := bound run
  unfold Loses
  rw [← got_entry hi he]
  rcases e with _ | _ | ⟨c, _⟩
  · cases ok_injective run; simp
  · cases ok_injective run; simp
  · have run : core.cmp.PartialEq.ne.trait_default bald_macho_ids.AtomId.Insts.CoreCmpPartialEqAtomId c a = ok b := run
    have : b = true ↔ c ≠ a := by
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bald_macho_ids.AtomId.Insts.CoreCmpPartialEqAtomId.eq,
        bald_macho_ids.ObjectId.Insts.CoreCmpPartialEqObjectId.eq, bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq] at run
      cases c with | mk p q => cases a with | mk p' q' =>
      by_cases h : p = p' <;> simp [h] at run ⊢
      · have : b = !decide (q = q') := by rw [run, Bool.not_not]
        rw [this, Bool.not_eq_true', decide_eq_false_iff_not, UScalar.eq_equiv]
      · exact run
    rw [this]
    constructor
    · intro ne
      refine ⟨_, rfl, ?_⟩
      rintro _ _ ⟨⟩ h
      exact ne (is_one h is)
    · rintro ⟨_, ⟨⟩, h⟩ rfl
      exact h _ _ rfl is

/-! ## The rows of an object -/

/-- Row `k` is a definition in the atom of section `s`. -/
def Here (x : Object (σ := σ)) (k : Nat) (y : Symbol) (s : Nat) : Prop :=
  x.symbols.val[k]? = some y ∧ stab y = false ∧ inside y = true ∧ ∃ t, x.sym_sect.val[k]? = some t ∧ UScalar.val t = s ∧ s < x.sections.val.length

variable (x : Object (σ := σ)) (o : Nat) (N : Names A L) (called : Nat → Nat → Nat) (asked label : Nat → Bool)

/-- It is a weak copy that another file's definition replaces. -/
def Losing (k : Nat) (y : Symbol) (s : Nat) : Prop := Here x k y s ∧ external y = true ∧ weak y = true ∧ Loses N (called o k) o s

/-- It names the atom. -/
def Noted (k : Nat) (y : Symbol) (s : Nat) : Prop := Here x k y s ∧ (external y = true ∨ label k = false)

/-- Only definitions that lose name the atom of section `s`. -/
def Only (s : Nat) : Prop := (∃ k y, Losing x o N called k y s) ∧ ∀ k y, Noted x label k y s → Losing x o N called k y s

def Has (f : Found) (o s : Nat) : Prop := ∃ a ∈ f.atoms.val, Is a o s

/-- What row `k` keeps. -/
structure Row (k : Nat) (f : Found) : Prop where
  own : ∀ y s, Here x k y s → (external y && weak y) = false → (pin y || shown N asked k y) = true → Has f o s
  chosen : ∀ y s, Here x k y s → external y = true → weak y = true →
    shown N asked k y = true ∨ (pin y = true ∧ ∃ a, entry N (called o k) = some (some (a, true))) → ∀ a b, entry N (called o k) = some (some (a, b)) → a ∈ f.atoms.val
  lost : ∀ y s, Losing x o N called k y s → ∃ i ∈ f.lost.val, i.val = k
  called : ∀ y, x.symbols.val[k]? = some y → stab y = false → inside y = false → (common y || absolute y && external y) = true →
    (y.n_desc.val &&& 0x20 != 0 || !hidden y && asked k) = true → (entry N (called o k)).join = none → ∃ n ∈ f.names.val, UScalar.val n = called o k
  storage : ∀ y, x.symbols.val[k]? = some y → stab y = false → inside y = false → common y = true → hidden y = true → f.private_common = true

structure Grows (f g : Found) : Prop where
  atoms : ∀ a ∈ f.atoms.val, a ∈ g.atoms.val
  names : ∀ a ∈ f.names.val, a ∈ g.names.val
  lost : ∀ a ∈ f.lost.val, a ∈ g.lost.val
  storage : f.private_common = true → g.private_common = true

theorem Grows.refl {f : Found} : Grows f f := ⟨fun _ h => h, fun _ h => h, fun _ h => h, id⟩
theorem Grows.trans {f g h : Found} (a : Grows f g) (b : Grows g h) : Grows f h :=
  ⟨fun _ m => b.atoms _ (a.atoms _ m), fun _ m => b.names _ (a.names _ m), fun _ m => b.lost _ (a.lost _ m), fun m => b.storage (a.storage m)⟩

theorem Has.grow {f g : Found} {o s : Nat} (h : Has f o s) (more : Grows f g) : Has g o s := let ⟨a, m, i⟩ := h; ⟨a, more.atoms _ m, i⟩

variable {x o N called asked label}

omit [Calls σ] in
theorem Row.grow {k : Nat} {f g : Found} (r : Row x o N called asked k f) (more : Grows f g) : Row x o N called asked k g where
  own := fun y s h1 h2 h3 => (r.own y s h1 h2 h3).grow more
  chosen := fun y s h1 h2 h3 h4 a b h5 => more.atoms _ (r.chosen y s h1 h2 h3 h4 a b h5)
  lost := fun y s h => let ⟨i, m, e⟩ := r.lost y s h; ⟨i, more.lost _ m, e⟩
  called := fun y h1 h2 h3 h4 h5 h6 => let ⟨n, m, e⟩ := r.called y h1 h2 h3 h4 h5 h6; ⟨n, more.names _ m, e⟩
  storage := fun y h1 h2 h3 h4 h5 => more.storage (r.storage y h1 h2 h3 h4 h5)

abbrev Naming := bald_macho_ids.Naming

/-- What the notes about each atom say after the first `n` rows. -/
def Sorts (x : Object (σ := σ)) (o : Nat) (N : Names A L) (called : Nat → Nat → Nat) (label : Nat → Bool) (n : Nat) (w : List Naming) : Prop := ∀ s v, w[s]? = some v →
  (v = .Unnamed → ∀ k < n, ∀ y, ¬Noted x label k y s) ∧
  (v = .Marked → (∃ k y, Losing x o N called k y s) ∧ ∀ k < n, ∀ y, Noted x label k y s → Losing x o N called k y s)

theorem note_is (v : Naming) (b : Bool) : bald_macho_ids.Naming.note v b = ok (match v, b with | .Unmarked, _ => .Unmarked | _, true => .Marked | _, false => .Unmarked) := by
  cases v <;> cases b <;> simp [bald_macho_ids.Naming.note]

theorem marked_is (v : Naming) : bald_macho_ids.Naming.only_marked v = ok (match v with | .Marked => true | _ => false) := by
  cases v <;> simp [bald_macho_ids.Naming.only_marked, bald_macho_ids.Naming.Insts.CoreCmpPartialEqNaming.eq, Discriminant.read_discriminant,
    bald_macho_ids.Naming.read_discriminant]

omit [Calls σ] in
theorem Here.one {k : Nat} {y y' : Symbol} {s s' : Nat} (a : Here x k y s) (b : Here x k y' s') : y = y' ∧ s = s' := by
  obtain ⟨h1, _, _, t, h2, h3, _⟩ := a
  obtain ⟨g1, _, _, t', g2, g3, _⟩ := b
  cases h1.symm.trans g1
  cases h2.symm.trans g2
  exact ⟨rfl, h3.symm.trans g3⟩

omit [Calls σ] in
/-- A row that names nothing changes no note. -/
theorem Sorts.skip {k : Nat} {w : List Naming} (h : Sorts x o N called label k w) (no : ∀ y s, ¬Noted x label k y s) : Sorts x o N called label (k+1) w := by
  intro s v at_
  have old : ∀ j < k+1, ∀ y, Noted x label j y s → j < k := fun j lt y n => by
    rcases Nat.lt_or_ge j k with a | a
    · exact a
    · obtain rfl : j = k := by omega
      exact absurd n (no _ _)
  exact ⟨fun e j lt y n => (h s v at_).1 e j (old j lt y n) y n, fun e => ⟨((h s v at_).2 e).1, fun j lt y n => ((h s v at_).2 e).2 j (old j lt y n) y n⟩⟩

omit [Calls σ] in
theorem Sorts.note {k : Nat} {w w' : List Naming} (h : Sorts x o N called label k w) {y : Symbol} {s : Nat} (n : Noted x label k y s) {b : Bool}
    (loses : b = true ↔ Losing x o N called k y s) {v v' : Naming} (at_ : w[s]? = some v) (noted : bald_macho_ids.Naming.note v b = ok v') (set : w' = w.set s v') :
    Sorts x o N called label (k+1) w' := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  subst set
  rw [note_is] at noted
  have noted := ok_injective noted
  intro s' u at'
  by_cases same : s = s'
  · subst same
    rw [List.getElem?_set_self lt] at at'
    cases at'
    constructor
    · intro e; subst e; revert noted; cases v <;> cases b <;> simp
    · intro e
      subst e
      have : b = true ∧ v ≠ .Unmarked := by revert noted; cases v <;> cases b <;> simp
      obtain ⟨rfl, ne⟩ := this
      have now := loses.mp rfl
      refine ⟨⟨k, y, now⟩, fun j lt y' n' => ?_⟩
      rcases Nat.lt_or_ge j k with a | a
      · cases v with
        | Unnamed => exact absurd n' ((h s _ at_).1 rfl j a y')
        | Marked => exact ((h s _ at_).2 rfl).2 j a y' n'
        | Unmarked => exact absurd rfl ne
      · obtain rfl : j = k := by omega
        cases (n'.1.one n.1).1
        exact now
  · rw [List.getElem?_set_ne same] at at'
    have old : ∀ j < k+1, ∀ y, Noted x label j y s' → j < k := fun j lt y' n' => by
      rcases Nat.lt_or_ge j k with a | a
      · exact a
      · obtain rfl : j = k := by omega
        exact absurd (n'.1.one n.1).2.symm same
    exact ⟨fun e j lt y n => (h s' u at').1 e j (old j lt y n) y n, fun e => ⟨((h s' u at').2 e).1, fun j lt y n => ((h s' u at').2 e).2 j (old j lt y n) y n⟩⟩

/-! ## The code -/

/-- What the code may assume of its inputs. -/
structure Inputs (instA : core.ops.function.Fn A Std.Usize Bool) (instL : core.ops.function.Fn L Std.Usize Bool) (N : Names A L) (called : Nat → Nat → Nat)
    (asked label : Nat → Bool) : Prop where
  known : Called N.object_names called
  asks : Answers instA N.asked asked
  labels : Answers instL N.label label

theorem weak_exact (fine : Inputs instA instL N called asked label) {at_ k : Std.Usize} {y : Symbol} {a : Atom} {s : Nat} (is : Is a at_.val s) {atoms r}
    (run : bald_macho_live_roots.weak instA instL y a k N atoms = ok r) :
    (r.1 = true ↔ Loses N (called at_.val k.val) at_.val s) ∧ (∀ m ∈ atoms.val, m ∈ r.2.val) ∧
    (shown N asked k.val y = true ∨ (pin y = true ∧ ∃ a, entry N (called at_.val k.val) = some (some (a, true))) →
      ∀ a b, entry N (called at_.val k.val) = some (some (a, b)) → a ∈ r.2.val) := by
  unfold bald_macho_live_roots.weak at run
  simp only [bald_macho_ids.AtomId.impl.object, bald_macho_ids.ObjectId.index, bind_ok, pin_is] at run
  obtain ⟨i, hi, run⟩ := bound run
  obtain ⟨n, hn, run⟩ := bound run
  have num := fine.known _ k i n hi hn
  rw [show (UScalar.cast .Usize a.object : Std.Usize).val = at_.val by rw [← is.1]; simp] at num
  obtain ⟨b, hb, run⟩ := bound run
  have hb := shown_is fine.asks hb
  obtain ⟨atoms1, h1, run⟩ := bound run
  obtain ⟨l, hl, run⟩ := bound run
  cases ok_injective run
  refine ⟨by rw [← num]; exact loses_exact is hl, ?_⟩
  rw [← num]
  -- The chosen definition is pushed.
  have push : ∀ {out}, (do
      let o ← bald_macho_live_definitions.Definitions.leads N.definitions n
      match o with
      | none => ok atoms
      | some chosen => alloc.vec.Vec.push atoms chosen) = ok out →
      (∀ m ∈ atoms.val, m ∈ out.val) ∧ ∀ a b, entry N (UScalar.val n) = some (some (a, b)) → a ∈ out.val := by
    intro out h
    obtain ⟨e, he, h⟩ := bound h
    have he := leads_exact he
    cases e with
    | none =>
      cases ok_injective h
      exact ⟨fun _ m => m, fun a b eq => by simp [eq] at he⟩
    | some c =>
      have h := PartialLoop.pushed _ h
      rw [h]
      refine ⟨fun m mem => List.mem_append_left _ mem, fun a b eq => ?_⟩
      rw [eq] at he
      simp at he
      simp [he]
  split at h1
  · rename_i yes
    obtain ⟨p, q⟩ := push h1
    exact ⟨p, fun _ => q⟩
  · rename_i no
    have no : shown N asked k.val y ≠ true := by rw [← hb]; exact no
    split at h1
    · rename_i pinned_
      obtain ⟨w, hw, h1⟩ := bound h1
      have hw := is_weak_exact hw
      split at h1
      · obtain ⟨p, q⟩ := push h1
        exact ⟨p, fun _ => q⟩
      · rename_i strong
        cases ok_injective h1
        exact ⟨fun _ m => m, fun h => absurd h (by rintro (h | ⟨_, h⟩); exacts [no h, strong (hw.mpr h)])⟩
    · rename_i free
      cases ok_injective h1
      exact ⟨fun _ m => m, fun h => absurd h (by rintro (h | ⟨h, _⟩); exacts [no h, free h])⟩

theorem placeless_exact (fine : Inputs instA instL N called asked label) {at_ k : Std.Usize} {y : Symbol} {taken out}
    (run : placeless instA instL y at_ k N taken = ok out) :
    (∀ m ∈ taken.val, m ∈ out.val) ∧ ((common y || absolute y && external y) = true → (y.n_desc.val &&& 0x20 != 0 || !hidden y && asked k.val) = true →
      (entry N (called at_.val k.val)).join = none → ∃ n ∈ out.val, UScalar.val n = called at_.val k.val) := by
  unfold placeless at run
  have two : (y.n_desc &&& bald_macho_types.N_NO_DEAD_STRIP != 0#u16) = (y.n_desc.val &&& 0x20 != 0) := by
    rw [bit _ _ _ rfl]; unfold bald_macho_types.N_NO_DEAD_STRIP; rfl
  simp only [common_is, absolute_is, ext_is, hidden_is, lift, bind_ok, bind_tc_ok, two] at run
  have take : ∀ {out}, (do
      let i ← bald_macho_ids.InputSymbolId.from_indices_unchecked at_ k
      let n ← bald_macho_names.ObjectNames.get N.object_names i
      let o ← bald_macho_live_definitions.Definitions.leads N.definitions n
      if core.option.Option.is_none o = true then alloc.vec.Vec.push taken n else ok taken) = ok out →
      (∀ m ∈ taken.val, m ∈ out.val) ∧ ((entry N (called at_.val k.val)).join = none → ∃ n ∈ out.val, UScalar.val n = called at_.val k.val) := by
    intro out h
    obtain ⟨i, hi, h⟩ := bound h
    obtain ⟨n, hn, h⟩ := bound h
    obtain ⟨e, he, h⟩ := bound h
    have num := fine.known _ k i n hi hn
    have he := leads_exact he
    rw [num] at he
    cases e with
    | none =>
      have h : alloc.vec.Vec.push taken n = ok out := by simpa [core.option.Option.is_none] using h
      have h := PartialLoop.pushed _ h
      rw [h]
      exact ⟨fun m mem => List.mem_append_left _ mem, fun _ => ⟨n, by simp, num⟩⟩
    | some c =>
      have h : ok taken = ok out := by simpa [core.option.Option.is_none] using h
      cases ok_injective h
      exact ⟨fun _ m => m, fun none => by simp [none] at he⟩
  have skip : ∀ {out}, ok taken = ok out → (∀ m ∈ taken.val, m ∈ out.val) := fun h => by cases ok_injective h; exact fun _ m => m
  have ask : ∀ {out}, (do
      let b ← instA.call N.asked k
      if b = true then do
        let i ← bald_macho_ids.InputSymbolId.from_indices_unchecked at_ k
        let n ← bald_macho_names.ObjectNames.get N.object_names i
        let o ← bald_macho_live_definitions.Definitions.leads N.definitions n
        if core.option.Option.is_none o = true then alloc.vec.Vec.push taken n else ok taken
      else ok taken) = ok out →
      (∀ m ∈ taken.val, m ∈ out.val) ∧ (asked k.val = true → (entry N (called at_.val k.val)).join = none → ∃ n ∈ out.val, UScalar.val n = called at_.val k.val) := by
    intro out h
    obtain ⟨b, hb, h⟩ := bound h
    have hb := fine.asks _ _ hb
    cases b with
    | true => exact ⟨(take h).1, fun _ => (take h).2⟩
    | false => exact ⟨skip h, fun h => by rw [← hb] at h; cases h⟩
  generalize (y.n_desc.val &&& 0x20 != 0) = d at run ⊢
  revert run
  cases common y <;> cases absolute y <;> cases external y <;> cases d <;> cases hidden y <;> intro run <;>
    first
    | exact ⟨skip run, by simp⟩
    | exact ⟨(take run).1, fun _ _ => (take run).2⟩
    | exact ⟨(ask run).1, fun _ h => (ask run).2 (by simpa using h)⟩

omit [Foreign σ] [Calls σ] in
private theorem picked {α : Type} {w : Slice α} {i : Std.Usize} {v} (h : Slice.index_usize w i = ok v) : w.val[i.val]? = some v := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    cases ok_injective h
    exact (Slice.getElem?_Usize_eq _ _).symm.trans e

theorem index_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  exact picked (w := v.slice) h

/-- A note about one atom. -/
private theorem wrote {w w' : Slice Naming} {s : Std.Usize} {b : Bool} (run : (do
      let (n, back) ← Slice.index_mut_usize w s
      let n1 ← bald_macho_ids.Naming.note n b
      ok (back n1)) = ok w') :
    ∃ v v', w.val[s.val]? = some v ∧ bald_macho_ids.Naming.note v b = ok v' ∧ w'.val = w.val.set s.val v' := by
  obtain ⟨⟨v, back⟩, h, run⟩ := bound run
  unfold Slice.index_mut_usize at h
  obtain ⟨u, hu, h⟩ := bound h
  cases ok_injective h
  obtain ⟨v', hv, run⟩ := bound run
  cases ok_injective run
  exact ⟨_, v', picked hu, hv, by simp⟩

/-- A definition that no other one replaces keeps its own atom. -/
private theorem kept (fine : Inputs instA instL N called asked label) {k : Std.Usize} {y : Symbol} {a : Atom} {f f' : Found} {w w' : Slice Naming} (run : (
      if pin y = true then do
        let v ← alloc.vec.Vec.push f.atoms a
        ok ({ f with atoms := v }, w)
      else do
        let b ← exported instA instL y k N
        if b = true then do
          let v ← alloc.vec.Vec.push f.atoms a
          ok ({ f with atoms := v }, w)
        else ok (f, w)) = ok (f', w')) :
    w' = w ∧ Grows f f' ∧ ((pin y || shown N asked k.val y) = true → a ∈ f'.atoms.val) := by
  have push : (do
      let v ← alloc.vec.Vec.push f.atoms a
      ok (({ f with atoms := v } : Found), w)) = ok (f', w') → w' = w ∧ Grows f f' ∧ a ∈ f'.atoms.val := by
    intro h
    obtain ⟨v, hv, h⟩ := bound h
    cases ok_injective h
    have hv := PartialLoop.pushed _ hv
    exact ⟨rfl, ⟨fun m mem => by rw [hv]; exact List.mem_append_left _ mem, fun _ m => m, fun _ m => m, id⟩, by rw [hv]; simp⟩
  split at run
  · obtain ⟨h1, h2, h3⟩ := push run
    exact ⟨h1, h2, fun _ => h3⟩
  · rename_i free
    obtain ⟨b, hb, run⟩ := bound run
    have hb := shown_is fine.asks hb
    split at run
    · obtain ⟨h1, h2, h3⟩ := push run
      exact ⟨h1, h2, fun _ => h3⟩
    · rename_i no
      cases ok_injective run
      exact ⟨rfl, .refl, fun h => by rw [← hb] at h; simp [free, no] at h⟩

omit [Calls σ] in
theorem symbol_exact (fine : Inputs instA instL N called asked label) {at_ k : Std.Usize} (few : at_.val < 2^32) {f f' : Found} {w w' : Slice Naming}
    (run : symbol instA instL x at_ k N f w = ok (f', w')) :
    Grows f f' ∧ Row x at_.val N called asked k.val f' ∧ (Sorts x at_.val N called label k.val w.val → Sorts x at_.val N called label (k.val+1) w'.val) := by
  unfold symbol at run
  obtain ⟨y, hy, run⟩ := bound run
  have hy := index_ok hy
  simp only [stab_is, inside_is, common_is, hidden_is, ext_is, weak_is, pin_is, bind_ok] at run
  -- A row that is no definition here.
  have skip : (∀ s, ¬Here x k.val y s) → (∀ y', x.symbols.val[k.val]? = some y' → stab y' = false → inside y' = false → False) → ok (f, w) = ok (f', w') →
      Grows f f' ∧ Row x at_.val N called asked k.val f' ∧ (Sorts x at_.val N called label k.val w.val → Sorts x at_.val N called label (k.val+1) w'.val) := by
    intro no other h
    cases ok_injective h
    have no : ∀ y' s, ¬Here x k.val y' s := fun y' s h => by cases hy.symm.trans h.1; exact no s h
    exact ⟨.refl, ⟨fun y s h => absurd h (no y s), fun y s h => absurd h (no y s), fun y s h => absurd h.1 (no y s), fun y' h1 h2 h3 => (other y' h1 h2 h3).elim,
      fun y' h1 h2 h3 => (other y' h1 h2 h3).elim⟩, fun h => h.skip fun y s n => no y s n.1⟩
  cases hs : stab y with
  | true =>
    simp only [hs, ite_true] at run
    exact skip (fun s h => by have := h.2.1; rw [hs] at this; cases this) (fun y' h1 h2 _ => by cases hy.symm.trans h1; rw [hs] at h2; cases h2) run
  | false =>
  simp only [hs, Bool.false_eq_true, ite_false] at run
  cases hi : inside y with
  | false =>
    simp only [hi, Bool.false_eq_true, ite_false] at run
    have no : ∀ y' s, ¬Here x k.val y' s := fun y' s h => by cases hy.symm.trans h.1; have := h.2.2.1; rw [hi] at this; cases this
    obtain ⟨b, hb, run⟩ := bound run
    obtain ⟨v, hv, run⟩ := bound run
    cases ok_injective run
    obtain ⟨more, new⟩ := placeless_exact fine hv
    have hb : common y = true → hidden y = true → b = true := by
      intro h1 h2
      rw [h1, h2] at hb
      simpa using hb.symm
    exact ⟨⟨fun _ m => m, more, fun _ m => m, fun h => by simp [h]⟩,
      ⟨fun y s h => absurd h (no y s), fun y s h => absurd h (no y s), fun y s h => absurd h.1 (no y s),
        fun y' h1 _ _ h4 h5 h6 => by cases hy.symm.trans h1; exact new h4 h5 h6,
        fun y' h1 _ _ h4 h5 => by cases hy.symm.trans h1; simp [hb h4 h5]⟩, fun h => h.skip fun y s n => no y s n.1⟩
  | true =>
  simp only [hi, ite_true] at run
  obtain ⟨t, ht, run⟩ := bound run
  have ht := index_ok ht
  simp only [bald_macho_ids.InputSectionId.index, bind_ok] at run
  have cast : (UScalar.cast .Usize t : Std.Usize).val = UScalar.val t := by simp
  have small : UScalar.val t < 2^32 := by have := t.hBounds; simpa using this
  split at run
  · rename_i out
    have out : x.sections.val.length ≤ UScalar.val t := by simpa [UScalar.le_equiv, cast] using out
    refine skip ?_ (fun y' h1 _ h3 => by cases hy.symm.trans h1; rw [hi] at h3; cases h3) run
    rintro s ⟨_, _, _, t', ht', e, lt⟩
    cases ht.symm.trans ht'
    omega
  rename_i within
  have within : UScalar.val t < x.sections.val.length := by simpa [UScalar.le_equiv, cast] using within
  have here : Here x k.val y (UScalar.val t) := ⟨hy, hs, hi, t, ht, rfl, within⟩
  obtain ⟨a, ha, run⟩ := bound run
  have is := atom_exact ⟨few, by rw [cast]; exact small⟩ ha
  rw [cast] at is
  have none : ∀ y', x.symbols.val[k.val]? = some y' → stab y' = false → inside y' = false → False := fun y' h1 _ h3 => by
    cases hy.symm.trans h1; rw [hi] at h3; cases h3
  by_cases both : external y = true ∧ weak y = true
  · obtain ⟨he, hw⟩ := both
    simp only [he, hw, ite_true] at run
    obtain ⟨⟨b, v⟩, hr, run⟩ := bound run
    obtain ⟨h1, h2, h3⟩ := weak_exact fine is hr
    dsimp only at run h1 h2 h3
    have loses : b = true ↔ Losing x at_.val N called k.val y (UScalar.val t) := h1.trans ⟨fun h => ⟨here, he, hw, h⟩, fun h => h.2.2.2⟩
    -- The note, and the list of copies that lose.
    have ⟨w1, hn, more, atoms, lost, end_⟩ : ∃ w1, (do
        let (n, back) ← Slice.index_mut_usize w (UScalar.cast .Usize t)
        let n1 ← bald_macho_ids.Naming.note n b
        ok (back n1)) = ok w1 ∧ Grows f f' ∧ f'.atoms = v ∧ (b = true → k ∈ f'.lost.val) ∧ w' = w1 := by
      obtain ⟨⟨n, back⟩, hb, run⟩ := bound run
      obtain ⟨n1, hn, run⟩ := bound run
      refine ⟨back n1, by simp [hb, hn], ?_⟩
      split at run
      · obtain ⟨l, hl, run⟩ := bound run
        cases ok_injective run
        have hl := PartialLoop.pushed _ hl
        exact ⟨⟨h2, fun _ m => m, fun m mem => by rw [hl]; exact List.mem_append_left _ mem, id⟩, rfl, fun _ => by rw [hl]; simp, rfl⟩
      · rename_i no
        cases ok_injective run
        exact ⟨⟨h2, fun _ m => m, fun _ m => m, id⟩, rfl, fun h => absurd h no, rfl⟩
    subst end_
    obtain ⟨u, u', hu, hu', set⟩ := wrote hn
    rw [cast] at hu set
    refine ⟨more, ⟨?_, ?_, ?_, fun y' h1 h2 h3 => (none y' h1 h2 h3).elim, fun y' h1 h2 h3 => (none y' h1 h2 h3).elim⟩, fun h => h.note ⟨here, .inl he⟩ loses hu hu' set⟩
    · intro y' s h no
      cases (h.one here).1
      simp [he, hw] at no
    · intro y' s h _ _ h4
      cases (h.one here).1
      rw [atoms]
      exact h3 h4
    · intro y' s h
      cases (h.1.one here).1
      cases (h.1.one here).2
      exact ⟨k, lost (loses.mpr h), rfl⟩
  · -- A strong definition, or one of this file alone.
    have run : (do
        let w1 ← (if external y = true then (do
            let (n, back) ← Slice.index_mut_usize w (UScalar.cast .Usize t)
            let n1 ← bald_macho_ids.Naming.note n false
            ok (back n1)) else (do
          let b ← instL.call N.label k
          if b = true then ok w else (do
            let (n, back) ← Slice.index_mut_usize w (UScalar.cast .Usize t)
            let n1 ← bald_macho_ids.Naming.note n false
            ok (back n1))))
        if pin y = true then do
          let v ← alloc.vec.Vec.push f.atoms a
          ok ({ f with atoms := v }, w1)
        else do
          let b ← exported instA instL y k N
          if b = true then do
            let v ← alloc.vec.Vec.push f.atoms a
            ok ({ f with atoms := v }, w1)
          else ok (f, w1)) = ok (f', w') := by
      cases he : external y with
      | true =>
        have hw : weak y = false := by cases h : weak y with | false => rfl | true => exact absurd ⟨he, h⟩ both
        simp only [he, hw, ite_true, Bool.false_eq_true, ite_false] at run ⊢
        exact run
      | false =>
        simp only [he, Bool.false_eq_true, ite_false] at run ⊢
        exact run
    obtain ⟨w1, hn, run⟩ := bound run
    obtain ⟨rfl, more, own⟩ := kept fine run
    have not : ¬Losing x at_.val N called k.val y (UScalar.val t) := fun h => both ⟨h.2.1, h.2.2.1⟩
    have note : (do
          let (n, back) ← Slice.index_mut_usize w (UScalar.cast .Usize t)
          let n1 ← bald_macho_ids.Naming.note n false
          ok (back n1)) = ok w' → (external y = true ∨ label k.val = false) → Sorts x at_.val N called label k.val w.val →
        Sorts x at_.val N called label (k.val+1) w'.val := by
      intro hn noted h
      obtain ⟨u, u', hu, hu', set⟩ := wrote hn
      rw [cast] at hu set
      exact h.note ⟨here, noted⟩ (b := false) ⟨fun h => (by cases h), fun h => absurd h not⟩ hu hu' set
    refine ⟨more, ⟨?_, ?_, ?_, fun y' h1 h2 h3 => (none y' h1 h2 h3).elim, fun y' h1 h2 h3 => (none y' h1 h2 h3).elim⟩, ?_⟩
    · intro y' s h _ why
      cases (h.one here).1
      cases (h.one here).2
      exact ⟨a, own why, is⟩
    · intro y' s h h1 h2
      cases (h.one here).1
      exact absurd ⟨h1, h2⟩ both
    · intro y' s h
      cases (h.1.one here).1
      exact absurd ⟨h.2.1, h.2.2.1⟩ both
    · split at hn
      · rename_i he
        exact note hn (.inl he)
      · rename_i he
        obtain ⟨b, hb, hn⟩ := bound hn
        have hb := fine.labels _ _ hb
        cases b with
        | false => exact note hn (.inr hb.symm)
        | true =>
          cases ok_injective hn
          refine fun h => h.skip fun y' s n => ?_
          cases (n.1.one here).1
          rcases n.2 with h | h
          · exact he h
          · rw [← hb] at h; cases h

omit [Calls σ] in
/-- A losing name of data that has another name as well. -/
theorem lost_exact (fine : Inputs instA instL N called asked label) {at_ k : Std.Usize} (few : at_.val < 2^32) {f f' : Found} {w : Slice Naming}
    (run : bald_macho_live_roots.lost instA instL x at_ k N f w = ok f') :
    Grows f f' ∧ f'.lost = f.lost ∧ ∀ y s, Here x k.val y s → w.val[s]? ≠ some .Marked → (pin y || asked k.val) = true → Has f' at_.val s := by
  unfold bald_macho_live_roots.lost at run
  obtain ⟨t, ht, run⟩ := bound run
  have ht := index_ok ht
  simp only [bald_macho_ids.InputSectionId.index, bind_ok] at run
  have cast : (UScalar.cast .Usize t : Std.Usize).val = UScalar.val t := by simp
  have small : UScalar.val t < 2^32 := by have := t.hBounds; simpa using this
  obtain ⟨v, hv, run⟩ := bound run
  have hv := picked hv
  rw [cast] at hv
  simp only [marked_is, bind_ok] at run
  have same : ∀ {y s}, Here x k.val y s → s = UScalar.val t := by
    rintro y s ⟨_, _, _, t', ht', e, _⟩
    cases ht.symm.trans ht'
    exact e.symm
  have push : (do
      let a ← bald_macho_ids.AtomId.from_indices_unchecked at_ (UScalar.cast .Usize t)
      let v ← alloc.vec.Vec.push f.atoms a
      ok ({ f with atoms := v } : Found)) = ok f' → Grows f f' ∧ f'.lost = f.lost ∧ Has f' at_.val (UScalar.val t) := by
    intro h
    obtain ⟨a, ha, h⟩ := bound h
    have is := atom_exact ⟨few, by rw [cast]; exact small⟩ ha
    rw [cast] at is
    obtain ⟨v, hv, h⟩ := bound h
    cases ok_injective h
    have hv := PartialLoop.pushed _ hv
    exact ⟨⟨fun m mem => by rw [hv]; exact List.mem_append_left _ mem, fun _ m => m, fun _ m => m, id⟩, rfl, a, by rw [hv]; simp, is⟩
  cases v with
  | Marked =>
    cases ok_injective run
    exact ⟨.refl, rfl, fun y s h ne _ => by rw [same h] at ne; exact absurd hv ne⟩
  | _ =>
    obtain ⟨y, hy, run⟩ := bound (show (do
      let n1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) x.symbols k
      let b1 ← pinned n1
      if b1 = true then do
        let a ← bald_macho_ids.AtomId.from_indices_unchecked at_ (UScalar.cast .Usize t)
        let v ← alloc.vec.Vec.push f.atoms a
        ok ({ f with atoms := v } : Found)
      else do
        let b2 ← instA.call N.asked k
        if b2 = true then do
          let a ← bald_macho_ids.AtomId.from_indices_unchecked at_ (UScalar.cast .Usize t)
          let v ← alloc.vec.Vec.push f.atoms a
          ok ({ f with atoms := v } : Found)
        else ok f) = ok f' from run)
    have hy := index_ok hy
    simp only [pin_is, bind_ok] at run
    split at run
    · obtain ⟨h1, h2, h3⟩ := push run
      exact ⟨h1, h2, fun y s h _ _ => by rw [same h]; exact h3⟩
    · rename_i free
      obtain ⟨b, hb, run⟩ := bound run
      have hb := fine.asks _ _ hb
      split at run
      · obtain ⟨h1, h2, h3⟩ := push run
        exact ⟨h1, h2, fun y s h _ _ => by rw [same h]; exact h3⟩
      · rename_i no
        cases ok_injective run
        refine ⟨.refl, rfl, fun y' s h _ why => ?_⟩
        cases hy.symm.trans h.1
        rw [← hb] at why
        simp [free, no] at why

/-- The code always keeps such a section. -/
def Forced (x : Object (σ := σ)) (p : bald_macho_input.MachoSection (σ := σ)) : Prop := ∀ b, is_root x p = ok b → b = true

/-- dyld finds these by their type, or the assembler was told to keep them. -/
theorem forced (p : bald_macho_input.MachoSection (σ := σ)) (h : [9, 10, 13, 21].contains (p.flags.val &&& 255) = true ∨ p.flags.val &&& 0x10000000 ≠ 0) : Forced x p := by
  intro b run
  unfold is_root bald_macho_input.MachoSection.sect_type at run
  have type : (p.flags &&& bald_macho_types.SECTION_TYPE).val = p.flags.val &&& 255 := by rw [UScalar.val_and]; unfold bald_macho_types.SECTION_TYPE; rfl
  have two : (p.flags &&& bald_macho_types.S_ATTR_NO_DEAD_STRIP != 0#u32) = (p.flags.val &&& 0x10000000 != 0) := by
    rw [bit _ _ _ rfl]; unfold bald_macho_types.S_ATTR_NO_DEAD_STRIP; rfl
  simp only [lift, bind_ok, bind_tc_ok, two] at run
  rw [← type] at h
  generalize p.flags &&& bald_macho_types.SECTION_TYPE = v at run h
  rcases h with h | h
  · have : v = 9#u32 ∨ v = 10#u32 ∨ v = 13#u32 ∨ v = 21#u32 := by
      simp only [UScalar.eq_equiv]
      simpa using h
    obtain ⟨c, hc, run⟩ := bound run
    have : c = true := by
      rcases this with rfl | rfl | rfl | rfl <;> exact (ok_injective (show ok true = ok c from hc)).symm
    subst this
    simpa using run.symm
  · obtain ⟨c, _, run⟩ := bound run
    simp only [bne_iff_ne.mpr h, ite_true] at run
    cases c <;> simpa using run.symm

/-- An object that doesn't promise that its sections may be cut keeps the ones that Bald doesn't cut either. -/
theorem whole {p : bald_macho_input.MachoSection (σ := σ)} (old : x.flags.val &&& 0x2000 = 0) (type : [0, 1, 11, 17, 18, 19].contains (p.flags.val &&& 255) = true)
    (code : p.flags.val &&& 0x2000000 = 0) (no : ∀ b, cut_by_structure p = ok b → b = false) : Forced x p := by
  intro b run
  unfold is_root bald_macho_input.MachoSection.sect_type at run
  have two : (x.flags &&& bald_macho_types.MH_SUBSECTIONS_VIA_SYMBOLS) = 0#u32 := by
    rw [UScalar.eq_equiv, UScalar.val_and]; unfold bald_macho_types.MH_SUBSECTIONS_VIA_SYMBOLS; exact old
  have three : ∀ c, whole_without_subsections p = ok c → c = true := by
    intro c h
    unfold whole_without_subsections bald_macho_input.MachoSection.sect_type at h
    have kind : (p.flags &&& bald_macho_types.SECTION_TYPE).val = p.flags.val &&& 255 := by rw [UScalar.val_and]; unfold bald_macho_types.SECTION_TYPE; rfl
    have plain : p.flags &&& bald_macho_types.S_ATTR_DEBUG = 0#u32 := by
      rw [UScalar.eq_equiv, UScalar.val_and]; unfold bald_macho_types.S_ATTR_DEBUG; exact code
    simp only [lift, bind_ok, bind_tc_ok, plain, ite_true] at h
    rw [← kind] at type
    generalize p.flags &&& bald_macho_types.SECTION_TYPE = v at type h
    have : v = 0#u32 ∨ v = 1#u32 ∨ v = 11#u32 ∨ v = 17#u32 ∨ v = 18#u32 ∨ v = 19#u32 := by
      simp only [UScalar.eq_equiv]
      simpa using type
    obtain ⟨d, hd, h⟩ := bound h
    have : d = true := by
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (ok_injective (show ok true = ok d from hd)).symm
    subst this
    simp only [ite_true] at h
    obtain ⟨e, he, h⟩ := bound h
    cases no e he
    simpa using h.symm
  simp only [lift, bind_ok, bind_tc_ok, two, ite_true] at run
  obtain ⟨c, _, run⟩ := bound run
  split at run
  · simpa using run.symm
  split at run
  · simpa using run.symm
  obtain ⟨d, hd, run⟩ := bound run
  cases three d hd
  simpa using run.symm

/-- **What an object keeps although nothing refers to it.** -/
structure Rooted (x : Object (σ := σ)) (o : Nat) (N : Names A L) (called : Nat → Nat → Nat) (asked label : Nat → Bool) (f : Found) : Prop where
  rows : ∀ k, Row x o N called asked k f
  lost : ∀ k y s, Losing x o N called k y s → ¬Only x o N called label s → (pin y || asked k) = true → Has f o s
  sections : ∀ (s : Nat) p, x.sections.val[s]? = some p → Forced x p → ¬Only x o N called label s → Has f o s

theorem next_none {lo hi : Std.Usize} (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (none, ⟨lo, hi⟩) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, h]

theorem next_some {lo hi : Std.Usize} (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val+1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (some lo, ⟨j, hi⟩) := by
  obtain ⟨⟨a, b⟩, run, rfl, v, rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo, hi⟩ h)
  exact ⟨_, v, run⟩

theorem roots_exact (fine : Inputs instA instL N called asked label) {at_ : Std.Usize} (few : at_.val < 2^32 ∧ x.sections.val.length ≤ 2^32) {f : Found}
    (run : object_roots instA instL x at_ N = ok f) : Rooted x at_.val N called asked label f := by
  unfold object_roots at run
  obtain ⟨f0, _, run⟩ := bound run
  obtain ⟨w0, h0, run⟩ := bound run
  have fresh : w0.val = List.replicate x.sections.val.length .Unnamed := by
    obtain ⟨v, e, h, _⟩ := Straight.result (alloc.vec.from_elem_global_spec bald_macho_ids.Naming.Insts.CoreCloneClone .Unnamed (alloc.vec.Vec.len x.sections) rfl)
    rw [e] at h0
    cases ok_injective h0
    simpa using h
  obtain ⟨⟨f1, w1⟩, h1, run⟩ := bound run
  obtain ⟨f2, h2, run⟩ := bound run
  dsimp only at h2 run
  -- The rows.
  have one : (∀ k, Row x at_.val N called asked k f1) ∧ Sorts x at_.val N called label x.symbols.val.length w1.val := by
    unfold object_roots_loop0 at h1
    refine PartialLoop.returns_any
      (inv := fun s : core.ops.range.Range Std.Usize × Found × alloc.vec.Vec Naming => s.1.«end».val = x.symbols.val.length ∧ s.1.start.val ≤ x.symbols.val.length ∧
        (∀ k < s.1.start.val, Row x at_.val N called asked k s.2.1) ∧ Sorts x at_.val N called label s.1.start.val s.2.2.val)
      (post := fun r : Found × alloc.vec.Vec Naming => (∀ k, Row x at_.val N called asked k r.1) ∧ Sorts x at_.val N called label x.symbols.val.length r.2.val) ?_ ?_ h1
    · rintro ⟨it, f, w⟩ r ⟨last, le, rows, sorts⟩ step
      simp only [object_roots_loop0.body] at step
      obtain ⟨⟨next, it'⟩, hn, step⟩ := bound step
      cases it with | mk lo hi =>
      dsimp only at last le rows sorts
      by_cases h : lo.val < hi.val
      · obtain ⟨j, hj, e⟩ := next_some h
        rw [e] at hn
        cases ok_injective hn
        simp only [lift, bind_ok, bind_tc_ok] at step
        obtain ⟨⟨f', w'⟩, row, step⟩ := bound step
        cases ok_injective step
        obtain ⟨more, new, sort⟩ := symbol_exact (x := x) fine few.1 row
        refine ⟨last, by dsimp only; omega, fun k lt => ?_, by dsimp only; rw [hj]; exact sort sorts⟩
        dsimp only at lt ⊢
        rcases Nat.lt_or_ge k lo.val with a | a
        · exact (rows k a).grow more
        · obtain rfl : k = lo.val := by omega
          exact new
      · rw [next_none h] at hn
        cases ok_injective hn
        cases ok_injective step
        obtain eq : lo.val = x.symbols.val.length := by omega
        refine ⟨fun k => ?_, by rw [← eq]; exact sorts⟩
        by_cases lt : k < lo.val
        · exact rows k lt
        · have none : x.symbols.val[k]? = none := List.getElem?_eq_none (by omega)
          have not : ∀ {y}, x.symbols.val[k]? ≠ some y := fun h => by rw [none] at h; cases h
          exact ⟨fun y s h => absurd h.1 not, fun y s h => absurd h.1 not, fun y s h => absurd h.1.1 not, fun y h => absurd h not, fun y h => absurd h not⟩
    · exact ⟨by simp, by simp, fun k lt => by simp at lt, fun s v h => by
        rw [fresh] at h
        have := List.eq_of_mem_replicate (List.mem_of_getElem? h)
        subst this
        exact ⟨fun _ k lt => by simp at lt, fun h => by cases h⟩⟩
  obtain ⟨rows, sorts⟩ := one
  -- Whose names all lose.
  have others : ∀ s < x.sections.val.length, ¬Only x at_.val N called label s → w1.val[s]? ≠ some .Marked := by
    intro s lt no is
    refine no ⟨((sorts s _ is).2 rfl).1, fun k y n => ((sorts s _ is).2 rfl).2 k ?_ y n⟩
    exact (List.getElem?_eq_some_iff.mp n.1.1).1
  -- The copies that lose.
  have two : Grows f1 f2 ∧ ∀ i ∈ f1.lost.val, ∀ y s, Here x i.val y s → w1.val[s]? ≠ some .Marked → (pin y || asked i.val) = true → Has f2 at_.val s := by
    unfold object_roots_loop1 at h2
    refine PartialLoop.returns_any
      (inv := fun s : core.ops.range.Range Std.Usize × Found => s.1.«end».val = f1.lost.val.length ∧ Grows f1 s.2 ∧ s.2.lost = f1.lost ∧
        ∀ (j : Nat) i, j < s.1.start.val → f1.lost.val[j]? = some i → ∀ y t, Here x i.val y t → w1.val[t]? ≠ some .Marked → (pin y || asked i.val) = true → Has s.2 at_.val t)
      (post := fun r : Found => Grows f1 r ∧ ∀ i ∈ f1.lost.val, ∀ y s, Here x i.val y s → w1.val[s]? ≠ some .Marked → (pin y || asked i.val) = true → Has r at_.val s) ?_ ?_ h2
    · rintro ⟨it, g⟩ r ⟨last, more, same, done_⟩ step
      simp only [object_roots_loop1.body] at step
      obtain ⟨⟨next, it'⟩, hn, step⟩ := bound step
      cases it with | mk lo hi =>
      dsimp only at last more same done_
      by_cases h : lo.val < hi.val
      · obtain ⟨j, hj, e⟩ := next_some h
        rw [e] at hn
        cases ok_injective hn
        obtain ⟨i, hi, step⟩ := bound step
        have hi := index_ok hi
        rw [same] at hi
        obtain ⟨g', row, step⟩ := bound step
        cases ok_injective step
        obtain ⟨more', same', new⟩ := lost_exact (x := x) fine few.1 row
        refine ⟨last, more.trans more', same'.trans same, fun n i' lt hi' y t h1 h2 h3 => ?_⟩
        dsimp only at lt ⊢
        rcases Nat.lt_or_ge n lo.val with a | a
        · exact (done_ n i' a hi' y t h1 h2 h3).grow more'
        · obtain rfl : n = lo.val := by omega
          cases hi.symm.trans hi'
          exact new y t h1 (by simpa [alloc.vec.Vec.deref] using h2) h3
      · rw [next_none h] at hn
        cases ok_injective hn
        cases ok_injective step
        refine ⟨more, fun i mem => ?_⟩
        obtain ⟨n, lt, e⟩ := List.getElem_of_mem mem
        exact done_ n i (by omega) (by rw [List.getElem?_eq_getElem lt, e])
    · exact ⟨by simp, .refl, rfl, fun j i lt => by simp at lt⟩
  obtain ⟨more, lost⟩ := two
  -- The sections.
  have three : Grows f2 f ∧ ∀ (s : Nat) p, x.sections.val[s]? = some p → Forced x p → w1.val[s]? ≠ some .Marked → Has f at_.val s := by
    unfold object_roots_loop2 at run
    refine PartialLoop.returns_any
      (inv := fun s : core.ops.range.Range Std.Usize × Found => s.1.«end».val = x.sections.val.length ∧ Grows f2 s.2 ∧
        ∀ (j : Nat) p, j < s.1.start.val → x.sections.val[j]? = some p → Forced x p → w1.val[j]? ≠ some .Marked → Has s.2 at_.val j)
      (post := fun r : Found => Grows f2 r ∧ ∀ (s : Nat) p, x.sections.val[s]? = some p → Forced x p → w1.val[s]? ≠ some .Marked → Has r at_.val s) ?_ ?_ run
    · rintro ⟨it, g⟩ r ⟨last, more, done_⟩ step
      simp only [object_roots_loop2.body] at step
      obtain ⟨⟨next, it'⟩, hn, step⟩ := bound step
      cases it with | mk lo hi =>
      dsimp only at last more done_
      by_cases h : lo.val < hi.val
      · obtain ⟨j, hj, e⟩ := next_some h
        rw [e] at hn
        cases ok_injective hn
        obtain ⟨p, hp, step⟩ := bound step
        have hp := index_ok hp
        obtain ⟨b, hb, step⟩ := bound step
        have hb : is_root x p = ok b := hb
        -- What each way out leaves.
        have stay : ∀ {g'}, Grows g g' → (Forced x p → w1.val[lo.val]? ≠ some .Marked → Has g' at_.val lo.val) →
            hi.val = x.sections.val.length ∧ Grows f2 g' ∧ ∀ (n : Nat) p, n < j.val → x.sections.val[n]? = some p → Forced x p → w1.val[n]? ≠ some .Marked → Has g' at_.val n := by
          intro g' more' new
          refine ⟨last, more.trans more', fun n p' lt hp' h1 h2 => ?_⟩
          rcases Nat.lt_or_ge n lo.val with a | a
          · exact (done_ n p' a hp' h1 h2).grow more'
          · obtain rfl : n = lo.val := by omega
            cases hp.symm.trans hp'
            exact new h1 h2
        split at step
        · obtain ⟨v, hv, step⟩ := bound step
          have hv := index_ok hv
          simp only [marked_is, bind_ok] at step
          cases v with
          | Marked =>
            cases ok_injective step
            exact stay .refl fun _ ne => absurd hv ne
          | _ =>
            obtain ⟨a, ha, step⟩ := bound (show (do
              let a ← bald_macho_ids.AtomId.from_indices_unchecked at_ lo
              let v ← alloc.vec.Vec.push g.atoms a
              ok (cont ((⟨j, hi⟩ : core.ops.range.Range Std.Usize), ({ g with atoms := v } : Found)))) = ok r from step)
            have is := atom_exact ⟨few.1, by omega⟩ ha
            obtain ⟨u, hu, step⟩ := bound step
            cases ok_injective step
            have hu := PartialLoop.pushed _ hu
            exact stay ⟨fun m mem => by rw [hu]; exact List.mem_append_left _ mem, fun _ m => m, fun _ m => m, id⟩ fun _ _ => ⟨a, by rw [hu]; simp, is⟩
        · rename_i no
          cases ok_injective step
          exact stay .refl fun yes => absurd (yes b hb) no
      · rw [next_none h] at hn
        cases ok_injective hn
        cases ok_injective step
        refine ⟨more, fun s p hp => ?_⟩
        have := (List.getElem?_eq_some_iff.mp hp).1
        exact done_ s p (by omega) hp
    · exact ⟨by simp, .refl, fun j p lt => by simp at lt⟩
  obtain ⟨more', sections_⟩ := three
  refine ⟨fun k => (rows k).grow (more.trans more'), fun k y s h no why => ?_, fun s p hp h no => ?_⟩
  · obtain ⟨i, mem, e⟩ := (rows k).lost y s h
    subst e
    obtain ⟨_, _, _, _, _, _, lt⟩ := h.1
    exact (lost i mem y s h.1 (others s lt no) why).grow more'
  · exact sections_ s p hp h (others s (List.getElem?_eq_some_iff.mp hp).1 no)

#print axioms forced
#print axioms whole
#print axioms roots_exact
end MachoLiveRooted
