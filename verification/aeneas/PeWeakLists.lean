import PeWeakKept

/-! The aliases of all files, one after another: those that are left out, and what names keep in the end. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open PartialLoop (bound)
namespace PeWeakRust
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Code := std.collections.hash.map.HashMap (alloc.vec.Vec Std.U8) Bool

/-- An import record of code has this name. -/
def Coded (code : Code) (n : Bytes) : Prop := ∃ e ∈ code.entries, e.1.deref = n

theorem coded_get {code : Code} {n : Bytes} {o} (h : std.collections.hash.map.HashMap.get
    (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8 alloc.alloc.Global) (Slice.Insts.CoreCmpEq core.cmp.EqU8) code n = ok o) : o.isSome = true ↔ Coded code n := by
  rw [std.collections.hash.map.HashMap.get.spec _ _ code n (fun v => v.deref) (fun _ _ => rfl) (fun _ => compares _ _)] at h
  cases ok_injective h
  rw [Option.isSome_map,List.find?_isSome]
  exact ⟨fun ⟨e,m,w⟩ => ⟨e,m,(of_decide_eq_true w).symm⟩,fun ⟨e,m,w⟩ => ⟨e,m,decide_eq_true w.symm⟩⟩

/-- What comes after `__imp_` in a name. -/
def based (n : Bytes) : Result (Option Bytes) := core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 6#usize) core.cmp.PartialEqU8 n
  (Array.make 6#usize [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8])

/-- The alias is an anti-dependency from an import slot to its own function. -/
def is_own_slot (objects : Objects (σ := σ)) (a : Alias) : Result Bool :=
  if a.search = anti then do
    let o ← based a.name
    let b ← core.option.PartialEqOption.eq (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) o (some a.fallback)
    if b then do
      let t ← target objects a
      ok (decide (t.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL))
    else ok false
  else ok false

/-- **An alias that is left out:** an import record defines its name, or, for LINK, it is a slot's own function. -/
def Skips (objects : Objects (σ := σ)) (msvc : Bool) (code : Code) (a : Alias) : Prop :=
  msvc = true ∧ is_own_slot objects a = ok true ∨ Coded code a.name ∨
    msvc = true ∧ a.search = anti ∧ ∃ base, based a.name = ok (some base) ∧ Coded code base

/-- The table of import records is the right one, if it was made before. -/
def Ready (s : Selection) (imports : Slice bald_coff_archive.ShortImport) (code : Code) : Prop :=
  code_imports imports = ok code ∧ (s.imports = none ∨ s.imports = some code)

theorem code_ok {s : Selection} {imports} {code c : Code} (ready : Ready s imports code) (h : core.cell.once.OnceCell.get_or_init
    Selection.is_imported.closure.Insts.CoreOpsFunctionFnOnceTupleHashMapVecU8BoolFxBuildHasherGlobal s.imports imports = ok c) : c = code := by
  unfold core.cell.once.OnceCell.get_or_init at h
  rcases ready.2 with e | e <;> rw [e] at h
  · exact ok_injective (h.symm.trans ready.1)
  · exact (ok_injective h).symm

/-- **`is_imported`** -/
theorem imported_ok {objects : Objects (σ := σ)} {s : Selection} {a : Alias} {imports} {code : Code} {b} (gnu : s.gnu_ld = false) (ready : Ready s imports code)
    (h : Selection.is_imported s objects a imports = ok b) :
    b = true ↔ Coded code a.name ∨ s.msvc = true ∧ a.search = anti ∧ ∃ base, based a.name = ok (some base) ∧ Coded code base := by
  unfold Selection.is_imported at h
  obtain ⟨c,made,h⟩ := bound h
  cases code_ok ready made
  obtain ⟨o,get,h⟩ := bound h
  have get := coded_get get
  cases o with
  | some direct =>
    have h : (if s.gnu_ld = true then _ else ok true) = ok b := h
    rw [ite_eq_right (by rw [gnu]; exact Bool.false_ne_true)] at h
    cases ok_injective h
    simp [get.mp rfl]
  | none =>
    have no : ¬Coded code a.name := fun w => by have := get.mpr w; simp at this
    have h : (if s.msvc = true then _ else ok false) = ok b := h
    by_cases m : s.msvc = true
    · rw [ite_eq_left m] at h
      split at h
      · rename_i z
        obtain ⟨o1,strip,h⟩ := bound h
        cases o1 with
        | none =>
          have := ok_injective h
          subst this
          simp only [Bool.false_eq_true,false_iff]
          rintro (w | ⟨_,_,base,w,_⟩)
          · exact no w
          · cases ok_injective (strip.symm.trans w)
        | some base =>
          unfold core.option.Option.is_some_and at h
          have h : std.collections.hash.map.HashMap.contains_key (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8 alloc.alloc.Global)
            (Slice.Insts.CoreCmpEq core.cmp.EqU8) code base = ok b := h
          obtain ⟨o2,found,h⟩ := bound h
          have found := coded_get found
          have := ok_injective h
          rw [← this,found]
          refine ⟨fun w => .inr ⟨m,z,base,strip,w⟩,?_⟩
          rintro (w | ⟨_,_,base',w,c⟩)
          · exact (no w).elim
          · cases ok_injective (strip.symm.trans w); exact c
      · rename_i z
        have := ok_injective h
        simp [← this,no,show ¬a.search = anti from z]
    · rw [ite_eq_right m] at h
      have := ok_injective h
      simp [← this,no,m]

/-- **`insert_imported`** leaves out what the import records define, and inserts all others. -/
theorem insert_imported_ok {order : Bool} {objects : Objects (σ := σ)} {s s' : Selection} {a : Alias} {prefer : Bool} {imports} {code : Code} (gnu : s.gnu_ld = false) (ready : Ready s imports code)
    (h : Selection.insert_imported order s objects a prefer (some imports) = ok s') :
    Skips objects s.msvc code a ∧ s' = s ∨ ¬Skips objects s.msvc code a ∧ Selection.insert order s objects a prefer = ok s' := by
  -- What is the same for all linkers.
  have rest : ∀ {b : Bool}, Selection.is_imported s objects a imports = ok b → (if b = true then ok s else Selection.insert order s objects a prefer) = ok s' →
      ¬(s.msvc = true ∧ is_own_slot objects a = ok true) →
      Skips objects s.msvc code a ∧ s' = s ∨ ¬Skips objects s.msvc code a ∧ Selection.insert order s objects a prefer = ok s' := fun {b} asked run own => by
    have is := imported_ok gnu ready asked
    cases b with
    | true => exact .inl ⟨.inr (is.mp rfl),(ok_injective run).symm⟩
    | false => exact .inr ⟨fun w => w.elim own fun w => by have := is.mpr w; simp at this,run⟩
  have no : ¬s.gnu_ld = true := by rw [gnu]; exact Bool.false_ne_true
  unfold Selection.insert_imported at h
  by_cases m : s.msvc = true
  · rw [ite_eq_left m] at h
    -- Whether it is a slot, or what comes then.
    by_cases e : a.search = anti
    · rw [ite_eq_left e] at h
      obtain ⟨o,strip,h⟩ := bound h
      obtain ⟨b,same_,h⟩ := bound h
      cases b with
      | true =>
        rw [ite_eq_left rfl] at h
        obtain ⟨co,h1,h⟩ := bound h
        obtain ⟨i,h2,h⟩ := bound h
        obtain ⟨t,h3,h⟩ := bound h
        have slot : is_own_slot objects a = ok (decide (t.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL)) := by
          unfold is_own_slot
          rw [ite_eq_left e,show based a.name = ok o from strip]
          have at_ : target objects a = ok t := by simp [target,h1,h2,h3]
          simp only [bind_ok,same_,ite_true,at_]
        by_cases x : t.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL
        · rw [ite_eq_left x] at h
          exact .inl ⟨.inl ⟨m,by rw [slot]; simp [x]⟩,(ok_injective h).symm⟩
        · rw [ite_eq_right x,ite_eq_right no] at h
          obtain ⟨_,all,h⟩ := bound h
          cases ok_injective all
          obtain ⟨b,asked,h⟩ := bound h
          exact rest asked h fun w => by rw [slot] at w; simp [x] at w
      | false =>
        rw [ite_eq_right Bool.false_ne_true,ite_eq_right no] at h
        obtain ⟨_,all,h⟩ := bound h
        cases ok_injective all
        obtain ⟨b,asked,h⟩ := bound h
        have slot : is_own_slot objects a = ok false := by
          unfold is_own_slot
          rw [ite_eq_left e,show based a.name = ok o from strip]
          simp only [bind_ok,same_,Bool.false_eq_true,ite_false]
        exact rest asked h fun w => by rw [slot] at w; cases ok_injective w.2
    · rw [ite_eq_right e,ite_eq_right no] at h
      obtain ⟨_,all,h⟩ := bound h
      cases ok_injective all
      obtain ⟨b,asked,h⟩ := bound h
      exact rest asked h fun w => by unfold is_own_slot at w; rw [ite_eq_right e] at w; cases ok_injective w.2
  · rw [ite_eq_right m,ite_eq_right no] at h
    obtain ⟨_,all,h⟩ := bound h
    cases ok_injective all
    obtain ⟨b,asked,h⟩ := bound h
    exact rest asked h fun w => m w.1

#print axioms insert_imported_ok

end PeWeakRust
