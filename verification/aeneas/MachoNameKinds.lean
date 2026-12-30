import MachoSymbolPlan
import MachoLinkReadObject
import MachoLinkChoice

/-! Which symbols of an object Bald counts as definitions, and what it says of each, are what the claim says of them. -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
open bald_macho_types (Nlist64)
open MachoLink (Claim Symbol Location)
open MachoLink.Read (Row readSymbol symbolLocation)
namespace MachoNameKinds
set_option linter.unusedSimpArgs false

/-- A row of the symbol table, as Bald has it and as the Lean linker reads it. -/
structure Same (y : Nlist64) (r : Row) : Prop where
  type : r.type = y.n_type.val
  desc : r.desc = y.n_desc.val

variable {y : Nlist64} {r : Row}

theorem n_stab_val : bald_macho_types.N_STAB.val = 224 := by unfold bald_macho_types.N_STAB; rfl
theorem n_ext_val : bald_macho_types.N_EXT.val = 1 := by unfold bald_macho_types.N_EXT; rfl
theorem n_type_val : bald_macho_types.N_TYPE.val = 14 := by unfold bald_macho_types.N_TYPE; rfl
theorem n_pext_val : bald_macho_types.N_PEXT.val = 16 := by unfold bald_macho_types.N_PEXT; rfl
theorem n_sect_val : bald_macho_types.N_SECT.val = 14 := by unfold bald_macho_types.N_SECT; rfl
theorem n_abs_val : bald_macho_types.N_ABS.val = 2 := by unfold bald_macho_types.N_ABS; rfl
theorem n_weak_def_val : bald_macho_types.N_WEAK_DEF.val = 128 := by unfold bald_macho_types.N_WEAK_DEF; rfl
theorem n_weak_ref_val : bald_macho_types.N_WEAK_REF.val = 64 := by unfold bald_macho_types.N_WEAK_REF; rfl
theorem referenced_dynamically_val : bald_macho_types.REFERENCED_DYNAMICALLY.val = 16 := by unfold bald_macho_types.REFERENCED_DYNAMICALLY; rfl

theorem strong_val : choose.STRONG.val = 1 := by unfold choose.STRONG; rfl
theorem weak_val : choose.WEAK.val = 2 := by unfold choose.WEAK; rfl
theorem private_val : (choose.WEAK ||| choose.PRIVATE).val = 10 := by unfold choose.WEAK choose.PRIVATE; rfl
theorem visible_val : (choose.WEAK ||| choose.VISIBLE).val = 6 := by unfold choose.WEAK choose.VISIBLE; rfl

theorem masks (v : Std.U8) (m : Std.U8) : ((v &&& m) != 0#u8) = (v.val &&& m.val != 0) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,UScalar.eq_equiv,UScalar.val_and]; rfl

theorem masks16 (v : Std.U16) (m : Std.U16) : ((v &&& m) != 0#u16) = (v.val &&& m.val != 0) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,UScalar.eq_equiv,UScalar.val_and]; rfl

theorem type_is (h : Same y r) (m : Std.U8) : ((y.n_type &&& m) = 0#u8 ↔ r.type &&& m.val = 0) ∧ (y.n_type &&& m).val = r.type &&& m.val :=
  ⟨by rw [UScalar.eq_equiv,UScalar.val_and,h.type]; rfl,by rw [UScalar.val_and,h.type]⟩

theorem sect_is (h : Same y r) : bald_macho_types.Nlist64.is_defined_sect y = ok (r.kind == 0xe) := by
  have : (y.n_type &&& bald_macho_types.N_TYPE = bald_macho_types.N_SECT) ↔ r.kind = 0xe := by
    rw [UScalar.eq_equiv,(type_is h _).2,n_type_val,n_sect_val]; rfl
  simp only [bald_macho_types.Nlist64.is_defined_sect,bald_macho_types.Nlist64.n_type_field,bind_ok,bind_tc_ok,this]
  congr 1

theorem absolute_is (h : Same y r) : bald_macho_types.Nlist64.is_absolute y = ok (r.kind == 2) := by
  have : (y.n_type &&& bald_macho_types.N_TYPE = bald_macho_types.N_ABS) ↔ r.kind = 2 := by
    rw [UScalar.eq_equiv,(type_is h _).2,n_type_val,n_abs_val]; rfl
  simp only [bald_macho_types.Nlist64.is_absolute,bald_macho_types.Nlist64.n_type_field,bind_ok,bind_tc_ok,this]
  congr 1

/-- Whether a symbol is defined in a section, or as a number. -/
def placed (s : Symbol) : Bool := match s.location with | .absolute | .inside _ => true | _ => false

/-- What the Lean linker reads from a row. -/
theorem read_is {sections : Array MachoLink.Section} {s : Symbol} (read : readSymbol r sections = .ok s) :
    s.external = r.external ∧ s.hidden = (r.type &&& 0x10 != 0) ∧ s.desc = r.desc ∧ placed s = (r.kind == 0xe || r.kind == 2) ∧
      (s.location = .absolute ↔ r.kind = 2) := by
  unfold readSymbol at read
  obtain ⟨location,at_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  cases read
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;>
  · unfold symbolLocation at at_
    split at at_
    · rename_i k; split at at_ <;> cases at_ <;> simp [placed,k]
    · rename_i k; cases at_; simp [placed,k]
    · rename_i k; cases at_; simp [placed,k]
    · rename_i k
      split at at_
      · obtain ⟨_,_,at_⟩ := CoreLink.bind_ok.mp at_
        obtain ⟨_,_,at_⟩ := CoreLink.bind_ok.mp at_
        cases at_; simp [placed,k]
      · cases at_
    · cases at_

theorem stab_is (h : Same y r) : bald_macho_types.Nlist64.is_stab y = ok r.stab := by
  simp only [bald_macho_types.Nlist64.is_stab,lift,bind_ok,bind_tc_ok,masks,n_stab_val]; rw [Row.stab,h.type]

theorem defines_plain (h : Same y r) (counts : choose.defines y = ok true) : r.stab = false := by
  unfold choose.defines at counts
  simp only [stab_is h,bind_ok,bind_tc_ok] at counts
  cases s : r.stab with
  | false => rfl
  | true => simp [s] at counts

/-- **Bald counts a symbol as a definition** if it is external and has a place, or is a number. Rows for debuggers are none. -/
theorem defines_is (h : Same y r) {sections : Array MachoLink.Section} {s : Symbol} (read : readSymbol r sections = .ok s) :
    choose.defines y = ok (!r.stab && s.external && placed s) := by
  obtain ⟨external,_,_,place,_⟩ := read_is read
  have stab := stab_is h
  have ext : bald_macho_types.Nlist64.is_ext y = ok r.external := by
    simp only [bald_macho_types.Nlist64.is_ext,lift,bind_ok,bind_tc_ok,masks,n_ext_val]; rw [Row.external,h.type]
  rw [external,place]
  unfold choose.defines
  simp only [stab,ext,sect_is h,absolute_is h,bind_ok,bind_tc_ok]
  cases r.stab <;> cases r.external <;> cases r.kind == 0xe <;> simp

/-- **And says of it what the claim says:** whether it is strong, and whether a weak one is visible. Two things are left out: a weak number, which is strong for Bald and LLD,
and a visible weak symbol whose name begins with `l`, which they hide. No compiler makes these. -/
theorem kind_is (h : Same y r) {sections : Array MachoLink.Section} {s : Symbol} (read : readSymbol r sections = .ok s) (ext : s.external = true) (place : placed s = true)
    {F : Type} {fn : core.ops.function.Fn F Unit Std.U8} {f : F} {letter : Std.U8} (first : fn.call f () = ok letter)
    (number : s.location = .absolute → s.weak = false) (label : letter ≠ 108#u8 ∨ s.desc &&& 0x10 ≠ 0 ∨ s.hidden = true) :
    ∃ k c, choose.kind fn y f = ok k ∧ s.claim = some c ∧ (k.val = 1 ↔ c.rank = 0) ∧ c.rank < 2 ∧ (k.val = 1 ∨ k.val.testBit 0 = false) ∧
      (c.weak = true → (k.val.testBit 2 = true ↔ c.hidden = false)) := by
  obtain ⟨external,hid,desc,place',abs⟩ := read_is read
  have claim : s.claim = some { weak := s.weak, hidden := s.hidden || s.automatic } := by
    unfold Symbol.claim
    rw [ext]
    unfold placed at place
    cases l : s.location <;> simp [l] at place ⊢
  have weak_ : bald_macho_types.Nlist64.is_weak_def y = ok s.weak := by
    unfold bald_macho_types.Nlist64.is_weak_def
    simp only [sect_is h,bind_ok,bind_tc_ok,lift,masks16,n_weak_def_val]
    by_cases k : r.kind = 0xe
    · simp only [k,beq_self_eq_true,ite_true]
      unfold Symbol.weak; rw [desc,h.desc]
    · have : r.kind = 2 := by rw [place] at place'; simpa [k] using place'.symm
      rw [number (abs.mpr this)]; simp [this]
  have private_ : bald_macho_types.Nlist64.is_private_ext y = ok s.hidden := by
    simp only [bald_macho_types.Nlist64.is_private_ext,lift,bind_ok,bind_tc_ok,masks,n_pext_val]; rw [hid,h.type]
  have reference : ((y.n_desc &&& bald_macho_types.N_WEAK_REF) != 0#u16) = s.weakReference := by
    rw [masks16,n_weak_ref_val]; unfold Symbol.weakReference; rw [desc,h.desc]
  have kept : (y.n_desc &&& bald_macho_types.REFERENCED_DYNAMICALLY) = 0#u16 ↔ s.desc &&& 0x10 = 0 := by
    rw [UScalar.eq_equiv,UScalar.val_and,referenced_dynamically_val,desc,h.desc]; rfl
  cases w : s.weak with
  | false =>
    refine ⟨choose.STRONG,_,?_,claim,?_⟩
    · simp only [choose.kind,weak_,w,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rw [w,strong_val]; simp [Claim.rank]
  | true =>
    have one : ∀ k : Std.U8, choose.kind fn y f = ok k → (k = choose.WEAK ||| choose.PRIVATE ∧ s.hidden = true ∨ k = choose.WEAK ∧ (s.hidden || s.automatic) = true ∨
        k = choose.WEAK ||| choose.VISIBLE ∧ (s.hidden || s.automatic) = false) → ∃ k c, choose.kind fn y f = ok k ∧ s.claim = some c ∧ (k.val = 1 ↔ c.rank = 0) ∧ c.rank < 2 ∧
        (k.val = 1 ∨ k.val.testBit 0 = false) ∧ (c.weak = true → (k.val.testBit 2 = true ↔ c.hidden = false)) := by
      intro k run is
      refine ⟨k,_,run,claim,?_⟩
      rw [w]
      rcases is with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
      · rw [e,private_val]; simp [Claim.rank]; decide
      · rw [e,weak_val]; simp [Claim.rank]; decide
      · rw [e,visible_val]; simp [Claim.rank]; decide
    cases p : s.hidden with
    | true => exact one _ (by simp only [choose.kind,weak_,w,private_,p,bind_ok,bind_tc_ok,ite_true]) (.inl ⟨rfl,p⟩)
    | false =>
      have auto : s.automatic = s.weakReference := by unfold Symbol.automatic; rw [w,Bool.true_and]
      cases q : s.weakReference with
      | true => exact one _ (by simp only [choose.kind,weak_,w,private_,p,lift,bind_ok,bind_tc_ok,ite_true,Bool.false_eq_true,ite_false,reference,q]) (.inr (.inl ⟨rfl,by rw [auto,q]; simp⟩))
      | false =>
        refine one (choose.WEAK ||| choose.VISIBLE) ?_ (.inr (.inr ⟨rfl,by rw [auto,q,p]; rfl⟩))
        by_cases l : letter = 108#u8
        · have : ¬ (y.n_desc &&& bald_macho_types.REFERENCED_DYNAMICALLY) = 0#u16 := fun x => by
            rcases label with h | h | h
            · exact h l
            · exact h (kept.mp x)
            · rw [p] at h; cases h
          simp only [choose.kind,weak_,w,private_,p,lift,bind_ok,bind_tc_ok,ite_true,Bool.false_eq_true,ite_false,reference,q,first,l,this]
        · simp only [choose.kind,weak_,w,private_,p,lift,bind_ok,bind_tc_ok,ite_true,Bool.false_eq_true,ite_false,reference,q,first,l]

#print axioms defines_is
#print axioms kind_is
end MachoNameKinds
