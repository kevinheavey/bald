import MachoCutBuild
import MachoCutProtect
import MachoCutNumber

/-! The piece of each symbol. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input ParseRun ControlFlow
open MachoInput (recordOf sectionOf)
open MachoLink.Bald (Around)
open bald_macho_types (Nlist64)
open bald_macho_ids (InputSectionId)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A symbol of a section goes to the piece that has its address. -/
def Placed (symbols : List Nlist64) (old : List MachoSection) (pieces : List (alloc.vec.Vec Cell)) (i : Nat) (p p' : InputSectionId) : Prop :=
  ∀ y, symbols[i]? = some y → y.n_type.val &&& 0xe0 = 0 → y.n_type.val &&& 0xe = 0xe → ∀ v (s : MachoSection), pieces[UScalar.val p]? = some v → old[UScalar.val p]? = some s →
    Around (v.val.map cell) (y.n_value.val-s.addr.val) (UScalar.val p')

theorem stab_ok {y : Nlist64} {b} (h : y.is_stab = ok b) : b = true ↔ y.n_type.val &&& 0xe0 ≠ 0 := by
  unfold Nlist64.is_stab at h
  peel h with i e
  cases same e
  rw [← same h,bne_iff_ne]
  have v : (y.n_type &&& bald_macho_types.N_STAB).val = y.n_type.val &&& 0xe0 := by
    rw [UScalar.val_and]; unfold bald_macho_types.N_STAB; rfl
  rw [← v]
  exact ⟨fun no e => no (UScalar.eq_of_val_eq e),fun no e => no (by rw [e]; rfl)⟩

theorem defined_ok {y : Nlist64} {b} (h : y.is_defined_sect = ok b) : b = true ↔ y.n_type.val &&& 0xe = 0xe := by
  unfold Nlist64.is_defined_sect at h
  peel h with i e
  unfold Nlist64.n_type_field at e
  have e := same e
  have v : i.val = y.n_type.val &&& 0xe := by
    rw [← e,UScalar.val_and]; unfold bald_macho_types.N_TYPE; rfl
  have n : bald_macho_types.N_SECT.val = 0xe := by unfold bald_macho_types.N_SECT; rfl
  rw [← same h,decide_eq_true_iff,← v,← n]
  exact ⟨fun e => by rw [e],fun e => UScalar.eq_of_val_eq e⟩

theorem place_ok {symbols : Slice Nlist64} {old : List MachoSection} {sections : Slice MachoSection} {pieces : Slice (alloc.vec.Vec Cell)} (sound : Sound old pieces.val)
    (base : ∀ (k : Nat) (s : MachoSection) v x, old[k]? = some s → pieces.val[k]? = some v → v.val.head? = some x → ∃ m, sections.val[x.2.2.val]? = some m ∧ m.addr.val = s.addr.val + x.1.val)
    {near near' : Slice Std.Usize} {places places' : Slice InputSectionId} (long : places.val.length = symbols.val.length) (h : place_symbols symbols sections pieces near places = ok (near',places')) :
    Every (Placed symbols.val old pieces.val) places.val places'.val := by
  unfold place_symbols at h
  peel h with it0 start_
  cases same start_
  two h with it1 into start_
  cases same start_
  two h with near1 im all
  cases same h
  unfold place_symbols_loop at all
  refine loop_ok (Inv := fun x => ∃ k, x.1 = ⟨symbols,k⟩ ∧ Walked (Placed symbols.val old pieces.val) places k x.2.2.2 x.2.1) (left := fun x => symbols.val.length - x.1.i)
    (Post := fun x => Every (Placed symbols.val old pieces.val) places.val x.2.slice.val) ?goes ?stops _ _ ⟨0,rfl,.start _ _⟩ all
  case stops =>
    rintro ⟨it,back,near,im⟩ ⟨near',im'⟩ ⟨k,rfl,walked⟩ run
    try dsimp only at walked run ⊢
    unfold place_symbols_loop.body at run
    two run with o it1 step
    rcases take_ok step with ⟨rfl,past⟩ | ⟨y,rfl,hy,rfl⟩
    · cases same run
      exact walked.done (by rw [long]; exact past)
    · try dsimp only at run
      three run with o1 it3 put_ step1
      rcases walked.next step1 with ⟨rfl,_,all⟩ | ⟨p,rfl,hp,_,more⟩
      · cases same run; exact all
      · exfalso
        try dsimp only at run
        peel run with b e1
        rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
        · cases same run
        peel run with b1 e2
        rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
        · peel run with si e3
          peel run with o2 e4
          cases o2 with
          | none => cases same run
          | some v =>
            try dsimp only at run
            peel run with o3 e5
            cases o3 with
            | none => cases same run
            | some x =>
              obtain ⟨a,b,c⟩ := x
              try dsimp only at run
              peel run with ms e6
              peel run with bs e7
              peel run with off e8
              two run with n1 back1 e9
              two run with q1 q2 e10
              peel run with p1 e11
              cases same run
        · cases same run
  case goes =>
    rintro ⟨it,back,near,im⟩ ⟨it',back',near',im'⟩ ⟨k,rfl,walked⟩ run
    try dsimp only at walked run ⊢
    unfold place_symbols_loop.body at run
    two run with o it1 step
    rcases take_ok step with ⟨rfl,_⟩ | ⟨y,rfl,hy,rfl⟩
    · cases same run
    have hy : symbols.val[k]? = some y := hy
    have lt := (List.getElem?_eq_some_iff.mp hy).1
    have left_ : symbols.val.length - (k+1) < symbols.val.length - k := by omega
    try dsimp only at run
    three run with o1 it3 put_ step1
    rcases walked.next step1 with ⟨rfl,_,_⟩ | ⟨p,rfl,hp,_,more⟩
    · cases same run
    try dsimp only at run
    peel run with b e1
    have stab := stab_ok e1
    rcases tested run with ⟨yes,run⟩ | ⟨_,run⟩
    · cases same run
      exact ⟨⟨k+1,rfl,more p fun z hz no => by rw [hy] at hz; cases hz; exact absurd no (stab.mp yes)⟩,left_⟩
    peel run with b1 e2
    have defined := defined_ok e2
    rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
    case inr =>
      cases same run
      exact ⟨⟨k+1,rfl,more p fun z hz _ yes => by rw [hy] at hz; cases hz; exact absurd (defined.mpr yes) no⟩,left_⟩
    peel run with si e3
    have si_ : si.val = UScalar.val p := by
      unfold InputSectionId.index at e3
      rw [← same e3]; exact widened p
    peel run with o2 e4
    have e4 := got e4
    rw [si_] at e4
    cases o2 with
    | none =>
      cases same run
      exact ⟨⟨k+1,rfl,more p fun z _ _ _ v s hv _ => by rw [e4] at hv; cases hv⟩,left_⟩
    | some v =>
      try dsimp only at run
      have full := sound.full v (List.mem_of_getElem? e4)
      peel run with o3 e5
      have e5 : v.val.head? = o3 := by
        rw [deref_is] at e5
        exact same e5
      cases o3 with
      | none => exact absurd (List.head?_eq_none_iff.mp e5) full
      | some x =>
        obtain ⟨a,b,c⟩ := x
        try dsimp only at run
        peel run with ms e6
        have e6 := entry e6
        peel run with bs e7
        peel run with off e8
        two run with n1 back1 e9
        two run with q1 q2 e10
        rw [deref_is] at e10
        peel run with p1 e11
        cases same run
        refine ⟨⟨k+1,rfl,more p1 fun z hz _ _ w s hw hs => ?_⟩,left_⟩
        rw [hy] at hz; cases hz
        rw [e4] at hw; cases hw
        obtain ⟨m,hm,address⟩ := base _ s v _ hs e4 e5
        dsimp only at hm address
        rw [e6] at hm; cases hm
        have bs_ : bs.val = s.addr.val := by
          rw [less64 (by first | exact .inl e7 | exact .inr e7) (by omega)]; omega
        have around := piece_at_ok (sound.follow _ s v hs e4) e10 full
        have p1_ : UScalar.val p1 = q1.val := by
          have tiny : q1.val < 2^32 := by
            obtain ⟨q,m,rfl⟩ := around_in around
            have := sound.small v (List.mem_of_getElem? e4) q m
            omega
          have narrow_ : (UScalar.cast .U32 q1 : Std.U32).val = q1.val := by
            rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt tiny
          unfold InputSectionId.from_usize_unchecked at e11
          first
          | (peel e11 with i1 c2
             cases same e11
             rw [← same c2]; exact narrow_)
          | (peel e11 with lim c1
             peel e11 with u fits
             peel e11 with i1 c2
             cases same e11
             rw [← same c2]; exact narrow_)
        rw [p1_]
        have off_ : off.val = y.n_value.val - s.addr.val := by rw [← same e8,less_at_most,bs_]
        rw [← off_]
        exact around

#print axioms place_ok

end MachoCut
