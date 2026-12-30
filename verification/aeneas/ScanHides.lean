import ScanLate
import ScanRead

/-! What `DsoShadows::hides` answers by the numbers of the inputs is what the replay says by their places. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Offers Lazy Provides Shelf Place Early Answers)
open LinkResolve.Shadows (readFirst)
namespace ScanLate
open DrainRun
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg : List Object}

theorem read_first_places (s : Seated a us place) (within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length) {g m f : Nat} {x y p : Object}
    (hg : a.file g = some x) (hm : a.file m = some y) (hf : a.file f = some p) :
    ScanReach.ReadFirst (ProviderPick.scan a.base.order) g m f ↔ readFirst (place x) (place p) (place y) := by
  have group {i o} (hi : a.file i = some o) : ScanReach.group (ProviderPick.scan a.base.order) i f = (place p).group (place o) := by
    have u1 := s.unit _ _ _ _ hi hf
    have u2 := s.unit _ _ _ _ hf hi
    have ix := s.index _ _ _ _ hi hf
    unfold ScanReach.group ScanReach.Ahead Place.group
    by_cases same : (place o).unit = (place p).unit
    · have shelf := s.shelf _ _ _ _ hi hf same
      have rank : ScanReach.rankOf (ProviderPick.scan a.base.order) i = ScanReach.rankOf (ProviderPick.scan a.base.order) f := by omega
      simp only [rank,same,true_and,ite_true,shelf]
      unfold Place.Lt at ix
      have : (f ≤ i ∨ (place o).shelf = (place p).shelf) ↔ (place p).shelf ≤ (place o).shelf := by omega
      simp only [this]
    · have rank : ScanReach.rankOf (ProviderPick.scan a.base.order) i ≠ ScanReach.rankOf (ProviderPick.scan a.base.order) f := by omega
      simp only [rank,same,ite_false,u2]
  unfold ScanReach.ReadFirst readFirst
  rw [← ScanReach.less_before _ _ _ _ (within _ _ hg) (within _ _ hm),s.index _ _ _ _ hg hf,s.unit _ _ _ _ hm hf]
  unfold ScanReach.Less LinkResolve.Sooner
  rw [group hg,group hm,s.index _ _ _ _ hg hm]

/-- `DsoShadows::first` for a name: the first named file that has it, unless one comes before all archives with the name. -/
structure First (a : Archives) (start reg : List Object) (place : Object → Place) (k : Nat) (first : Option Std.Usize) : Prop where
  sound : ∀ i, first = some i → ∃ g, a.file i.val = some g ∧ g ∈ reg ∧ g ∉ start ∧ Provides k g
  least : ∀ g ∈ reg, g ∉ start → Provides k g → ∃ i g0, first = some i ∧ a.file i.val = some g0 ∧ (g0 = g ∨ (place g0).Lt (place g))

/-- **The first file of a list that notes the name is `First`**, if the files that note it are the named ones that define it. `dso_shadows` makes its table
from such a list (SeedShadows), and each file notes the names whose first member comes before it (SeedCollect). -/
theorem first_files (s : Seated a us place) (found : ∀ o ∈ reg, o ∉ start → ∃ i, a.file i = some o) {k : Nat} {T : Type} {files : List T} {notes : T → Bool}
    (told : ∀ i f, files[i]? = some f → (notes f = true ↔ ∃ g, a.file i = some g ∧ g ∈ reg ∧ g ∉ start ∧ Provides k g))
    (within : ∀ i o, a.file i = some o → i < files.length) {first : Option Std.Usize} (is : first.map (·.val) = files.findIdx? notes) :
    First a start reg place k first where
  sound i h := by
    rw [h,Option.map_some] at is
    obtain ⟨lt,yes,_⟩ := List.findIdx?_eq_some_iff_getElem.mp is.symm
    exact (told _ _ (List.getElem?_eq_getElem lt)).mp yes
  least g mg out has := by
    obtain ⟨j,hj⟩ := found g mg out
    have lt := within j g hj
    have yes := (told j _ (List.getElem?_eq_getElem lt)).mpr ⟨g,hj,mg,out,has⟩
    cases h : files.findIdx? notes with
    | none =>
      have := List.findIdx?_eq_none_iff.mp h _ (List.getElem_mem lt)
      rw [yes] at this; cases this
    | some i =>
      obtain ⟨li,yes_i,before⟩ := List.findIdx?_eq_some_iff_getElem.mp h
      obtain ⟨g0,h0,_⟩ := (told i _ (List.getElem?_eq_getElem li)).mp yes_i
      rw [h] at is
      obtain ⟨u,rfl,rfl⟩ := Option.map_eq_some_iff.mp is
      refine ⟨u,g0,rfl,h0,?_⟩
      rcases Nat.lt_trichotomy u.val j with less | same | more
      · exact .inr ((s.index _ _ _ _ h0 hj).mp less)
      · rw [same] at h0
        exact .inl (Option.some.inj (h0.symm.trans hj))
      · exact absurd yes (before j more)

/-- **`hides` leaves out the reference of member `j` to `m` exactly if a named file with the name is read first.** -/
theorem hid_exact (s : Seated a us place) (within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length) {d : Demand} (plain : d.upgrade = false) {first : Option Std.Usize}
    (f : First a start reg place d.ref.key first) {j m : Nat} {o : Object} (here : a.file j = some o) (target : a.file m = some (chosen a o d))
    (differ : ∀ g ∈ reg, g ∉ start → (place g).unit = (place o).unit → (place g).shelf ≠ (place o).shelf) :
    Hid a start reg place o d ↔ ∃ i, first = some i ∧ ScanReach.ReadFirst (ProviderPick.scan a.base.order) i.val m j := by
  constructor
  · rintro ⟨g,mg,out,has,before⟩
    obtain ⟨i,g0,e,h0,which⟩ := f.least g mg out ((provides plain).mp has)
    refine ⟨i,e,(read_first_places s within h0 target here).mpr ?_⟩
    rcases which with rfl | lt
    · exact before
    · obtain ⟨g1,h1,m1,o1,_⟩ := f.sound i e
      cases Option.some.inj (h0.symm.trans h1)
      have := LinkResolve.Shadows.first_enough (visit := ⟨0,0,0,0⟩) lt (differ g0 m1 o1) (.inl before)
      refine this.resolve_right fun ⟨_,_,h⟩ => ?_
      simp only [LinkResolve.Due.Lt,Place.time] at h
      omega
  · rintro ⟨i,e,before⟩
    obtain ⟨g,hg,mg,out,has⟩ := f.sound i e
    exact ⟨g,mg,out,(provides plain).mpr has,(read_first_places s within hg target here).mp before⟩
#print axioms first_files
#print axioms hid_exact
end ScanLate
