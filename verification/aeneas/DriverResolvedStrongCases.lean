import DriverResolvedStrong
import DriverResolvedHomeCases

/-! Exercise the GNU b.o provider, the translated symbol loop and GNU
boundary handling separately. These controls do not supply the driver
or table laws for a full instance of Run. -/
namespace DriverResolvedStrong.Cases
open Aeneas Aeneas.Std Result
open DriverBindingOffers.Example
open LinkShared (second)
open SystemLink.Stages (Chosen)
open DriverResolvedHome (labels)
open private instForeignUnit_driverBindingOffersCases us b g from DriverBindingOffersCases
open private inputs shardRows from DriverResolvedHomeCases
attribute [local instance] instForeignUnit_driverBindingOffersCases
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 10000000

theorem readRows : Rows #[SystemExample.b] [second] (fun _ => info) where
  size := rfl
  reads f lt := by
    change f < 1 at lt
    obtain rfl : f = 0 := by omega
    exact ⟨second,"b.o",SystemExample.b,rfl,SystemExample.read_b,rfl,old,rfl⟩
  plain f lt i y row global := by
    change info.symbols[i]? = some y at row
    rw [← Array.getElem?_toList,rows] at row
    match i with
    | 0 => cases row; exact absurd rfl global
    | 1 => cases row; decide
    | i + 2 => simp at row

theorem provider : DriverStrongHome.Strong #[SystemExample.b] "f" 0 1 ∧
    ∀ f j, DriverStrongHome.Strong #[SystemExample.b] "f" f j → f = 0 ∧ j = 1 := by
  refine ⟨⟨by decide,by cbv,by cbv,by cbv,.inl ⟨1,by cbv⟩⟩,?_⟩
  intro f j strong
  have lt : f < 1 := strong.file
  obtain ⟨y,row,bind,_⟩ := readRows.provider strong
  change info.symbols[j]? = some y at row
  rw [← Array.getElem?_toList,rows] at row
  refine ⟨by omega,?_⟩
  match j with
  | 0 => cases row; exact absurd bind (by decide)
  | 1 => rfl
  | j + 2 => simp at row

/-- Changing only the occurrence position cannot preserve uniqueness,
even with identical bytes and labels. -/
example : ¬ (∀ f j, DriverStrongHome.Strong #[SystemExample.b,SystemExample.b] "f" f j →
    f = 0 ∧ j = 1) := by
  intro single
  have h := provider.1
  exact absurd (single 1 1 ⟨by decide,h.row,h.spelling,h.binding,h.defined⟩).1 (by decide)
open bald_resolve_walk
private abbrev State := Option (BindFinish.Walk.Global (σ := Unit))
private def inst : Table (σ := Unit) State :=
  {SymbolStepCases.table with number := fun s _ _ => ok (⟨1#usize,0#u32,false⟩,s)}
private def shows (s : State) (n : Nat) := if n = 0 then s else none

private theorem lawful : Lawful inst (shardRows 0) shows (fun _ _ _ => True) where
  enter _ _ _ _ _ _ _ ran := by simp only [inst,SymbolStepCases.table,ok.injEq] at ran; cases ran; exact ⟨rfl,rfl,trivial⟩
  excludes _ _ _ _ _ ran := by simp only [inst,SymbolStepCases.table,ok.injEq] at ran; cases ran; rfl
  number _ _ _ _ _ _ _ _ ran := by simp only [inst,SymbolStepCases.table,ok.injEq] at ran; cases ran; exact ⟨rfl,by decide,rfl,trivial⟩
  global t _ _ _ _ _ _ _ ran := by
    simp only [inst,SymbolStepCases.table,ok.injEq] at ran; cases ran
    constructor
    · cases t
      · exact .inr ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
      · exact .inl rfl
    · intro g _ _
      refine ⟨trivial,?_⟩
      funext n
      change shows (some g) n = Function.update (shows t) 0 (some g) n
      by_cases h : n = 0 <;> simp [shows,h]

/-- On success, the actual one-file loop must keep symbol one, even
though its single name has number zero. -/
theorem walk {s notes reports out}
    (ran : walk_shard inst SymbolStepCases.reports inputs none s notes reports = ok out) :
    ∃ h, out.1 = some h ∧ h.rank = 3#u8 ∧ h.def = .Section ⟨0#u32,1#u32⟩ := by
  have result := reached (infos := fun _ => info) (read := fun _ => [102])
    lawful (by intro _ _ _ _ _ _ _ _ _ _; trivial) (by intro bad; cases bad)
    (by decide) (by
      intro t f a x back _ _
      change [102] = ((info.symbols[1]?).map (·.name)).getD []
      rw [← Array.getElem?_toList,rows]; rfl) trivial (by intro n; simp [shows]) ran
  obtain ⟨_,steps⟩ := result.steps
  rcases steps 0 with ⟨absent,_⟩ | ⟨h,c,_,hit,holds,walked,_,unique,_⟩
  · exact absurd rfl (absent (0,0) (.head _))
  let v := look (inputs.files.val[0]'(by decide)) none false 0 1
  change Steps _ _ [v] c _ at walked
  have rank := (strongSteps walked).1 ⟨v,.head _,by unfold v; decide +kernel⟩
  obtain ⟨o,mem,_,defn⟩ := (strongSteps walked).2 rank
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨h,hit,?_,holds.1.trans defn⟩
  rcases holds.2 with ⟨eq,_⟩ | ⟨_,_,mark⟩
  · exact UScalar.eq_of_val_eq (eq.trans rank)
  · cases (unique mark).1

private def imageGlobal : bald_output_apply_types.bald_resolve_types.Global (σ := Unit) :=
  {g with «name» := Slice.from [95#u8,101#u8,110#u8,100#u8] (by scalar_tac), «def» := .LinkerDefined}

theorem boundary :
    bald_resolve_assign.Three (CoreLink.letters "_end") ∧
    ¬bald_resolve_assign.Three (CoreLink.letters "_start") ∧
    (homes (labels ["b.o"]) us {b with globals := [imageGlobal]})["_end"]? = some .linker ∧
    ¬ AtSource (CoreLink.letters "_end") 0 1 g.def := by
  have three : bald_resolve_assign.Three (CoreLink.letters "_end") := by unfold bald_resolve_assign.Three; decide +kernel
  refine ⟨three,by unfold bald_resolve_assign.Three; decide +kernel,by cbv,?_⟩
  rintro (⟨_,h⟩ | ⟨no,_⟩)
  · cases h
  · exact no three

theorem checkedHome :
    (report ["b.o"] us b {}).used p = [0] ∧ (report ["b.o"] us b {}).moved p = [] ∧
    (report ["other.o"] us b {}).moved p = [0] := by cbv

private def opts : SystemLink.Options := {fixed := true,entry := some "f"}
private noncomputable def xs : List SystemLink.Input := [.object SystemExample.b]
variable {chosen : SystemLink.Choosing}

theorem soleRow (files : chosen.files = #[SystemExample.b]) : Sole chosen "f" 0 1 := by
  constructor
  · rw [files]; exact provider.1
  · rw [files]; exact provider.2
  · rw [files]
    intro sec h
    change SystemLink.Location.inside 1 = .inside sec at h
    cases h
    exact ⟨by decide +kernel,by simp [SystemExample.b]⟩
  · rw [files]; decide +kernel

/-- Given a successful GNU search retaining b.o, recover the sole
strong row without evaluating an owner equality. -/
theorem owner (search : (SystemLink.request opts).choose xs = .ok chosen)
    (files : chosen.files = #[SystemExample.b]) : chosen.owner "f" = (.regular 0 1,false) := by
  obtain ⟨_,h,_⟩ := SystemLink.Request.choose_chooses search
  have single := soleRow files
  obtain ⟨s,drop,survives⟩ := single.kept search
  have plain : DriverResolvedStrong.Plain chosen.files := by
    rw [files]
    intro f lt j valid bind defined
    change f < 1 at lt
    obtain rfl : f = 0 := by omega
    change j < 2 at valid
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact absurd rfl bind
    · exact ⟨by decide,by cbv,.inl rfl⟩
  exact (choosingOwner h (h.settings.2.trans rfl) plain (by
    simp [SystemLink.Request.base,SystemLink.Request.assigned_none (SystemLink.request opts) rfl])
    single.strong drop survives single.unique).1

#print axioms provider
#print axioms owner
#print axioms walk
#print axioms boundary
#print axioms checkedHome
end DriverResolvedStrong.Cases
