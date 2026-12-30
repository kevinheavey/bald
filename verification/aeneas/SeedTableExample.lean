import SeedTable
import SeedExample

/-! The object of `SeedExample` as input 0, before the archive: its strong definition of `a` is in the table before the scan. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Place Lazy Shelf Provides)
namespace SeedExample
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open DrainRun
open SeedTable

def maker : Object := ⟨[],[⟨1,0,0,1,0,0,none⟩],[],some 0,[],[],[],[⟨1,false⟩],{}⟩
/-- Input 0 is the object, and input 2 the member that defines `a`. -/
def given : Archives where
  base := table
  file i := if i = 0 then some maker else if i = 2 then some giver else none
  member i := if i = 2 then some giver else none
  entry k := if k = 1 then some first_ else none
def shelves : List (List Shelf) := [[⟨true,[maker]⟩,⟨false,[giver]⟩]]
def stand (o : Object) : Place := if o = maker then ⟨0,0,0⟩ else ⟨0,1,0⟩

theorem maker_giver : maker ≠ giver := by decide
theorem file_is {i : Nat} {p : Object} (h : given.file i = some p) : (i = 0 ∧ p = maker) ∨ (i = 2 ∧ p = giver) := by
  unfold given at h
  dsimp only at h
  split at h
  · exact .inl ⟨‹_›,(Option.some.inj h).symm⟩
  · split at h
    · exact .inr ⟨‹_›,(Option.some.inj h).symm⟩
    · cases h
theorem member_is {i : Nat} {p : Object} (h : given.member i = some p) : i = 2 ∧ p = giver := by
  unfold given at h
  dsimp only at h
  split at h
  · exact ⟨‹_›,(Option.some.inj h).symm⟩
  · cases h
theorem entry_is {k : Nat} {e} (h : given.entry k = some e) : k = 1 ∧ e = first_ := by
  unfold given at h
  dsimp only at h
  split at h
  · exact ⟨‹_›,(Option.some.inj h).symm⟩
  · cases h
theorem gives_is (k i : Nat) : Gives given k i ↔ k = 1 ∧ i = 2 := by
  constructor
  · rintro ⟨p,hp,x,hx,rfl⟩
    obtain ⟨rfl,rfl⟩ := member_is hp
    cases List.mem_singleton.mp hx
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨giver,rfl,_,List.mem_singleton.mpr rfl,rfl⟩
theorem lazy_is (o : Object) : Lazy shelves o ↔ o = giver := by
  simp [LinkResolve.Lazy,shelves]

theorem seats : Seated given shelves stand where
  members o := by
    rw [lazy_is]
    exact ⟨fun h => ⟨2,by rw [h]; rfl⟩,fun ⟨i,h⟩ => (member_is h).2⟩
  unit i j p q hp hq := by
    rcases file_is hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases file_is hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  shelf i j p q hp hq _ := by
    rcases file_is hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases file_is hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  index i j p q hp hq := by
    rcases file_is hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases file_is hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [stand,maker_giver.symm,Place.Lt]
  within i j p q hp hq _ := by
    rcases file_is hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases file_is hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem kept : ProviderPick.stored table first_ = some ⟨mem 3#u32,some (mem 3#u32)⟩ := by simp [ProviderPick.stored,ProviderPick.label,first_,table,vec]
theorem number_two : ProviderPick.number (mem 3#u32) = 2 := by decide
theorem table_built : Built given table where
  plain := rfl
  versions := rfl
  ready := ⟨rfl,rfl,by decide⟩
  within i o h := by rcases file_is h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  sub i o h := by obtain ⟨rfl,rfl⟩ := member_is h; rfl
  missing k h i g := by obtain ⟨rfl,_⟩ := (gives_is k i).mp g; cases h
  listed k e h := by
    obtain ⟨rfl,rfl⟩ := entry_is h
    refine ⟨by decide,_,kept,?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨⟨(gives_is _ _).mpr ⟨rfl,by decide⟩,fun j _ _ g => ?_⟩,fun i h => ?_⟩
    · have two := ((gives_is _ _).mp g).2
      have := number_two
      dsimp only at *
      omega
    · rw [((gives_is _ _).mp h.1).2]; decide
  least k e one h has i g := by
    obtain ⟨rfl,rfl⟩ := entry_is h
    cases Option.some.inj (kept.symm.trans has)
    rw [((gives_is _ _).mp g).2]; decide
  twins k e _ _ i j hi hj _ := by rw [((gives_is _ _).mp hi).2,((gives_is _ _).mp hj).2]
  order := rfl
  shared _ _ _ := Iff.rfl
  steady _ _ _ _ _ _ := rfl

/-- The table before the scan is the one that the replay asks for. -/
theorem table_named : ScanAsks.Named given [] [maker] shelves stand (toldOf [] [maker] shelves stand) :=
  named_exact (fun _ h => by cases h) fun g mg y z => by
    cases List.mem_singleton.mp mg
    rw [(lazy_is y).mp z]
    decide

theorem finds_given : SeedNames.Finds given table () (fun _ => 1) both := by
  intro j n h c read
  obtain ⟨rfl,rfl,rfl⟩ := reads_a read
  refine ⟨fun no => by rw [may_] at no; simp at no,fun o found => ?_⟩
  have := looked_run.symm.trans found
  have h : o = some looked := by simpa using this.symm
  exact h

/-- The object defines `a` alone, as a strong definition. -/
theorem defines_a (k : Nat) (d : bald_resolve_lazy_table.Definition) : (∃ n, SeedNames.DefinesAs both () n d ∧ (fun _ => 1) n = k) ↔ ∃ x ∈ maker.defs, x.key = k ∧ SeedNeeds.level x = strong d := by
  constructor
  · rintro ⟨_,⟨j,s,m,h,c,_,here,defined,_,rfl,rfl⟩,rfl⟩
    refine ⟨_,List.mem_singleton.mpr rfl,rfl,?_⟩
    have lt : j.val < 3 := (List.getElem?_eq_some_iff.mp here).1
    have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases this with h | h | h <;> rw [h] at here <;> cases Option.some.inj here
    · exact absurd rfl defined
    · exact absurd rfl defined
    · rfl
  · rintro ⟨x,mx,rfl,strong_⟩
    cases List.mem_singleton.mp mx
    have three : strong d = 3 := strong_.symm.trans (by decide)
    have : d = .Real := by cases d <;> simp [strong] at three ⊢
    subst this
    exact ⟨_,⟨2#usize,_,_,_,_,by decide,rfl,by decide,defined_run,rfl,rfl⟩,rfl⟩

open Classical in
/-- **What the object puts into the table is there**: for `a`, the strongest of the definitions that the table should have before the scan is the strongest of its rows. -/
theorem in_table : ∃ rows : List SeedNames.Row, seed2.definitions.val = rows.map (·.2.2) ∧
    SeedNeeds.strongest (toldOf [] [maker] shelves stand) 1 = ((rows.filter fun r => decide (r.1 = first_)).map fun r => strong r.2.1).foldr max 0 := by
  obtain ⟨rows,is,_,raises⟩ := object_raises (start := []) (us := shelves) (place := stand) known rfl finds_given (fun k l e hk hl => (entry_is hk).1.trans (entry_is hl).1.symm) (by decide)
    (collected_at seed2_run) (g := maker) rfl (by simp) seats table_built (fun k e one h has => by
      obtain ⟨rfl,rfl⟩ := entry_is h
      cases Option.some.inj (kept.symm.trans has)
      exact (gives_is _ _).mpr ⟨rfl,number_two⟩) (fun k e h => by obtain ⟨rfl,rfl⟩ := entry_is h; exact ⟨pair,by simp [ProviderPick.label,first_,table,vec]⟩) defines_a
  have all := told_strongest (reg := [maker]) (files := [(maker,rows)]) rfl (fun f mf => by cases List.mem_singleton.mp mf; exact raises) (k := 1) (e := first_) rfl
  exact ⟨rows,is,by simpa using all⟩

#print axioms table_named
#print axioms in_table
end SeedExample
