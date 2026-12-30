import MachoLiveNames
import MachoLiveNameCases
import MachoLinkTwoFiles
import Mathlib.Logic.Equiv.List

/-! The assumptions of `shares_is` and `leads_is` hold for a link of two files, in which an alias leads to the strong one of two definitions. -/
open MachoLink MachoLink.Meaning MachoLink.Bald CoreLink
open MachoLink.TwoFiles (a b second r partsA partsB heldA heldB strong link follow)
open MachoLink.TwoFiles renaming selected → x
open MachoLiveNameCases (vec symbol)
open MachoNameChoice (Def Rows)
open MachoNamesRight (Defines Listed)
open MachoLiveNames
namespace MachoLiveNamesExample

abbrev Object := MachoLiveNamed.Object (σ := Unit)
def objectA : Object := { MachoLiveNameCases.object with sections := vec [MachoLiveNameCases.atom], symbols := vec [symbol 15 128], sym_sect := vec [0#u32] }
def objectB : Object := { MachoLiveNameCases.object with symbols := vec [symbol 15 0, symbol 15 0], sym_sect := vec [0#u32, 1#u32] }

def held (o : Nat) : Held := if o = 0 then heldA else heldB

variable {id : String → Nat} (inj : Function.Injective id)

/-- The three definitions: object, row, name and kind. -/
def defs (id : String → Nat) : List Def := [⟨0,0,id "_f",2⟩, ⟨1,0,id "_g",1⟩, ⟨1,1,id "_f",1⟩]
def at_ (id : String → Nat) (i j : Nat) : Def := ⟨i, j, id (if i = 1 ∧ j = 0 then "_g" else "_f"), if i = 0 then 2 else 1⟩

/-- These are all definitions for others. -/
theorem defines {i j : Nat} {s : MachoLink.Symbol} (h : Defines [a,b,second] i j s) :
    (i = 0 ∧ j = 0 ∧ s = ⟨"_f",.inside 0,0,true,false,0x80⟩) ∨ (i = 1 ∧ j = 0 ∧ s = ⟨"_g",.inside 0,0,true,false,0⟩) ∨ (i = 1 ∧ j = 1 ∧ s = ⟨"_f",.inside 1,4,true,false,0⟩) := by
  obtain ⟨f, hf, hs, _, pl⟩ := h
  match i, j with
  | 0, 0 => cases hf; cases hs; exact .inl ⟨rfl, rfl, rfl⟩
  | 0, j+1 => cases hf; cases hs
  | 1, 0 => cases hf; cases hs; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  | 1, 1 => cases hf; cases hs; exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  | 1, j+2 => cases hf; cases hs
  | 2, 0 => cases hf; cases hs; cases pl
  | 2, j+1 => cases hf; cases hs
  | i+3, _ => cases hf

theorem listed : Listed x [a,b,second] (·) id (defs id) (at_ id) where
  into i j s d _ := by
    rcases defines d with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simp [defs, at_], rfl, by simp [at_, Def.strong, MachoLink.Symbol.weak], rfl⟩
    · exact ⟨by simp [defs, at_], rfl, by simp [at_, Def.strong, MachoLink.Symbol.weak], rfl⟩
    · exact ⟨by simp [defs, at_], rfl, by simp [at_, Def.strong, MachoLink.Symbol.weak], rfl⟩
  onto d mem := by
    simp only [defs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨0, 0, _, ⟨a, rfl, rfl, rfl, rfl⟩, rfl, by simp [at_]⟩
    · exact ⟨1, 0, _, ⟨b, rfl, rfl, rfl, rfl⟩, rfl, by simp [at_]⟩
    · exact ⟨1, 1, _, ⟨b, rfl, rfl, rfl, rfl⟩, rfl, by simp [at_]⟩
  order i j s i' j' s' d d' _ _ lt := by
    rcases defines d with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> rcases defines d' with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      first | (exact absurd lt (by decide)) | (simp [at_, Def.place])

theorem rows : Rows (defs id) where
  small d mem := by
    simp only [defs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp
  apart d mem e mem' := by
    simp only [defs, List.mem_cons, List.not_mem_nil, or_false] at mem mem'
    rcases mem with rfl | rfl | rfl <;> rcases mem' with rfl | rfl | rfl <;> simp

theorem stands : Stands x [a,b,second] (·) id (at_ id) [objectA, objectB] held fun o k => id (if o = 1 ∧ k = 0 then "_g" else "_f") where
  means i o p hp ob := by
    match i with
    | 0 => cases hp; cases ob; exact ⟨⟨_,MachoLink.TwoFiles.meansA,.refl _⟩,_,rfl⟩
    | 1 => cases hp; cases ob; exact ⟨⟨_,MachoLink.TwoFiles.meansB,.refl _⟩,_,rfl⟩
    | i+2 => simp [x] at ob
  rows o y hy k := by
    match o, k with
    | 0, 0 => cases hy; exact ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun r z hr hz => by cases hr; cases hz; exact ⟨rfl, rfl, rfl⟩⟩
    | 0, k+1 => cases hy; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun r z hr => by cases hr⟩
    | 1, 0 => cases hy; exact ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun r z hr hz => by cases hr; cases hz; exact ⟨rfl, rfl, rfl⟩⟩
    | 1, 1 => cases hy; exact ⟨⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun r z hr hz => by cases hr; cases hz; exact ⟨rfl, rfl, rfl⟩⟩
    | 1, k+2 => cases hy; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun r z hr => by cases hr⟩
    | o+2, _ => cases hy
  homes o y hy k z hz _ _ := by
    match o, k with
    | 0, 0 => cases hy; exact ⟨_, rfl, by decide⟩
    | 0, k+1 => cases hy; cases hz
    | 1, 0 => cases hy; exact ⟨_, rfl, by decide⟩
    | 1, 1 => cases hy; exact ⟨_, rfl, by decide⟩
    | 1, k+2 => cases hy; cases hz
    | o+2, _ => cases hy
  others o y hy := by
    match o with
    | 0 => exact .inl ⟨0, a, rfl, rfl⟩
    | 1 => exact .inl ⟨1, b, rfl, rfl⟩
    | o+2 => cases hy
  places i j s o d ob := by
    rcases defines d with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> cases ob <;> exact ⟨rfl, rfl⟩

/-! ## The names of the walk -/

abbrev called (id : String → Nat) (o k : Nat) : Nat := id (if o = 1 ∧ k = 0 then "_g" else "_f")
abbrev Offered (id : String → Nat) (n v : Nat) : Prop := ∃ (o : Nat) (y : Object), [objectA, objectB][o]? = some y ∧ ∃ a, MachoLiveNamed.Offers (called id) y o (n,v,a)

theorem shares : Shares x [a,b,second] (·) (defs id) (at_ id) (Offered id) := shares_is listed stands

/-- The positions of the weak `_f`, `_g` and the strong `_f`. -/
theorem keys : (at_ id 0 0).key = 2^63 ∧ (at_ id 1 0).key = 2^32 ∧ (at_ id 1 1).key = 2^32+1 := by
  simp [at_, Def.key, Def.place, Def.strong, MachoNameChoice.key]

theorem offered (n v : Nat) : Offered id n v ↔ (n = id "_f" ∧ v = 2^63) ∨ (n = id "_g" ∧ v = 2^32) ∨ (n = id "_f" ∧ v = 2^32+1) := by
  have sh := shares (id := id)
  obtain ⟨k0, k1, k2⟩ := keys (id := id)
  constructor
  · intro h
    obtain ⟨d, mem, rfl, rfl⟩ := sh.onto n v h
    obtain ⟨i, j, s, def_, _, rfl⟩ := listed.onto d mem
    rcases defines def_ with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact .inl ⟨rfl, k0⟩
    · exact .inr (.inl ⟨rfl, k1⟩)
    · exact .inr (.inr ⟨rfl, k2⟩)
  · have there : ∀ {i j s k}, Defines [a,b,second] i j s → s.location = .inside k → i < 2 → Offered id (at_ id i j).named (at_ id i j).key := by
      intro i j s k def_ loc lt
      have ob : x.object i = some i := by simp [x]; omega
      exact sh.into i j s k i def_ loc ob (listed.into i j s def_ (by simp [ob])).1
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [← k0]; exact there (i := 0) (j := 0) ⟨a, rfl, rfl, rfl, rfl⟩ rfl (by decide)
    · rw [← k1]; exact there (i := 1) (j := 0) ⟨b, rfl, rfl, rfl, rfl⟩ rfl (by decide)
    · rw [← k2]; exact there (i := 1) (j := 1) ⟨b, rfl, rfl, rfl, rfl⟩ rfl (by decide)

/-- What the threads leave. -/
def table (id : String → Nat) (n : Nat) : Nat := if n = id "_f" then 2^32+1 else if n = id "_g" then 2^32 else 2^64-1

include inj in
theorem least : Table (Offered id) (table id) := by
  intro n
  have ne : id "_g" ≠ id "_f" := fun e => absurd (inj e) (by decide)
  by_cases f : n = id "_f"
  · subst f
    refine .inr ⟨(offered _ _).mpr (.inr (.inr ⟨rfl, by simp [table]⟩)), fun v h => ?_⟩
    rcases (offered _ _).mp h with ⟨_, rfl⟩ | ⟨e, _⟩ | ⟨_, rfl⟩
    · simp [table]
    · exact absurd e.symm ne
    · simp [table]
  by_cases g : n = id "_g"
  · subst g
    refine .inr ⟨(offered _ _).mpr (.inr (.inl ⟨rfl, by simp [table, ne]⟩)), fun v h => ?_⟩
    rcases (offered _ _).mp h with ⟨e, _⟩ | ⟨_, rfl⟩ | ⟨e, _⟩
    · exact absurd e ne
    · simp [table, ne]
    · exact absurd e ne
  · refine .inl ⟨by simp [table, f, g], fun v h => ?_⟩
    rcases (offered _ _).mp h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact f e
    · exact g e
    · exact f e

/-- The atoms before aliases and after them. -/
def start (id : String → Nat) (n : Nat) : Option (Nat × Nat) := if n = id "_f" then some (1,1) else if n = id "_g" then some (1,0) else none
def now (id : String → Nat) (n : Nat) : Option (Nat × Nat) := if n = id "_h" then some (1,1) else start id n

theorem lists : MachoAliasNames.Lists id r [(id "_f", id "_h")] := by
  intro t y
  simp only [List.mem_singleton, Prod.mk.injEq, MachoLink.TwoFiles.aliased]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨"_f", "_h", rfl, rfl, rfl⟩
  · rintro ⟨real, alias_, h, rfl, rfl⟩
    split at h
    · rename_i e; cases h; exact ⟨rfl, by rw [e]⟩
    · cases h

include inj in
theorem settled : MachoAliasChains.Settled [(id "_f", id "_h")] (start id) (now id) fun _ => [] where
  same p mem := by rw [List.mem_singleton.mp mem]; simp [now, start]
  waits n i := by
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro y h
    match i with
    | 0 => cases h; simp [now, start]
    | i+1 => cases h
  others n h := by unfold now; rw [ite_eq_right (fun e => h _ List.mem_cons_self e.symm)]
  leads n m h := by
    have ne : id "_h" ≠ id "_f" := fun e => absurd (inj e) (by decide)
    have ne' : id "_h" ≠ id "_g" := fun e => absurd (inj e) (by decide)
    unfold now at h
    split at h
    · rename_i e; subst e; cases h
      exact .through List.mem_cons_self (.here (fun p mem => by rw [List.mem_singleton.mp mem]; exact ne) (by simp [start]))
    · rename_i e
      exact .here (fun p mem => by rw [List.mem_singleton.mp mem]; exact fun h => e h.symm) h

/-- The walk, in which only `_h` is used. -/
def w (id : String → Nat) : Walked where
  parts o := if o = 0 then some partsA else if o = 1 then some partsB else none
  literals _ _ _ := False
  live o n := o = 1 ∧ n = 1
  uses n := n = "_h"
  leads n := now id (id n)

theorem parts_are {o : Nat} {q : Parts} (h : (w id).parts o = some q) : o = 0 ∧ q = partsA ∨ o = 1 ∧ q = partsB := by
  match o with
  | 0 => cases h; exact .inl ⟨rfl, rfl⟩
  | 1 => cases h; exact .inr ⟨rfl, rfl⟩
  | o+2 => cases h

include inj in
/-- **All that `shares_is` and `leads_is` assume holds here**, and `_h` leads to the strong `_f`: atom 1 of object 1, which has it. -/
theorem found : ∃ m, (w id).leads "_h" = some (1,m) ∧ ∀ g q s ps, r.files[1]? = some g → (w id).parts 1 = some q → g.sections[1]? = some s → q.pieces[1]? = some ps → Holds ps (4-s.address) m := by
  have ne : id "_g" ≠ id "_f" := fun e => absurd (inj e) (by decide)
  obtain ⟨k0, k1, k2⟩ := keys (id := id)
  refine leads_is (l := link) (MachoLink.TwoFiles.from_ true) inj rows listed MachoLink.TwoFiles.own ?_ shares (least inj) MachoLink.TwoFiles.exact_ MachoLink.TwoFiles.follows lists ?_ (settled inj)
    (fun _ => rfl) ?_ ?_ ?_ ?_ "_h" 1 1 4 1 (.inl rfl) (MachoLink.TwoFiles.home_f (.inr rfl)) rfl
  · intro i j s i' j' s' d d' same some_
    rcases defines d' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  · intro p mem
    rw [List.mem_singleton.mp mem]
    have h1 : id "_h" ≠ id "_f" := fun e => absurd (inj e) (by decide)
    have h2 : id "_h" ≠ id "_g" := fun e => absurd (inj e) (by decide)
    simp [start, h1, h2]
  · intro n _ d mem e
    obtain ⟨i, j, s, def_, _, rfl⟩ := listed.onto d mem
    have cases_ : table id (id n) = 2^32+1 ∧ start id (id n) = some (1,1) ∨ table id (id n) = 2^32 ∧ start id (id n) = some (1,0) ∨ table id (id n) = 2^64-1 := by
      unfold table start
      split
      · exact .inl ⟨rfl, rfl⟩
      · split
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr rfl)
    rw [e] at cases_
    rcases defines def_ with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [k0] at cases_; simp at cases_
    · rw [k1] at cases_; simp at cases_; exact ⟨partsB, 0, rfl, rfl, cases_⟩
    · rw [k2] at cases_; simp at cases_; exact ⟨partsB, 1, rfl, rfl, cases_⟩
  · intro i j s d _ q hq
    rcases defines d with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> cases hq <;> rfl
  · intro f o g ob hg
    match f with
    | 0 => cases ob; cases hg; exact ⟨_, rfl, MachoLink.TwoFiles.readsA⟩
    | 1 => cases ob; cases hg; exact ⟨_, rfl, MachoLink.TwoFiles.readsB⟩
    | f+2 => simp [x] at ob
  · intro _ o m _ _ q hq k ps hps u v mem
    rcases parts_are hq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨_, rfl⟩ := MachoLink.TwoFiles.one hps
      cases List.mem_singleton.mp mem; exact .inl (by decide)
    · rcases MachoLink.TwoFiles.two hps with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (cases List.mem_singleton.mp mem; exact .inl (by decide))

/-- There are such numbers. -/
theorem holds : ∃ id : String → Nat, ∃ m, (w id).leads "_h" = some (1,m) ∧ m = 1 := by
  have : Countable Char := Function.Injective.countable (f := Char.toNat) fun _ _ h => Char.ext (UInt32.toNat_inj.mp h)
  have : Countable String := Function.Injective.countable (f := String.toList) fun _ _ => String.toList_inj.mp
  obtain ⟨id, inj⟩ := Countable.exists_injective_nat String
  obtain ⟨m, h, there⟩ := found inj
  obtain ⟨u, v, mem, _⟩ := there b partsB _ _ rfl rfl rfl rfl
  cases List.mem_singleton.mp mem
  exact ⟨id, 1, h, rfl⟩

#print axioms holds
end MachoLiveNamesExample
