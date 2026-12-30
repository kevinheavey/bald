import MachoLiveRootExample
import MachoLiveStarted

/-! A walk over the object of `MachoLiveRootExample`, for which the assumptions of `started` hold. -/
open MachoLink MachoLink.Bald Aeneas.Std Aeneas.Std.Result
open bald_macho_live_roots
open MachoLiveRootCases (tells part types calls)
open MachoLiveRootExample (object names first second bits runs numbers answers)
open MachoLiveRooted (entry Is)
namespace MachoLiveStartedExample

/-- `_a` is the weak definition, and `_b` the local one at the same place. -/
def row (called : String) (type desc : Nat) : MachoLink.Read.Row := ⟨called,type,1,desc,0,none⟩
def parts : Parts where
  held := { arch := .arm64, atoms := true, sections := [{ (default : Section) with «name» := "__data", segment := "__DATA" }, { (default : Section) with «name» := "__init", segment := "__DATA", flags := 9 }],
            records := [[],[]], rows := [row "_a" 15 0x80, row "_b" 14 0] }
  pieces := [[(0,64,0)],[(0,64,1)]]
  home := [0,0]
def number (s : String) : Nat := if s = "_a" then 0 else if s = "_b" then 1 else 2
def wishes : Wishes := ⟨fun s => s == "_a",false,fun _ _ => false⟩

/-- Other images can find `_a`, which means a definition in object 5. -/
def walked (live : Nat → Nat → Prop) : Walked where
  parts o := if o = 0 then some parts else none
  literals _ _ _ := False
  live := live
  uses _ := False
  leads s := if s = "_a" then some (5,7) else none

theorem home {live o r n y} (h : (walked live).Home o r n y) : o = 0 ∧ n = 0 ∧ (r = 0 ∧ y = row "_a" 15 0x80 ∨ r = 1 ∧ y = row "_b" 14 0) := by
  obtain ⟨q,hq,hy,_,_,hn,_⟩ := h
  have zero : o = 0 := by
    apply Classical.byContradiction
    intro no
    simp [walked,no] at hq
  subst zero
  cases hq
  match r with
  | 0 => cases hy; cases hn; exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  | 1 => cases hy; cases hn; exact ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩
  | r+2 => cases hy

theorem entries {n : Nat} : entry names n = (if n = 0 then some (some (⟨5#u32,7#u32⟩,true)) else if n = 1 then some none else none) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rfl

theorem stands {live : Nat → Nat → Prop} {called : Nat → Nat → Nat} (zero : called 0 0 = 0) (one : called 0 1 = 1) :
    MachoLiveStarted.Stands (walked live) wishes [object] names number called (fun _ k => [0].contains k) (fun _ _ => false) where
  some_ o q h := by
    have zero : o = 0 := by
      apply Classical.byContradiction
      intro no
      simp [walked,no] at h
    subst zero
    exact ⟨object,rfl⟩
  rows o q x h hx r y hy := by
    have zero' : o = 0 := by
      match o with
      | 0 => rfl
      | o+1 => simp at hx
    subst zero'
    cases h; cases hx
    match r with
    | 0 => cases hy; exact ⟨first,rfl,rfl,rfl,zero,rfl⟩
    | 1 => cases hy; exact ⟨second,rfl,rfl,rfl,one,rfl⟩
    | r+2 => cases hy
  others o q x h hx r z hz := by
    have zero' : o = 0 := by
      match o with
      | 0 => rfl
      | o+1 => simp at hx
    subst zero'
    cases h; cases hx
    match r with
    | 0 => exact ⟨_,rfl⟩
    | 1 => exact ⟨_,rfl⟩
    | r+2 => cases hz
  homes o q x h hx r n := by
    have zero' : o = 0 := by
      match o with
      | 0 => rfl
      | o+1 => simp at hx
    subst zero'
    cases h; cases hx
    match r with
    | 0 => exact ⟨fun e => by cases e; exact ⟨0#u32,rfl,rfl⟩,fun ⟨t,ht,e⟩ => by cases ht; rw [← e]; rfl⟩
    | 1 => exact ⟨fun e => by cases e; exact ⟨0#u32,rfl,rfl⟩,fun ⟨t,ht,e⟩ => by cases ht; rw [← e]; rfl⟩
    | r+2 => exact ⟨fun e => (by cases e),fun ⟨t,ht,_⟩ => (by cases ht)⟩
  sections o q x h hx := by
    have zero' : o = 0 := by
      match o with
      | 0 => rfl
      | o+1 => simp at hx
    subst zero'
    cases h; cases hx
    refine ⟨rfl,fun n s p hs hp => ?_⟩
    match n with
    | 0 => cases hs; cases hp; exact ⟨by decide,fun _ b h => by have h : ok false = ok b := h; simpa using h.symm⟩
    | 1 => cases hs; cases hp; exact ⟨by decide,fun _ b h => by have h : ok false = ok b := h; simpa using h.symm⟩
    | n+2 => cases hs
  cut o q x h hx := by
    have zero' : o = 0 := by
      match o with
      | 0 => rfl
      | o+1 => simp at hx
    subst zero'
    cases h; cases hx
    decide
  labels _ _ := rfl
  auto := rfl
  known o r n y h := by
    rcases (home h).2.2 with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  leads s z := by
    show (if s = "_a" then some (5,7) else none) = some z ↔ _
    rw [entries]
    unfold number
    by_cases a : s = "_a"
    · simp only [a,ite_true]
      constructor
      · rintro ⟨⟩; exact ⟨_,_,rfl,rfl,rfl⟩
      · rintro ⟨c,b,e,h1,h2⟩
        cases e
        exact congrArg some (Prod.ext h1 h2)
    · by_cases b : s = "_b" <;> simp [a,b]
  weak o r n y h weak to_ c b e := by
    obtain ⟨rfl,rfl,_⟩ := home h
    exfalso
    have to_ : (if y.«name» = "_a" then some (5,7) else none) = some (0,0) := to_
    split at to_
    · exact absurd to_ (by decide)
    · cases to_

/-- **All that `started` assumes holds for this walk**, if what the object keeps is live. So the chosen definition is, and both atoms here are. -/
theorem holds : ∃ live : Nat → Nat → Prop, (walked live).Rooted wishes ∧ live 5 7 ∧ live 0 0 ∧ live 0 1 := by
  obtain ⟨f,called,run,zero,one,rooted⟩ := MachoLiveRootExample.rooted
  obtain ⟨f',run',chosen,⟨a,ma,a1,a2⟩,b,mb,b1,b2⟩ := MachoLiveRootExample.keeps
  have : f = f' := by have := run.symm.trans run'; simpa using this
  subst this
  refine ⟨fun o n => ∃ c ∈ f.atoms.val, Is c o n,?_,⟨_,chosen,rfl,rfl⟩,⟨a,ma,a1,a2⟩,b,mb,b1,b2⟩
  refine MachoLiveStarted.started (stands zero one) fun o x hx => ?_
  match o with
  | 0 => cases hx; exact ⟨f,rooted,fun c m => ⟨c,m,rfl,rfl⟩⟩
  | o+1 => simp at hx

#print axioms holds
end MachoLiveStartedExample
