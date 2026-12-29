import SystemLinkTwiceProofs
import SystemLinkLazyProofs

/-! A duplicate among the objects of either pass of LLD resolution. Permit duplicates only
in the pass being examined, so that the library filter uses exactly the strict first pass. -/
namespace SystemLink
/-- Both definitions are numbers, and the same one. GNU ld, LLD and Bald do not mind, but LLD and Bald in its mode do if it is zero. -/
def agree (lld : Bool) (a b : ObjectFile) (i j : Nat) : Prop :=
  a.symbols[i]!.location = .absolute ∧ b.symbols[j]!.location = .absolute ∧ a.symbols[i]!.value = b.symbols[j]!.value ∧ (lld = true → a.symbols[i]!.value ≠ 0)

/-- `Choosing.Twice`, but not for two definitions that agree. -/
def Choosing.Clash (lld : Bool) (c : Choosing) : Prop :=
  ∃ (n : String) (f g i j : Nat) (a b : ObjectFile) (s t : Std.HashSet Nat), (f < g ∨ f = g ∧ i ≠ j) ∧
    c.files[f]? = some a ∧ c.dropped[f]? = some s ∧ c.files[g]? = some b ∧ c.dropped[g]? = some t ∧
    (⟨n,i,.regular false⟩ : CoreLink.Offer Claim) ∈ (a.summary s).offers ∧ (⟨n,j,.regular false⟩ : CoreLink.Offer Claim) ∈ (b.summary t).offers ∧
    ¬agree lld a b i j

theorem Choosing.Clash.twice {lld : Bool} {c : Choosing} : c.Clash lld → c.Twice :=
  fun ⟨n,f,g,i,j,a,b,s,t,apart,fa,fs,gb,gt,x,y,_⟩ => ⟨n,f,g,i,j,a,b,s,t,apart,fa,fs,gb,gt,x,y⟩

/-- What holds for any two definitions holds for two that clash. -/
instance {lld : Bool} {c : Choosing} : CoeOut (c.Clash lld) c.Twice := ⟨Choosing.Clash.twice⟩

/-- No symbol is a number. This says nothing of whether a name has two definitions. -/
def Choosing.numberless (c : Choosing) : Bool := c.files.toList.all fun f => f.symbols.toList.all (·.location != .absolute)

/-- Then any two strong definitions clash. The kernel checks `plain` for files that are written out. -/
theorem Choosing.Twice.clash {lld : Bool} {c : Choosing} (h : c.Twice) (plain : c.numberless = true := by decide +kernel) : c.Clash lld := by
  obtain ⟨n,f,g,i,j,a,b,s,t,apart,fa,fs,gb,gt,x,y⟩ := h
  refine ⟨n,f,g,i,j,a,b,s,t,apart,fa,fs,gb,gt,x,y,fun same => ?_⟩
  have all := List.all_eq_true.mp (List.all_eq_true.mp plain a (Array.mem_toList_iff.mpr (Array.mem_of_getElem? fa)))
  have number := same.1
  by_cases lt : i < a.symbols.size
  · rw [getElem!_pos a.symbols i lt] at number
    exact absurd number (bne_iff_ne.mp (all _ (Array.mem_toList_iff.mpr (Array.getElem_mem lt))))
  · rw [getElem!_neg a.symbols i lt] at number; exact absurd number (by decide)

end SystemLink
namespace SystemLink.Lazy
open CoreLink (bind_ok)

private def allow (s : State) : State := {s with chosen := s.chosen.allowing}

private theorem load {s t : State} {x : Candidate} (ok : s.load x = .ok t) :
    (allow s).load x = .ok (allow t) := by
  simp only [State.load,State.split_exact,bind_ok,pure,Except.pure,Except.ok.injEq] at ok ⊢
  obtain ⟨c,h,rfl⟩ := ok
  exact ⟨_,Choosing.load_allowing h,rfl⟩

private theorem pull_allowing {fuel : Nat} {s t : State} {names : List String} (ok : pull fuel s names = .ok t) :
    pull fuel (allow s) names = .ok (allow t) := by
  induction fuel generalizing s names with
  | zero => cases ok; rfl
  | succ fuel ih =>
    cases names with
    | nil => cases ok; rfl
    | cons n ns =>
      rw [pull] at ok ⊢
      have same : (allow s).offer n = s.offer n := rfl
      rw [same]
      cases h : s.offer n with
      | none => rw [h] at ok; exact ih ok
      | some p =>
        obtain ⟨i,x⟩ := p
        rw [h] at ok
        obtain ⟨a,one,two⟩ := bind_ok.mp ok
        exact bind_ok.mpr ⟨_,load one,ih two⟩

private theorem add_allowing {fuel : Nat} {s t : State} {x : Candidate} (ok : add fuel s x = .ok t) :
    add fuel (allow s) x = .ok (allow t) := by
  have same : (allow s).wants x = s.wants x := by cases x <;> rfl
  unfold add at ok ⊢
  rw [same]
  split at ok
  · rename_i yes
    rw [ite_eq_left yes]
    obtain ⟨a,one,two⟩ := bind_ok.mp ok
    exact bind_ok.mpr ⟨_,load one,pull_allowing two⟩
  · rename_i no
    rw [ite_eq_right no]
    cases x <;> cases ok <;> rfl

private theorem read_allowing {fuel : Nat} {s t : State} {xs : List Candidate}
    (ok : xs.foldlM (add fuel) s = .ok t) : xs.foldlM (add fuel) (allow s) = .ok (allow t) := by
  induction xs generalizing s with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons] at ok ⊢
    obtain ⟨a,one,two⟩ := bind_ok.mp ok
    exact bind_ok.mpr ⟨_,add_allowing one,ih two⟩

theorem pass_allowing {q : Request} {xs : List Input} {c : Choosing} (ok : pass q xs = .ok c) :
    pass {q with multiple := true} xs = .ok c.allowing := by
  unfold pass at ok ⊢
  obtain ⟨b,begun,ok⟩ := bind_ok.mp ok
  obtain ⟨e,early,ok⟩ := bind_ok.mp ok
  obtain ⟨s,all,ok⟩ := bind_ok.mp ok
  obtain ⟨t,asked,ok⟩ := bind_ok.mp ok
  obtain ⟨u,last,ok⟩ := bind_ok.mp ok
  cases ok
  exact bind_ok.mpr ⟨_,Request.begin_allowing begun,bind_ok.mpr ⟨e,early,bind_ok.mpr ⟨_,read_allowing all,
    bind_ok.mpr ⟨t,asked,bind_ok.mpr ⟨_,pull_allowing last,rfl⟩⟩⟩⟩⟩

def Duplicate (q : Request) (xs : List Input) : Prop :=
  ∃ c, pass {q with multiple := true} xs = .ok c ∧ c.Clash true

/-- A duplicate in the initial pass, or in the retry after dropping unneeded libraries.
The retry only counts when run would actually take it. -/
def Twice (q : Request) (inputs : List Input) : Prop :=
  let flat := inputs.flatMap flatten
  let all := flat.map fun | .shared lib _ => Input.shared lib false | x => x
  Duplicate q all ∨ ∃ a, pass q all = .ok a ∧
    let kept := all.filter fun
      | .shared lib _ => needed (q.collect a) lib || firm flat lib
      | _ => true
    kept.length ≠ all.length ∧ Duplicate q kept

private theorem pass_single {q : Request} {xs : List Input} {c : Choosing} (ok : pass q xs = .ok c)
    (strict : q.multiple = false) (plain : q.assigned = []) (machine : q.machine = .x86) : ¬Duplicate q xs := by
  rintro ⟨d,chosen,twice⟩
  cases Except.ok.inj (chosen.symm.trans (pass_allowing ok))
  obtain ⟨_,_,h,_⟩ := pass_chooses ok
  exact h.single strict plain machine twice.twice

theorem run_single {q : Request} {inputs : List Input} {out : Resolved × Option Scripted.Source}
    (ok : run q inputs = .ok out) (strict : q.multiple = false) (plain : q.assigned = []) (machine : q.machine = .x86) :
    ¬Twice q inputs := by
  unfold run at ok
  dsimp only at ok
  obtain ⟨a,one,ok⟩ := bind_ok.mp ok
  rintro (bad | ⟨b,again,shorter,bad⟩)
  · exact pass_single one strict plain machine bad
  cases Except.ok.inj (one.symm.trans again)
  split at ok
  · rename_i same; exact shorter (beq_iff_eq.mp same)
  · obtain ⟨_,two,_⟩ := bind_ok.mp ok
    exact pass_single two strict plain machine bad

#print axioms pass_allowing
#print axioms run_single
end SystemLink.Lazy
