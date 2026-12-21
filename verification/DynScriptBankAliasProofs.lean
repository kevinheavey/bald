import DynScriptBankAliases

/-! Resolving a region name is idempotent. Spending a bank through any
of its aliases advances the cursor seen through every other alias. -/
namespace Relr.Dynamic.Script.Banks
open Region (Memory)

def Canonical (s : Banks) :=
  (s.aliases.map Prod.fst).Nodup ∧
    ∀ n k, s.aliases.lookup n = some k → s.real n = false ∧ s.real k = true

theorem added {s t : Banks} {a b : String} (prior : s.Canonical) (ok : s.add a b = some t) :
    t.entries = s.entries ∧ t.target a = s.target b ∧ t.Canonical := by
  unfold add at ok
  obtain ⟨_,good,ok⟩ := bind_ok.mp ok
  cases ok
  have h := guard_ok good
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  refine ⟨rfl,by simp [target],List.nodup_cons.mpr ⟨?_,prior.1⟩,?_⟩
  · intro mem
    obtain ⟨p,here,eq⟩ := List.mem_map.mp mem
    have fresh := List.lookup_eq_none_iff.mp h.1.2 p here
    simp [eq] at fresh
  · intro n k found
    by_cases eq : n = a
    · subst n
      simp at found
      subst k
      exact ⟨h.1.1.2,h.2⟩
    · exact prior.2 n k (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using found)

theorem parsed {k s ts t rest} (good : Canonical s) (ok : read k s ts = some (t,rest)) :
    t.entries = s.entries ∧ t.Canonical := by
  induction k,s,ts using read.induct with
  | case1 k s a b ts ih =>
    rw [read.eq_1] at ok
    obtain ⟨u,extra,more⟩ := bind_ok.mp ok
    obtain ⟨banks,_,valid⟩ := added good extra
    obtain ⟨eq,post⟩ := ih u valid more
    exact ⟨eq.trans banks,post⟩
  | case2 k s ts ih =>
    rw [read.eq_2] at ok
    exact ih good ok
  | case3 k s ts h₁ h₂ =>
    rw [read.eq_3 _ _ _ h₁ h₂] at ok
    cases ok
    exact ⟨rfl,good⟩

theorem idempotent {s : Banks} (good : Canonical s) (name : String) :
    s.target (s.target name) = s.target name := by
  unfold target
  cases h : s.aliases.lookup name with
  | none => simp [h]
  | some n =>
    have real := (good.2 name n h).2
    cases next : s.aliases.lookup n with
    | none => simp [next]
    | some o => exact (Bool.false_ne_true ((good.2 n o next).1.symm.trans real)).elim

theorem shared {s : Banks} {x lld a b m} {ms : List Memory} (cur : Nat)
    (same : s.target a = s.target b)
    (chosen : Region.choose ms (some (s.target a)) x lld = some m) :
    Region.choose (Region.assign ms m.name cur) (some (s.target b)) x lld = some {m with cur} := by
  rw [same] at chosen
  induction ms with
  | nil => contradiction
  | cons n ms ih =>
    by_cases eq : n.name = s.target b
    · simp [Region.choose,eq] at chosen
      subst m
      simp [Region.choose,Region.assign,eq]
    · have rest : Region.choose ms (some (s.target b)) x lld = some m := by
        simpa [Region.choose,eq] using chosen
      have e : m.name = s.target b := (Region.chosen rest).2
      have ne : n.name ≠ m.name := by rw [e]; exact eq
      simpa [Region.choose,Region.assign,ne,eq] using ih rest

end Relr.Dynamic.Script.Banks
