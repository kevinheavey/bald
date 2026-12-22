import DynScriptLoad

namespace Relr.Dynamic.Script.Load

theorem source {e c a al p survey} {m : Region.Memory}
    (ok : start e c a al survey = some p) (hit : p.source = some m) :
    m ∈ e.banks ∧ p.request = some p.lma ∧ (e.lld = false → p.lma = m.cur) := by
  unfold start at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok; contradiction
  split at ok
  · split at ok
    · cases ok; contradiction
    obtain ⟨_,found,ok⟩ := bind_ok.mp ok
    cases ok
    cases hit
    exact ⟨List.mem_of_find?_eq_some found,rfl,by intro mode; simp [Target.lma,mode]⟩
  split at ok
  · split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; contradiction
    cases ok; contradiction
  cases ok; contradiction

theorem named {e c a al p n home survey}
    (ok : start e c a al survey = some p) (named : c.loadBank = some n)
    (region : selection e c = some (some home)) :
    (home.name = n ∧ p.request = some a) ∨ ∃ m, p.source = some m ∧ m.name = n := by
  unfold start at ok
  obtain ⟨_,lookup,ok⟩ := bind_ok.mp ok
  rw [region] at lookup
  cases lookup
  dsimp only at ok
  split at ok
  · obtain ⟨_,test,_⟩ := bind_ok.mp ok
    have h := guard_ok test
    simp [named] at h
  simp only [bank,named,Option.orElse_some,Option.map_some,Option.getD_some] at ok
  split at ok
  · rename_i eq
    cases ok
    exact .inl ⟨(eq_of_beq eq).symm,rfl⟩
  obtain ⟨m,found,ok⟩ := bind_ok.mp ok
  cases ok
  have matched := List.find?_some found
  exact .inr ⟨m,rfl,eq_of_beq matched⟩

end Relr.Dynamic.Script.Load
