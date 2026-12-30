import MachoWordsRead

/-! The versions of a dylib, which Bald reads after the last word. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open RustText bald_args_macho
open bald_args_parse_macho.dylib_versions
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]

theorem dylib_version {b : Str} {x : String} (u : Text b x) {n : Nat} (h : MachoLink.Read.readVersion x = .ok n) :
    ∃ v, bald_args_macho_numbers.parse_dylib_version b = ok (.Ok v) ∧ v.val = n := by
  obtain ⟨b',e1,e2⟩ := asBytes b
  obtain ⟨v,run,vn⟩ := version_ok h (e2.trans (text_iff.mp u)) true
  exact ⟨v,by simp [bald_args_macho_numbers.parse_dylib_version,e1,run,core.result.Result.map_err],vn⟩

theorem resolve_ok {o : Option Operand} {n : Nat} (h : Later o n) : ∃ v, Operand.resolve o = ok (.Ok v) ∧ (v.map (·.val)).getD 0 = n ∧ (o = none → v = none) := by
  cases o with
  | none => exact ⟨none,rfl,h.symm,fun _ => rfl⟩
  | some o =>
    obtain ⟨w,t,r⟩ := h
    obtain ⟨v,run,vn⟩ := dylib_version t r
    exact ⟨some v,by simp [Operand.resolve,run],vn,by simp⟩

theorem kept_ {m : MachoArgs (σ := σ)} {a b : Option Std.U32} (h1 : m.current_version = a) (h2 : m.compatibility_version = b) :
    { m with compatibility_version := b, current_version := a } = m := by
  subst h1 h2; rfl

/-- Bald takes the versions of the last words that give them. A version that the command doesn't give is zero. -/
theorem versions_ok {m0 : MachoArgs (σ := σ)} {s : State σ} {o : MachoLink.Options} (M : Means m0 s o) {mode : bald_args_output_mode.OutputMode} {selected : Bool} {r}
    (run : DylibVersions.finish_for s.versions s.macho mode selected = ok r) :
    ∃ current compatibility, r = (.Ok (),{ s.macho with compatibility_version := compatibility, current_version := current }) ∧
      (current.map (·.val)).getD 0 = o.current ∧ (compatibility.map (·.val)).getD 0 = o.compatibility := by
  obtain ⟨n1,n2⟩ := M.later
  obtain ⟨⟨compatibility,current⟩,e,f1,f2⟩ := M.versions
  obtain ⟨a,a1,a2,a3⟩ := resolve_ok f1
  obtain ⟨b,b1,b2,b3⟩ := resolve_ok f2
  rw [e] at run
  have whole : r = (.Ok (),{ s.macho with compatibility_version := b, current_version := a }) := by
    cases current <;> cases compatibility
    · obtain rfl := a3 rfl
      obtain rfl := b3 rfl
      rw [← given run,kept_ n1 n2]
    all_goals
      simp only [DylibVersions.finish_for,Fields.apply] at run a1 b1
      simp only [a1,b1,bind_ok,bind_tc_ok] at run
      exact (given run).symm
  exact ⟨a,b,whole,a2,b2⟩
#print axioms versions_ok
end bald_args_macho_words
