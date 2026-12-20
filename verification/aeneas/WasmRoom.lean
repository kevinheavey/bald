import OverflowMode
import WasmFraming
import WasmSpan

/-! The reserved CODE room includes the section framing exactly once.
Compare any two u32 lengths on a 64-bit host, including exact powers. -/
open Aeneas Aeneas.Std Result extent
open OverflowMode
namespace Wasm.Room

theorem codeSpan (len : Std.Usize) (fit : ceiling (wanted len.val) ≤ Std.Usize.max) :
    code_span len ⦃ n => n.val = span (wanted len.val) ⦄ := by
  obtain ⟨n,e,size⟩ := checked len fit
  simp [code_span,e,core.option.Option.expect,size]

theorem room (len : Std.Usize) (fit : ceiling (wanted len.val) ≤ Std.Usize.max) :
    code_room len ⦃ n => len.val + 16 + n.val = span (wanted len.val) ⦄ := by
  obtain ⟨n,run,size⟩ := result (codeSpan len fit)
  have enough := (minimal (wanted len.val)).1
  rw [wanted_eq] at size enough
  obtain ⟨m,sub,remain,_⟩ := result (Std.Usize.sub_spec (x := n) (y := len) (by omega))
  obtain ⟨r,dec,amount,_⟩ :=
    result (Std.Usize.sub_spec (x := m) (y := 16#usize) (by simp; omega))
  unfold code_room
  have decrease : n - len = ok m ∧ lift (Std.Usize.wrapping_sub n len) = ok m :=
    ⟨sub,congrArg ok (subSize sub).2⟩
  simp only [run,decrease,framing,subSize dec,bind_ok,WP.spec_ok,wanted_eq]
  simp at amount
  omega

theorem roomGrowth (a b : Std.Usize) (wide : Std.Usize.max = 2^64-1)
    (order : a.val ≤ b.val) (size : b.val ≤ 2^32-1) :
    ∃ extra next, code_room a = ok extra ∧ code_span b = ok next ∧
      let first := a.val + 16 + extra.val
      first = ((wanted a.val + step (wanted a.val) - 1) / step (wanted a.val)) *
        step (wanted a.val) ∧
      first ≤ next.val ∧ (next.val = first ↔ wanted b.val ≤ first) := by
  obtain ⟨extra,e,amount⟩ := result (room a (host _ (by omega) wide))
  obtain ⟨next,h,eq⟩ := result (codeSpan b (host _ size wide))
  refine ⟨extra,next,e,h,?_⟩
  dsimp only
  rw [amount,eq]
  have pos : 4 < wanted a.val := by unfold wanted; omega
  have le : wanted a.val ≤ wanted b.val := by unfold wanted; omega
  exact ⟨Nat.mul_comm _ _,monotone _ _ (by omega) le,plateau _ _ pos le⟩

#print axioms codeSpan
#print axioms room
#print axioms roomGrowth
end Wasm.Room
