import Auth
import DynBackendAuthMir

/-! The same reservation rule is checked on the promoted workspace
dependencies and the isolated two-pass mutation tests. -/
open Aeneas Aeneas.Std Result bald_aarch64_pauth_got
namespace Relr.Dynamic.Backend.Auth.Extracted

abbrev State := bald_aarch64_auth_relr.State

theorem active (s : State) :
    s.active = ok (s.section.isSome && !s.fallback) := by
  simp [bald_aarch64_auth_relr.State.active, core.option.Option.is_some]
  cases s.section <;> rfl

def hints (h : bald_aarch64_auth_relr.Hints) : Hints :=
  ⟨h.bytes.val,h.packed.val,h.fallback⟩

def advance (s : State) (a r p : Std.U64) : Result (Hints × Bool) := do
  let (h,b) ← s.next_hints a r p
  ok (hints h,b)

theorem next (s : State) (a r p : Std.U64) :
    advance s a r p = ok (retry ⟨a.val,s.packed.val,s.fallback⟩ r.val p.val) := by
  have greatest : (if r.val < a.val then a else r).val = max a.val r.val := by
    split <;> omega
  cases hf : s.fallback <;> by_cases shrink : p.val < s.packed.val <;>
    by_cases same : p.val = s.packed.val <;> by_cases empty : 0 = s.packed.val <;>
    simp [advance, bald_aarch64_auth_relr.State.next_hints, hf, retry, Mir.shrink, Mir.fits,
      UScalar.eq_equiv, core.cmp.impls.OrdU64.max, hints, shrink, same, empty, greatest]

theorem reserve {T : Type} (create : core.ops.function.FnOnce T Std.U64
    bald_layout_merge_types.OutputSectionId) (h : bald_aarch64_auth_relr.Hints) (f : T) :
    bald_aarch64_auth_relr.State.reserve create h f =
      (if h.bytes.val = 0 then ok (⟨none,h.packed,h.fallback,none⟩ : State) else do
        let id ← create.call_once f h.bytes
        ok (⟨some id,h.packed,h.fallback,none⟩ : State)) := by
  simp [bald_aarch64_auth_relr.State.reserve, core.bool.Bool.then, UScalar.eq_equiv,
    bald_aarch64_auth_relr.State.reserve.closure.Insts.CoreOpsFunctionFnOnceTupleOutputSectionId.call_once]
  split_ifs <;> simp [bind_tc_eq]

#print axioms active
#print axioms reserve
#print axioms next
end Relr.Dynamic.Backend.Auth.Extracted
