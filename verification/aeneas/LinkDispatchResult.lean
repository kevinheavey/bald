import LinkDispatchRoute

/-! The dispatcher tests the field bounds before entering the handler.
The two rejection cases retain the original buffer. -/
open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkRepair.Extracted LinkReference.Fresh
namespace LinkReference.Dispatch
set_option linter.concreteInstances false

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem checked (k : Kind) (s : Buffer) (i : Std.Usize)
    (base off : Std.U64) (t : bald_elf_replace_reloc.Target) (a : Std.I64) {b : Bool}
    (test : field_fits s i (code k) = ok b) :
    project k s i base off t a = if b then operation k s i base off t a else ok none := by
  rw [project,test,bind_ok]

def reply (s : Buffer) (e : Direct.anyhow.Error) : Option Buffer → Response
  | some dst => (.Ok false,dst)
  | none => (.Err e,s)

def respond (s : Buffer) (e : Direct.anyhow.Error) (m : Result (Option Buffer)) :
    Result Response := do
  let r ← m
  ok (reply s e r)

theorem respond32 (s : Buffer) (i : Std.Usize) (x : Std.U32) :
    respond s .range (put32 s i x) = (do
      let dst ← write32_at_off s i x
      ok (.Ok false,dst)) := by
  simp only [respond,put32,Std.bind_assoc,bind_ok,reply]

theorem respond64 (s : Buffer) (i : Std.Usize) (x : Std.I64) :
    respond s .range (put64 s i x) = (do
      let dst ← write64_at_off s i (IScalar.hcast .U64 x)
      ok (.Ok false,dst)) := by
  simp only [respond,put64,Std.bind_assoc,bind_ok,reply]

theorem gate [Direct.Calls] (k : Kind) (ordinary : k ≠ .literal) (s : Buffer) (i : Direct.ApplyInput)
    (tag : i.rtype = code k) (base off : Std.U64) (t : bald_elf_replace_reloc.Target)
    {b : Bool} (test : field_fits s i.off (code k) = ok b)
    (handler : b → Direct.basic.apply false s i (route k) =
      respond s .range (operation k s i.off base off t i.addend)) :
    Direct.apply false s i =
      respond s (if b then .range else .bounds) (project k s i.off base off t i.addend) := by
  rw [dispatch k ordinary s i tag false b test, checked k s i.off base off t i.addend test]
  cases b with
  | false => simp only [Bool.false_eq_true,↓reduceIte,respond,bind_ok,reply]
  | true => exact handler rfl

end LinkReference.Dispatch
