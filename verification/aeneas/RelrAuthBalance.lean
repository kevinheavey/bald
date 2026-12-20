import RelrAuthSites

/-! Count the consumed RELA records and the space actually reserved
for the compressed payload. A repeated site occupies two RELA records
but contributes only once to the word count. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth

def count (d g : Bool) : Std.U64 :=
  if d then if g then 3#u64 else 2#u64
  else if g then 1#u64 else 0#u64

def bytes (d g : Bool) : Std.U64 :=
  if d && g then 16#u64 else if d || g then 8#u64 else 0#u64

def rest (d g : Bool) : Std.U64 :=
  if d then if g then 0#u64 else 24#u64
  else if g then 48#u64 else 72#u64

def start : State := ⟨none,0#u64,false,none⟩
def fallback : State := ⟨none,0#u64,true,none⟩
def dropped : Hints := ⟨0#u64,0#u64,true⟩
def hint (d g : Bool) : Hints := ⟨bytes d g, count d g, false⟩
def pending (d g : Bool) : State :=
  ⟨if d || g then some 0#u32 else none, count d g, false, none⟩

theorem partitionSize (d g : Bool) :
    remaining_rela 72#u64 (count d g) = ok (.Ok (rest d g)) ∧
    (count d g).val = 2 * d.toNat + g.toNat ∧
    (rest d g).val = 24 * (2 * (!d).toNat + (!g).toNat) ∧
    (rest d g).val + (count d g).val * 24 = 72 ∧
    (bytes d g).val = (d.toNat + g.toNat) * 8 := by
  let spent := fun (x y : Bool) => if x then if y then 72#u64 else 48#u64 else if y then 24#u64 else 0#u64
  have mul : U64.checked_mul (count d g) 24#u64 = some (spent d g) := by
    cases d <;> cases g <;> decide +kernel
  have sub : U64.checked_sub 72#u64 (spent d g) = some (rest d g) := by
    cases d <;> cases g <;> decide +kernel
  constructor
  · simp [remaining_rela, lift, mul, sub, core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch]
  cases d <;> cases g <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem settle (d g : Bool) :
    start.next_hints 0#u64 (bytes d g) (count d g) = ok (hint d g, !(d || g)) ∧
    reserve (hint d g) = ok (pending d g) ∧
    (pending d g).active = ok (d || g) ∧
    (pending d g).next_hints (bytes d g) (bytes d g) (count d g) = ok (hint d g, true) := by
  cases d <;> cases g <;>
    simp [State.next_hints, start, pending, bytes, count, hint, reserve, State.active,
      State.reserve, core.bool.Bool.then, core.cmp.impls.OrdU64.max, UScalar.eq_equiv,
      auth.State.reserve.closure.Insts.CoreOpsFunctionFnOnceTupleU32.call_once,
      auth.reserve.closure.Insts.CoreOpsFunctionFnOnceTupleU64U32.call_once]

theorem shrink :
    (pending true true).next_hints 16#u64 8#u64 1#u64 = ok (dropped,false) ∧
    reserve dropped = ok fallback ∧ fallback.active = ok false ∧
    fallback.next_hints 0#u64 0#u64 0#u64 = ok (dropped,true) := by
  simp [State.next_hints, pending, dropped, fallback, count, reserve, State.active,
    State.reserve, core.bool.Bool.then, UScalar.eq_equiv]

def Retained (v : Std.I64) (w addr : Std.U64) (u : Std.I64) (active d g : Bool) :=
  (data v w).remaining_relocation () active =
    ok (.Ok (if d then none else some (got 4096#u64 v))) ∧
  bald_aarch64_pauth_got.packed active (got addr u) = ok g ∧
  remaining_rela 72#u64 (count d g) = ok (.Ok (rest d g)) ∧
  (rest d g).val = 24 * (2 * (!d).toNat + (!g).toNat) ∧
  (rest d g).val + (count d g).val * 24 = 72

theorem retained (v : Std.I64) (w addr : Std.U64) (u : Std.I64)
    (even : addr.val % 2 = 0) (active : Bool) :
    Retained v w addr u active (active && fits v) (active && fits u) := by
  obtain ⟨len, _, size, total, _⟩ := partitionSize (active && fits v) (active && fits u)
  exact ⟨residual v w active, gotPacks addr u active even, len, size, total⟩

#print axioms partitionSize
#print axioms settle
#print axioms shrink
#print axioms retained
end Relr.Extracted.AuthSites
