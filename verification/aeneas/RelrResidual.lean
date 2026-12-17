import RelrOrder
import RelrWire

/-! Whole-table RELA publication. The caller supplies the offsets of
dynamic value fields. Symbol renumbering and TLS edits are out of scope. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Edit Reader

namespace Residual

structure Fields where
  address : Nat
  size : Nat
  count : Option Nat

def publish (t : Fields) (a : Area) (n : Nat) (bytes : List Nat) : Queue :=
  put a.offset.val bytes ++ [(t.address, octets 8 a.vaddr.val), (t.size, octets 8 a.used.val)] ++
    (match t.count with
    | none => []
    | some p => [(p, octets 8 n)])

def encodeAll : List Rela → Result (List Nat)
  | [] => ok []
  | x :: xs => do
    let bs ← x.encode
    let rest ← encodeAll xs
    ok (bs.val.map UScalar.val ++ rest)

private theorem encoded (xs : List Rela) : encodeAll xs = ok (xs.flatMap wire) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_, done, eq⟩ := returned (encodeRow x)
    simp [encodeAll, done, ih, eq]

private theorem size (xs : List Rela) : (xs.flatMap wire).length = xs.length * 24 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have h : (wire x).length = 24 := by simp [wire, octets]
    omega

abbrev Output := Option (Area × Queue)

noncomputable def produce (a : Area) (t : Fields) (s : Slice Rela) (k : Std.U32) : Result Output := do
  let pair ← Ordered.new s k
  let o := pair.1
  let bs ← encodeAll o.records.val
  let out ← a.with_used (scalar bs.length)
  match out with
  | none => ok none
  | some next =>
    let group ← o.prefix
    ok (some (next, publish t next group.val.length bs))

def predict (a : Area) (t : Fields) (xs : List Rela) (k : Std.U32) : Output :=
  let n := xs.length * 24
  if n ≤ a.capacity.val then
    let next := resized a n
    some (next, publish t next (xs.filter (first k)).length ((stableRows k xs).flatMap wire))
  else none

end Residual
open Residual

theorem residualWrites (a : Area) (t : Fields) (s : Slice Rela) (k : Std.U32)
    (small : s.val.length * 24 < 2^64) :
    produce a t s k = ok (Residual.predict a t s.val k) := by
  obtain ⟨⟨o, sorted⟩, run, rows, eq, prefixOk⟩ := returned (orderedRows s k)
  obtain ⟨_, get, prefixEq⟩ := returned prefixOk
  have n : (scalar (ty := .U64) (s.val.length * 24)).val = s.val.length * 24 := by
    change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  change sorted.val = _ at rows
  change o.records = sorted at eq
  simp only [produce, run, bind_ok]
  rw [eq, rows, encoded, bind_ok]
  simp only [Residual.size, Residual.length,
    Area.with_used, core.bool.Bool.then_some, Residual.predict]
  by_cases h : s.val.length * 24 ≤ a.capacity.val <;> simp [n, h, get, prefixEq]
  exact ⟨rfl, rfl⟩

#print axioms residualWrites
end Relr.Extracted
