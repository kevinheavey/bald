import RelrChanges

/-! Model the two RELA caller loops over the supplied TLS and export
plans. Only the TLS payload generator and index lookup are extracted. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes
open decode Edit Reader

abbrev LazyTable := Option (Nat × List Rela)
abbrev Rows := List Rela × Queue

def matchesSlot (m : Machine) (o : Own) (r : Rela) : Bool :=
  let k := match o.kind with
    | .Pair => (layout m).1
    | .Offset => (layout m).2.1
  decide (r.offset = o.slot ∧ r.kind = k ∧ r.sym = 0#u32)

/-- Update only the first matching addend. A removal
filters every match and refuses if there is no local record. -/
def update (m : Machine) (plt : LazyTable) (o : Own) (rs : List Rela) (st : Rows) :
    Option Rows := do
  let same := matchesSlot m o
  let (xs, q) := st
  match o.change with
  | .Created _ => some (xs ++ rs, q)
  | .Removed =>
    let kept := xs.filter fun x => !same x
    if kept.length = xs.length then none else some (kept, q)
  | .Existing _ =>
    match rs with
    | [] => some st
    | r :: _ =>
      let i := xs.findIdx same
      if i < xs.length then
        some (xs.modify i (fun x => { x with addend := r.addend }), q)
      else
        let (base, entries) ← plt
        let j := entries.findIdx same
        if j < entries.length then
          some (xs, q ++ [(base + (j * 24 + 16), octets 8 r.addend.bv.toNat)])
        else none

def retell (m : Machine) (plt : LazyTable) : List Own → Rows → Option Rows
  | [], st => some st
  | o :: os, st => (update m plt o (payload m o).1 st).bind (retell m plt os)

def execute (m : Machine) (plt : LazyTable) : List Own → Rows → Result (Option Rows)
  | [], st => ok (some st)
  | o :: os, st => do
    let p ← generate m o
    match update m plt o p.1 st with
    | none => ok none
    | some next => execute m plt os next

theorem retellEq (m : Machine) (plt : LazyTable) (os : List Own) (st : Rows)
    (room : ∀ o ∈ os, o.slot.val + 8 < 2^64) :
    execute m plt os st = ok (retell m plt os st) := by
  induction os generalizing st with
  | nil => rfl
  | cons o os ih =>
    simp only [execute, payloadEq m o (room _ List.mem_cons_self), bind_ok, retell]
    cases update m plt o (payload m o).1 st with
    | none => rfl
    | some next => exact ih next (fun x hx => room _ (List.mem_cons_of_mem _ hx))

/-- GONE is filtered before the fallible lookup. An out-of-range
index is an error, not a removed symbol. -/
def retain (index : Slice Std.U32) (xs : List Rela) :=
  xs.filter fun r => decide (index.val[r.sym.val]? ≠ some 4294967295#u32)

def rename (index : Slice Std.U32) : List Rela → Option (List Rela)
  | [] => some []
  | r :: rs => do
    let v ← index.val[r.sym.val]?
    if v = 4294967295#u32 then rename index rs
    else some ({ r with sym := v } :: (← rename index rs))

def renumber (index : Slice Std.U32) : List Rela → Result (Option (List Rela))
  | [] => ok (some [])
  | r :: rs => do
    let found ← renumbered index r.sym
    match found with
    | .Err _ => ok none
    | .Ok v =>
      let rest ← renumber index rs
      ok (rest.map fun tail => { r with sym := v } :: tail)

theorem renameEq (index : Slice Std.U32) (xs : List Rela) :
    renumber index (retain index xs) = ok (rename index xs) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [retain, List.filter_cons, rename]
    simp [retain] at ih
    cases found : index.val[r.sym.val]? with
    | none => simp [renumber, symbolEq, symbol, found]
    | some v =>
      by_cases h : v = 4294967295#u32
      · simpa [h] using ih
      · cases eq : rename index rs <;> simp [h, renumber, symbolEq, symbol, found, ih, eq]

structure Plan where
  machine : Machine
  index : Option (Slice Std.U32)
  template : Bool
  unimported : Std.U32 → Bool
  relax : Bool
  defined : Std.U32 → Bool
  threadSlot : Std.U64 → Bool
  own : List Own
  plt : Option (Nat × Nat)

def Plan.plain (p : Plan) := p.index.isNone && !p.template

def keep (p : Plan) (gone : Std.U64 → Bool) (r : Rela) : Bool :=
  let unread := p.template && p.relax && decide (r.kind = (layout p.machine).2.1) &&
    decide (r.sym ≠ 0#u32) && p.defined r.sym && !p.threadSlot r.offset
  !gone r.offset && !(p.index.isSome && p.unimported r.sym) && !unread

def prepare (p : Plan) (plt : LazyTable) (kept new : List Rela) : Option Rows := do
  let (xs, q) ← retell p.machine plt p.own (kept, [])
  let all := xs ++ new
  match p.index with
  | none => some (all, q)
  | some indices => (rename indices all).map (·, q)

def rebuild (p : Plan) (plt : LazyTable) (kept new : List Rela) : Result (Option Rows) := do
  let out ← execute p.machine plt p.own (kept, [])
  match out with
  | none => ok none
  | some (xs, q) =>
    let all := xs ++ new
    match p.index with
    | none => ok (some (all, q))
    | some indices =>
      let rows ← renumber indices (retain indices all)
      ok (rows.map (·, q))

theorem rebuildEq (p : Plan) (plt : LazyTable) (kept new : List Rela)
    (room : ∀ o ∈ p.own, o.slot.val + 8 < 2^64) :
    rebuild p plt kept new = ok (prepare p plt kept new) := by
  simp only [rebuild, prepare, retellEq _ _ _ _ room, bind_ok]
  cases retell p.machine plt p.own (kept, []) with
  | none => rfl
  | some st => cases st; cases p.index <;> simp [renameEq]

#print axioms rebuildEq

-- A local match wins over the PLT and only the first local addend changes.
-- Removing a slot instead drops all local matches and cannot edit the PLT.
private def descriptor : Rela := ⟨32#u64, 0#u32, 1031#u32, 1#i64⟩
private def testSlot (change : Change) (xs : List Rela) :=
  let plt := some (128, [{ descriptor with sym := 1#u32 }, descriptor])
  (retell .Aarch64 plt [⟨32#u64, .Pair, change⟩] (xs, [])).map fun (rs, q) =>
    (rs.map (fun (r : Rela) => r.addend.bv.toNat), q)

#guard testSlot (.Existing 7#u64) [descriptor, descriptor] == some ([7, 1], [])
#guard testSlot (.Existing 7#u64) [] == some ([], [(168, [7, 0, 0, 0, 0, 0, 0, 0])])
#guard testSlot .Removed [descriptor, descriptor] == some ([], [])
#guard (testSlot .Removed []).isNone
#guard testSlot (.Created 9#u64) [] == some ([9], [])
end Relr.Extracted.Changes
