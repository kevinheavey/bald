import RelrCaller

/-! Apply the extracted row predicates, TLS payload generator and symbol
lookup to the supplied plans. Lean models iteration and TLS slot edits. -/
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
  symbolSection : Std.U32 → Option Std.U32
  threadSlot : Std.U64 → Bool
  own : List Own
  plt : Option (Nat × Nat)

def Plan.plain (p : Plan) := p.index.isNone && !p.template

def keep (p : Plan) (gone : Std.U64 → Bool) (r : Rela) : Bool :=
  let unread := p.template && p.relax && decide (r.kind = (layout p.machine).2.1) &&
    decide (r.sym ≠ 0#u32) && (p.symbolSection r.sym).any (· != 0#u32) && !p.threadSlot r.offset
  !gone r.offset && !(p.index.isSome && p.unimported r.sym) && !unread

def rowTest (p : Plan) (gone : Std.U64 → Bool) (r : Rela) : Result Bool :=
  keep_row (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _) r
    (present p.index.isSome) ⟨present p.template⟩ p.relax (layout p.machine).2.1
    (fun x => ok (gone x)) (fun x => ok (p.unimported x))
    (fun x => ok ((p.symbolSection x).map decode.Sym.mk)) (fun x => ok (p.threadSlot x))

theorem rowTestEq (p : Plan) (gone : Std.U64 → Bool) (r : Rela) :
    rowTest p gone r = ok (keep p gone r) := by
  simp only [rowTest, keep_row]
  simp only [keep_row.closure, keep_row.closure_1,
    keep_row.closure_2.Insts.CoreOpsFunctionFnTupleShared11RelaBool.call,
    keep_row.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call,
    keep_row.closure_1.Insts.CoreOpsFunctionFnTupleShared6RelaBool.call,
    core.option.Option.is_some_and, BuiltinFn,
    keep_row.closure.closure.Insts.CoreOpsFunctionFnOnceTupleTupleBool.call_once,
    keep_row.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleSymBool.call_once, keep]
  cases hg : gone r.offset <;> cases hi : p.index.isSome <;> cases ht : p.template <;>
    simp [present, core.option.Option.is_some, hg]
  all_goals cases p.unimported r.sym <;> cases p.relax <;> simp
  all_goals cases p.symbolSection r.sym <;> simp
  all_goals split_ifs <;> simp_all
  all_goals
    split <;> simp_all
    left
    apply UScalar.eq_of_val_eq
    assumption

#print axioms rowTestEq

def select (f : Rela → Result Bool) : List Rela → Result (List Rela)
  | [] => ok []
  | x :: xs => do
    let keepIt ← f x
    let rest ← select f xs
    ok (if keepIt then x :: rest else rest)

theorem selectEq (f : Rela → Result Bool) (g : Rela → Bool) (h : ∀ x, f x = ok (g x)) (xs : List Rela) :
    select f xs = ok (xs.filter g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [select, h, ih, List.filter_cons]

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
    let keptRows ← select (keep_symbol p.index) all
    match p.index with
    | none => ok (some (keptRows, q))
    | some indices =>
      let rows ← renumber indices keptRows
      ok (rows.map (·, q))

theorem rebuildEq (p : Plan) (plt : LazyTable) (kept new : List Rela)
    (room : ∀ o ∈ p.own, o.slot.val + 8 < 2^64) :
    rebuild p plt kept new = ok (prepare p plt kept new) := by
  simp only [rebuild, prepare, retellEq _ _ _ _ room, bind_ok]
  cases retell p.machine plt p.own (kept, []) with
  | none => rfl
  | some st =>
    obtain ⟨rs, q⟩ := st
    cases p.index with
    | none =>
      have filt := selectEq (keep_symbol none) (fun _ => true) (keepSymbolEq none) (rs ++ new)
      simp [filt]
    | some i =>
      have filt : select (keep_symbol (some i)) (rs ++ new) = ok (retain i (rs ++ new)) :=
        selectEq _ _ (keepSymbolEq (some i)) _
      simp [filt, renameEq]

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
