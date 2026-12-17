import RelrHashCache
import RelrSectionLookup
import RelrRefills

/-! Apply the extracted row predicates, TLS payload generator and symbol
lookup to the supplied plans. Lean models iteration over slots and directory lookup. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes
open decode Edit Reader

abbrev LazyTable := Option (Nat × List Rela)
abbrev Rows := List Rela × Queue

def matchesSlot (m : Machine) (o : Own) :=
  same o.slot (slotKind m o.kind)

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

def TableRoom (plt : LazyTable) : Prop :=
  ∀ base rows, plt = some (base, rows) →
    rows.length * 24 ≤ Std.Usize.max ∧ base + rows.length * 24 < 2^64

def SlotRoom (os : List Own) (xs : List Rela) : Prop :=
  (∀ o ∈ os, o.slot.val + 8 < 2^64) ∧ xs.length + os.length ≤ Std.Usize.max

abbrev ActualRows := List Rela × Writes

def view (st : ActualRows) : Rows := (st.1, queue st.2)

theorem putLazy (w : Writes) (base : Std.U64) (i : Std.Usize) (a : Std.I64)
    (room : i.val * 24 + 16 ≤ Std.Usize.max) (small : base.val + (i.val * 24 + 16) < 2^64)
    (space : w.bytes.val.length < Std.Usize.max) :
    put_lazy w base i a ⦃ out => queue out =
      queue w ++ [(base.val + (i.val * 24 + 16), octets 8 a.bv.toNat)] ⦄ := by
  simp only [put_lazy, lift, bind_ok]
  apply WP.spec_bind (lazyOffset _ _ room small)
  intro p hp
  apply WP.spec_bind (copyWord _)
  intro v hv
  apply WP.spec_mono (enqueue w p v space)
  intro out h
  simp [h, hp, Edit.bytes, hv, put, signed, octets]

#print axioms putLazy

open scoped Classical
noncomputable def applySlot (m : Machine) (plt : LazyTable) (o : Own) (rs : List Rela) (st : ActualRows) :
    Result (Option ActualRows) := do
  let localResult ← localEdit m o rs st.1
  let xs := localResult.2
  match localResult.1 with
  | .Complete => ok (some (xs, st.2))
  | .Missing => ok none
  | .Lazy k addend =>
    match plt with
    | none => ok none
    | some (base, entries) =>
      let j := entries.findIdx (fun r => decide (matches_slot r o.slot k = ok true))
      if j < entries.length then
        let w ← put_lazy st.2 (scalar base) (InPlace.idx j) addend
        ok (some (xs, w))
      else ok none

theorem slotEq (m : Machine) (plt : LazyTable) (o : Own) (rs : List Rela) (st : ActualRows)
    (room : st.1.length + rs.length ≤ Std.Usize.max) (fits : TableRoom plt)
    (space : st.2.bytes.val.length < Std.Usize.max) :
    applySlot m plt o rs st ⦃ out => out.map view = update m plt o rs (view st) ⦄ := by
  obtain ⟨xs,q⟩ := st
  rw [applySlot, localEditEq _ _ _ _ room, bind_ok]
  simp only [localPlan, update, matchesSlot, view]
  cases o.change with
  | Created => simp [view]
  | Removed => dsimp; split_ifs <;> simp [*, view]
  | Existing _ =>
    cases rs with
    | nil => simp [view]
    | cons r _ =>
      dsimp
      by_cases hx : xs.findIdx (same o.slot (slotKind m o.kind)) < xs.length <;> simp only [hx, ↓reduceIte]
      · simp [view]
      cases plt with
      | none => simp
      | some pair =>
        obtain ⟨base, entries⟩ := pair
        obtain ⟨cap, small⟩ := fits _ _ rfl
        have matchEq : (fun x => decide (matches_slot x o.slot (slotKind m o.kind) = ok true)) =
            same o.slot (slotKind m o.kind) := by
          funext x
          simp [sameEq]
        simp only [Option.bind_some, matchEq]
        split
        · let j := entries.findIdx (same o.slot (slotKind m o.kind))
          have hj : j < entries.length := by assumption
          have ib := InPlace.idxVal j (by omega)
          have bb : (scalar (ty := .U64) base).val = base := by
            change (BitVec.ofNat 64 base).toNat = base
            exact Nat.mod_eq_of_lt (show base < 2^64 by omega)
          obtain ⟨w, run, val⟩ := returned
            (putLazy q (scalar base) (InPlace.idx j) r.addend (by omega) (by omega) space)
          rw [run, bind_ok]
          simp_all [view, j]
        · simp_all

#print axioms slotEq

private theorem payloadLength (m : Machine) (o : Own) : (payload m o).1.length ≤ 1 := by
  obtain ⟨_, k, c⟩ := o
  cases m <;> cases k <;> cases c <;> simp [payload, layout]

private theorem growth (m : Machine) (plt : LazyTable) (o : Own) (rs : List Rela) (st next : Rows)
    (h : update m plt o rs st = some next) : next.1.length ≤ st.1.length + rs.length ∧
      next.2.length ≤ st.2.length + 1 := by
  obtain ⟨xs,q⟩ := st
  simp only [update, Option.bind_eq_bind] at h
  split at h
  · cases h; simp
  · split at h
    · contradiction
    cases h
    exact ⟨(List.length_filter_le _ xs).trans (Nat.le_add_right _ _), by simp⟩
  · split at h
    · cases h; simp
    split at h
    · cases h; simp
    cases plt with
    | none => contradiction
    | some pair =>
      obtain ⟨_, _⟩ := pair
      simp only [Option.bind_some] at h
      split at h
      · cases h; simp
      contradiction

noncomputable def execute (m : Machine) (plt : LazyTable) : List Own → ActualRows → Result (Option ActualRows)
  | [], st => ok (some st)
  | o :: os, st => do
    let p ← generate m o
    let edited ← applySlot m plt o p.1 st
    match edited with
    | none => ok none
    | some next => execute m plt os next

theorem retellEq (m : Machine) (plt : LazyTable) (os : List Own) (st : ActualRows)
    (room : SlotRoom os st.1) (cap : TableRoom plt)
    (space : st.2.bytes.val.length + os.length ≤ Std.Usize.max) :
    execute m plt os st ⦃ out => out.map view = retell m plt os (view st) ⦄ := by
  induction os generalizing st with
  | nil => cases st; simp [execute, retell]
  | cons o os ih =>
    obtain ⟨slots,len⟩ := room
    rw [List.length_cons] at len space
    have limit := payloadLength m o
    simp only [execute, payloadEq m o (slots _ List.mem_cons_self), bind_ok, retell]
    apply WP.spec_bind (slotEq m plt o (payload m o).1 st (by omega) cap (by omega))
    intro out eq
    rw [← eq]
    cases out with
    | none => simp
    | some next =>
      obtain ⟨rows, writes⟩ := growth _ _ _ _ _ _ eq.symm
      simp only [view, queueLength] at rows writes
      exact ih next ⟨fun x hx => slots _ (List.mem_cons_of_mem _ hx), by omega⟩ (by omega)

#print axioms retellEq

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

structure Settings where
  machine : Machine
  template : Bool
  relax : Bool
  threadSlot : Std.U64 → Bool
  refills : Refills.Plan

structure Plan extends Settings where
  plt : Directory.Plt
  dynsym : Option Dynsym.Table
  exports : Option (Gnu.Plan dynsym)

-- Check the same arithmetic and selection hypotheses as before, now
-- against the tables found in the current file.
def exportPlan (parts : Directory.Parts) (patch : Candidates.Patch) :
    Option (Gnu.Plan parts.dynsym) := do
  let strings ← parts.strings
  let table ← parts.hash
  let request : Candidates.Request := ⟨patch,strings⟩
  if wide : 2^36 ≤ Std.Usize.max then
    if valid : (Gnu.inputs parts.dynsym request table).isSome then
      let raw := (Gnu.inputs parts.dynsym request table).get valid
      if success : (Candidates.spec raw).isSome then
        let out := (Candidates.spec raw).get success
        if checks : Selection.Checks out then
          some ⟨request,table,wide,valid,success,checks⟩
        else none
      else none
    else none
  else none

def requested (parts : Directory.Parts) (patch : Option Candidates.Patch) :=
  if parts.symbolHeader.isSome then patch else none

def resolve (settings : Settings) (patch : Option Candidates.Patch) (parts : Directory.Parts) :
    Option Plan :=
  match requested parts patch with
  | none => some ⟨settings,parts.plt,parts.dynsym,none⟩
  | some change => (exportPlan parts change).map fun p => ⟨settings,parts.plt,parts.dynsym,some p⟩

def Plan.index (p : Plan) := p.exports.map fun e => Selection.spec e.base.selected

noncomputable def buildIndex (p : Plan) : Result (Option (Slice Std.U32)) := do
  match p.exports with
  | none => ok none
  | some inputs => do
    let result ← Gnu.build inputs
    match result with
    | none => fail .panic
    | some plan => do
      let index ← Selection.build plan
      ok (some index)

theorem buildIndexEq (p : Plan) : buildIndex p = ok p.index := by
  unfold buildIndex Plan.index
  cases p.exports with
  | none => rfl
  | some e => simp [Gnu.ready e, Selection.buildEq e.base.selected]

def Plan.own (p : Plan) := Refills.spec p.refills

def Plan.withdrawn (p : Plan) := (p.exports.map fun e => e.base.selected.imports.gone).getD []

noncomputable def withdrawn (p : Plan) : Result (List Std.U32) := do
  match p.exports with
  | none => ok []
  | some e => do
    let result ← Gnu.build e
    match result with
    | none => fail .panic
    | some plan => do
      let found ← Selection.collect (plan.hash.map Prod.fst) plan.symbols.val 0 {}
      match found with
      | none => fail .panic
      | some imports => ok imports.gone

theorem withdrawnEq (p : Plan) : withdrawn p = ok p.withdrawn := by
  unfold withdrawn Plan.withdrawn
  cases p.exports with
  | none => rfl
  | some e => simp [Gnu.ready e, Selection.selected e.base.selected]

def Plan.plain (p : Plan) := p.index.isNone && !p.template

def Plan.symbolSection (p : Plan) := Dynsym.sectionAt (Dynsym.forFilter p.dynsym)

def keep (p : Plan) (gone : Std.U64 → Bool) (r : Rela) : Bool :=
  let unread := p.template && p.relax && decide (r.kind = (layout p.machine).2.1) &&
    decide (r.sym ≠ 0#u32) && (p.symbolSection r.sym).any (· != 0#u32) && !p.threadSlot r.offset
  !gone r.offset && !(p.index.isSome && p.withdrawn.contains r.sym) && !unread

def rowTest (p : Plan) (symbols : List Candidates.Symbol) (removed : List Std.U32)
    (gone : Std.U64 → Bool) (r : Rela) : Result Bool :=
  keep_row (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _) r
    (present p.index.isSome) ⟨present p.template⟩ p.relax (layout p.machine).2.1
    (fun x => ok (gone x)) (fun x => ok (removed.contains x))
    (fun x => ok ((Dynsym.sectionAt symbols x).map decode.Sym.mk)) (fun x => ok (p.threadSlot x))

theorem rowTestEq (p : Plan) (gone : Std.U64 → Bool) (r : Rela) :
    rowTest p (Dynsym.forFilter p.dynsym) p.withdrawn gone r = ok (keep p gone r) := by
  simp only [rowTest, keep_row]
  simp only [keep_row.closure, keep_row.closure_1,
    keep_row.closure_2.Insts.CoreOpsFunctionFnTupleShared11RelaBool.call,
    keep_row.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call,
    keep_row.closure_1.Insts.CoreOpsFunctionFnTupleShared6RelaBool.call,
    core.option.Option.is_some_and, BuiltinFn,
    keep_row.closure.closure.Insts.CoreOpsFunctionFnOnceTupleTupleBool.call_once,
    keep_row.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleSymBool.call_once, keep, Plan.symbolSection]
  cases hg : gone r.offset <;> cases hi : p.index.isSome <;> cases ht : p.template <;>
    simp [present, core.option.Option.is_some, hg]
  all_goals by_cases h : r.sym ∈ p.withdrawn <;> cases p.relax <;> simp [h]
  all_goals cases Dynsym.sectionAt (Dynsym.forFilter p.dynsym) r.sym <;> simp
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

def prepare (p : Plan) (plt : LazyTable) (kept new : List Rela) (prior : Queue) : Option Rows := do
  let slots ← p.own
  let (xs, q) ← retell p.machine plt slots (kept, prior)
  let all := xs ++ new
  match p.index with
  | none => some (all, q)
  | some indices => (rename indices all).map (·, q)

noncomputable def rebuild (p : Plan) (plt : LazyTable) (kept new : List Rela) (w : Writes) :
    Result (Option ActualRows) := do
  let index ← buildIndex p
  let slots ← Refills.build p.refills
  let out ← match slots with
    | none => ok none
    | some os => execute p.machine plt os (kept, w)
  match out with
  | none => ok none
  | some (xs, q) =>
    let all := xs ++ new
    let keptRows ← select (keep_symbol index) all
    match index with
    | none => ok (some (keptRows, q))
    | some indices =>
      let rows ← renumber indices keptRows
      ok (rows.map (·, q))

theorem rebuildEq (p : Plan) (plt : LazyTable) (kept new : List Rela) (w : Writes)
    (room : SlotRoom (p.own.getD []) kept) (cap : TableRoom plt)
    (space : w.bytes.val.length + (p.own.getD []).length ≤ Std.Usize.max) :
    rebuild p plt kept new w ⦃ out => out.map view = prepare p plt kept new (queue w) ⦄ := by
  have requests : Refills.build p.refills = ok p.own := Refills.buildEq _
  simp only [rebuild, buildIndexEq, prepare, requests, bind_ok]
  cases slots : p.own with
  | none => simp
  | some os =>
    rw [slots] at room space
    obtain ⟨res, run, eq⟩ := returned (retellEq p.machine plt os (kept, w) room cap space)
    simp only [view] at eq
    simp only [run, bind_ok, Option.bind_eq_bind, Option.bind_some, ← eq]
    cases res with
    | none => simp
    | some st =>
      obtain ⟨rs, q⟩ := st
      cases p.index with
      | none =>
        have filt := selectEq (keep_symbol none) (fun _ => true) (keepSymbolEq none) (rs ++ new)
        simp [filt, view]
      | some i =>
        have filt : select (keep_symbol (some i)) (rs ++ new) = ok (retain i (rs ++ new)) :=
          selectEq _ _ (keepSymbolEq (some i)) _
        simp [filt, renameEq, view]
        cases rename i (rs ++ new) <;> rfl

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

-- Exercise the path from ELF header bytes to a checked export plan.
-- Section 1 links to 2. Only section 4 names sections. There is a
-- second dynsym and a second .gnu.hash after the extended index table.
namespace DirectoryTests

def record (label kind off size link : Nat) :=
  octets 4 label ++ octets 4 kind ++ octets 16 0 ++ octets 8 off ++
    octets 8 size ++ octets 4 link ++ octets 20 0

private def file (extended : Bool) (link hashPos symPos : Nat) : Names.Text :=
  let header := [127,69,76,70,2,1] ++ octets 34 0 ++ octets 8 144 ++ octets 10 0 ++
    octets 2 64 ++ octets 2 (if extended then 0 else 8) ++ octets 2 (if extended then 65535 else 4)
  let payload := [0,46,103,110,117,46,104,97,115,104,0] ++ [0,97,0] ++ octets 24 0 ++
    [2,0,1,0] ++ octets 4 2 ++ octets 4 1 ++ octets 4 1 ++ octets 4 5 ++ octets 22 0
  let directory := record 0 0 0 8 4 ++ record 255 11 symPos 24 link ++ record 0 3 75 3 0 ++
    record 1 0x6ffffff6 hashPos 32 0 ++ record 0 3 64 11 0 ++ record 0 18 102 4 0 ++
    record 0 11 78 24 2 ++ record 1 0x6ffffff6 106 32 0
  let data := (header ++ payload ++ directory).map (scalar (ty := .U8))
  if h : data.length ≤ Std.Usize.max then Slice.from data h else Slice.from [] (by scalar_tac)

private def patch : Candidates.Patch :=
  ⟨[],0#usize,[],[],[],[],none,Slice.from [] (by scalar_tac)⟩

private def accepts (s : Names.Text) :=
  (Directory.expected s).any fun p => (exportPlan p patch).isSome

#guard accepts (file false 2 106 78)
#guard accepts (file true 2 106 78)
#guard ((Directory.expected (file true 2 106 78)).bind (·.strings)).map Slice.val ==
  some [0#u8,97#u8,0#u8]
#guard ((Directory.expected (file true 2 106 78)).bind (·.dynsym)).bind
    (fun t => t.extended.map Slice.val) == some [2#u8,0#u8,1#u8,0#u8]
#guard !(accepts (file true 99 106 78))
#guard !(accepts (file true 2 9999 78))
#guard !(accepts (file true 2 106 9999))
-- A queued change to sh_link affects the next read. Changing the first
-- byte of ".gnu.hash" hides both matching headers. With no exports,
-- an absent table is allowed even though an unreadable one was rejected.
#guard !(accepts (Replay.save (file true 2 106 78) [(144+64+40,[99])]))
#guard accepts (Replay.save (file true 2 9999 78) [(65,[0])])
#guard ((Directory.expected (Replay.save (file false 2 106 78) [(144+128+4,[8])])).bind
  (·.strings)).map Slice.val == some []
#guard (Directory.expected (Slice.from (List.replicate 64 0#u8) (by simp; scalar_tac))).any
  (fun p => p.dynsym.isNone && p.strings.isNone && p.hash.isSome)

end DirectoryTests
end Relr.Extracted.Changes
