import RelrIndex

/-! Choose which original imports survive and sort the export candidates
by GNU hash bucket before assigning their final symbol numbers. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes.Selection
open decode Reader InPlace Edit

private abbrev byBucket := order_exports.closure.Insts.CoreOpsFunctionFnMutTupleShared2EntryU32

def sorted (s : Slice decode.Entry) (n : Std.U32) : Slice decode.Entry :=
  Slice.from (s.val.mergeSort fun x y => decide (x.hash.val % n.val ≤ y.hash.val % n.val)) (by simp)

theorem orderEq (s : Slice decode.Entry) (n : Std.U32) (nz : n.val ≠ 0) :
    order_exports s n = ok (sorted s n) := by
  have rule (x : decode.Entry) :
      byBucket.call_mut n x = ok (bucketKey byBucket n x,n) ∧
      (bucketKey byBucket n x).val = x.hash.val % n.val := by
    obtain ⟨v, run, val⟩ := returned (UScalar.rem_spec x.hash nz)
    have h : byBucket.call_mut n x = ok (v,n) := by
      simp [order_exports.closure.Insts.CoreOpsFunctionFnMutTupleShared2EntryU32.call_mut, run]
    have ex : ∃ k, byBucket.call_mut n x = ok (k,n) := ⟨v,h⟩
    have eq : bucketKey byBucket n x = v := by
      rw [bucketKey, dite_eq_left ex]
      simpa using ex.choose_spec.symm.trans h
    rw [eq]
    exact ⟨h,val⟩
  have pureKey := fun x => (rule x).1
  have value := fun x => (rule x).2
  unfold byBucket at pureKey value
  simp only [order_exports, alloc.slice.Slice.sort_by_key, RelrSort.sort, relrBucketSort,
    value, sorted]
  split
  · rfl
  · rename_i bad
    exact False.elim (bad ⟨rfl,pureKey⟩)

#print axioms orderEq

private theorem mixed :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "the image's .dynsym has an import among its exports") =
      ok "the image's .dynsym has an import among its exports" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "the image's .dynsym has an import among its exports" := by rw [← he]; decide +kernel
  rw [h]

private theorem malformed :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "an imported name is malformed") =
      ok "an imported name is malformed" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "an imported name is malformed" := by rw [← he]; decide +kernel
  rw [h]

def canonical (s : ImportSymbol) (i : Std.Usize) (first : Option Std.U32) :=
  s.value != 0#u64 && first.any (fun n => decide (n.val ≤ i.val))

def decision (s : ImportSymbol) (i : Std.Usize) (first : Option Std.U32)
    (hashed : Option Std.Usize) (withdrawn : Option Bool) : core.result.Result Import String :=
  if s.shndx = 0#u32 ∧ !canonical s i first then
    if hashed.isSome then .Err "the image's .dynsym has an import among its exports"
    else match withdrawn with
      | none => .Err "an imported name is malformed"
      | some goes => if i != 0#usize && goes then .Ok (.Gone (UScalar.cast .U32 i)) else .Ok (.Stay i)
  else .Ok .Export

theorem classifyEq (s : ImportSymbol) (i : Std.Usize) (first : Option Std.U32)
    (hashed : Option Std.Usize) (withdrawn : Option Bool) :
    classify s i first hashed withdrawn = ok (decision s i first hashed withdrawn) := by
  have can : (if s.value != 0#u64 then core.option.Option.is_some_and
      classify.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool first i else ok false) =
      ok (canonical s i first) := by
    cases first <;> simp [core.option.Option.is_some_and, canonical,
      classify.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once, lift]
    split <;> simp [*]
  have zero : core.convert.num.FromU32U16.from SHN_UNDEF = 0#u32 := by rw [SHN_UNDEF]; rfl
  simp only [classify, can, lift, zero, bind_ok, decision]
  by_cases sh : s.shndx = 0#u32 <;> simp [sh]
  cases canonical s i first <;> simp
  cases hashed <;> simp [mixed]
  cases withdrawn <;> simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, malformed]
  split_ifs <;> simp_all

#print axioms classifyEq

abbrev Source := ImportSymbol × Option Bool
structure Imports where
  hashed : Option Std.Usize := none
  stay : List Std.Usize := []
  gone : List Std.U32 := []

def record (st : Imports) (i : Std.Usize) : core.result.Result Import String → Option Imports
  | .Err _ => none
  | .Ok .Export => some { st with hashed := st.hashed.or (some i) }
  | .Ok (.Stay old) => some { st with stay := old :: st.stay }
  | .Ok (.Gone old) => some { st with gone := old :: st.gone }

def scan (first : Option Std.U32) : List Source → Nat → Imports → Option Imports
  | [], _, st => some { st with stay := st.stay.reverse, gone := st.gone.reverse }
  | (s, withdrawn) :: xs, i, st =>
    (record st (idx i) (decision s (idx i) first st.hashed withdrawn)).bind (scan first xs (i+1))

def collect (first : Option Std.U32) : List Source → Nat → Imports → Result (Option Imports)
  | [], _, st => ok (some { st with stay := st.stay.reverse, gone := st.gone.reverse })
  | (s, withdrawn) :: xs, i, st => do
    let action ← classify s (idx i) first st.hashed withdrawn
    match record st (idx i) action with
    | none => ok none
    | some next => collect first xs (i+1) next

theorem collectEq (first : Option Std.U32) (xs : List Source) (i : Nat) (st : Imports) :
    collect first xs i st = ok (scan first xs i st) := by
  induction xs generalizing i st with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨s,w⟩ := entry
    simp only [collect, scan, classifyEq, bind_ok]
    cases record st (idx i) (decision s (idx i) first st.hashed w) with
    | none => rfl
    | some next => exact ih _ next

#print axioms collectEq

private theorem stayIndex (s : ImportSymbol) (i : Std.Usize) (first : Option Std.U32)
    (hashed : Option Std.Usize) (withdrawn : Option Bool) (j : Std.Usize)
    (h : decision s i first hashed withdrawn = .Ok (.Stay j)) : j = i := by
  unfold decision at h
  split at h
  · split at h
    · contradiction
    cases withdrawn with
    | none => contradiction
    | some b =>
      simp only at h
      split at h <;> cases h
      rfl
  · cases h

private theorem bounded (first : Option Std.U32) (xs : List Source) (i : Nat) (st out : Imports)
    (room : i + xs.length ≤ Std.Usize.max) (prev : ∀ x ∈ st.stay, x.val < i)
    (run : scan first xs i st = some out) : ∀ x ∈ out.stay, x.val < i + xs.length := by
  induction xs generalizing i st with
  | nil =>
    simp [scan] at run
    subst out
    simpa using prev
  | cons e xs ih =>
    obtain ⟨s,w⟩ := e
    rw [List.length_cons] at room ⊢
    rw [scan, Option.bind_eq_some_iff] at run
    obtain ⟨next,step,tail⟩ := run
    rw [show i + (xs.length + 1) = i + 1 + xs.length by omega]
    refine ih (i+1) next (by omega) ?_ tail
    cases action : decision s (idx i) first st.hashed w with
    | Err => simp [action,record] at step
    | Ok choice =>
      cases choice with
      | Export | Gone =>
        simp [action,record] at step
        subst next
        exact fun x hx => Nat.lt_succ_of_lt (prev x hx)
      | Stay j =>
        have eq := stayIndex _ _ _ _ _ _ action
        simp [action,record] at step
        subst next
        simp only [List.mem_cons]
        rintro x (rfl | hx)
        · rw [eq,idxVal i (by omega)]
          omega
        · exact Nat.lt_succ_of_lt (prev x hx)

structure Inputs where
  symbols : Slice Source
  numbered : Std.Usize
  added : Std.Usize
  entries : Slice decode.Entry
  hash : Option (Std.U32 × Std.U32)

def Inputs.selection (p : Inputs) := scan (p.hash.map Prod.fst) p.symbols.val 0 {}
def Inputs.imports (p : Inputs) := p.selection.getD {}
def Inputs.ordered (p : Inputs) :=
  match p.hash with
  | none => p.entries
  | some (_, n) => sorted p.entries n

def Inputs.start (p : Inputs) := p.imports.stay.length + p.added.val

/-- Replay consumes successful plans. The hash header and source symbols
must describe a valid table, and the assigned numbers must fit. -/
structure Checks (p : Inputs) : Prop where
  valid : p.selection.isSome
  header : match p.hash with
    | none => p.entries.val = []
    | some (first,n) => n.val ≠ 0 ∧ first.val = (p.imports.hashed.getD p.symbols.len).val
  fits : p.symbols.val.length ≤ Std.U32.max
  sizeFit : p.start + p.ordered.val.length ≤ Std.Usize.max
  idsFit : p.start + p.ordered.val.length ≤ Std.U32.max
  space : p.symbols.val.length + p.added.val + p.numbered.val ≤ Std.Usize.max

-- The directory reader supplies concrete bytes on each replay step.
-- Decide the existing preconditions on the resulting selection.
instance (p : Inputs) : Decidable (Checks p) := by
  let header : Prop := match p.hash with
    | none => p.entries.val = []
    | some (first,n) => n.val ≠ 0 ∧ first.val = (p.imports.hashed.getD p.symbols.len).val
  haveI : Decidable header := by
    unfold header
    split
    · exact decidable_of_iff (p.entries.val.length = 0) List.length_eq_zero_iff
    · infer_instance
  apply decidable_of_iff (p.selection.isSome ∧ header ∧ p.symbols.val.length ≤ Std.U32.max ∧
    p.start + p.ordered.val.length ≤ Std.Usize.max ∧ p.start + p.ordered.val.length ≤ Std.U32.max ∧
    p.symbols.val.length + p.added.val + p.numbered.val ≤ Std.Usize.max)
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩, fun h =>
    ⟨h.valid,h.header,h.fits,h.sizeFit,h.idsFit,h.space⟩⟩

structure Plan extends Inputs where
  checks : Checks toInputs
  oldFit : Indices.Valid decode.Entry.old toInputs.ordered.val toInputs.symbols.val.length
  namesFit : Indices.Valid decode.Entry.numbered toInputs.ordered.val toInputs.numbered.val

theorem selected (p : Plan) :
    collect (p.hash.map Prod.fst) p.symbols.val 0 {} = ok (some p.imports) := by
  rw [collectEq]
  change ok p.selection = _
  have h := p.checks.valid
  unfold Inputs.imports
  cases he : p.selection <;> simp_all

theorem positions (p : Plan) : ∀ x ∈ p.imports.stay, x.val < p.symbols.val.length := by
  have h : p.selection = some p.imports := by
    have v := p.checks.valid
    unfold Inputs.imports
    cases he : p.selection <;> simp_all
  simpa using bounded (p.hash.map Prod.fst) p.symbols.val 0 {} p.imports
    (by simp) (by simp) h

def indices (p : Plan) : Indices.Inputs :=
  have size := p.checks.sizeFit
  have base := idxVal p.start (by omega)
  have le : p.imports.stay.length ≤ p.start := Nat.le_add_right _ _
  { count := p.symbols.len
    numbered := p.numbered
    stay := Slice.from p.imports.stay (by omega)
    base := idx p.start
    entries := p.ordered
    importsFit := by simp [base, le]
    survivorsFit := by simpa using positions p
    oldFit := by simpa using p.oldFit
    namesFit := p.namesFit
    sizeFit := by rw [base]; exact p.checks.sizeFit
    idsFit := by rw [base]; exact p.checks.idsFit
    space := by rw [base]; simpa [Inputs.start] using p.checks.space }

def spec (p : Plan) := Indices.spec (indices p)

noncomputable def build (p : Inputs) : Result (Slice Std.U32) := do
  let found ← collect (p.hash.map Prod.fst) p.symbols.val 0 {}
  match found with
  | none => fail .panic
  | some imports => do
    let ordered ← match p.hash with
      | none => ok p.entries
      | some (_,n) => order_exports p.entries n
    if room : imports.stay.length ≤ Std.Usize.max then
      let out ← symbol_indices p.symbols.len p.numbered (Slice.from imports.stay room)
        (idx (imports.stay.length + p.added.val)) ordered
      match out with
      | some v => ok v.deref
      | none => fail .panic
    else fail .panic

theorem buildEq (p : Plan) : build p.toInputs = ok (spec p) := by
  have order : (match p.hash with
    | none => ok p.entries
    | some (_,n) => order_exports p.entries n) = ok p.ordered := by
    have h := p.checks.header
    unfold Inputs.ordered
    cases he : p.hash with
    | none => rfl
    | some pair =>
      obtain ⟨f,n⟩ := pair
      rw [he] at h
      exact orderEq _ _ h.1
  have size := p.checks.sizeFit
  have le : p.imports.stay.length ≤ p.start := Nat.le_add_right _ _
  have room : p.imports.stay.length ≤ Std.Usize.max := by omega
  simp only [build, selected p, bind_ok, order, dite_eq_left room]
  exact Indices.buildEq (indices p)

#print axioms buildEq

-- Symbol zero survives a withdrawal. A nonzero, undefined PLT symbol
-- at the first hashed position starts the export region.
private def undef : Source := (⟨0#u32, 0#u64⟩, some true)
private def plt : Source := (⟨0#u32, 32#u64⟩, none)
private def sample (xs : List Source) :=
  (scan (some 2#u32) xs 0 {}).map fun st =>
    (st.stay.map UScalar.val, st.gone.map UScalar.val, st.hashed.map UScalar.val)

#guard sample [undef, undef, plt] == some ([0], [1], some 2)
#guard (sample [undef, undef, plt, undef]).isNone
#guard (sample [plt]).isNone

-- Three distinct hashes in bucket one must stay in input order.
private def candidates : Slice decode.Entry :=
  Slice.from ([5#u32,2#u32,1#u32,3#u32].map fun h => ⟨none,none,h⟩) (by simp; scalar_tac)
#guard (sorted candidates 2#u32).val.map (fun e => e.hash.val) == [2,5,1,3]
end Relr.Extracted.Changes.Selection
