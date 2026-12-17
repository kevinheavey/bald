import RelrNames

/-! Construct the import inputs and export candidates for a symbol rebuild.
Project symbols onto the fields consulted by relocation renumbering.
Finite name sets and maps are represented by lists. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes.Candidates
open decode Names InPlace

abbrev Symbol := ImportSymbol × Std.U32

/-- Results of the optional fast lookup in the image's GNU hash table.
The retired name at an index is available only for a changed definition. -/
structure Cache where
  first : Std.Usize
  hashes : Slice Std.U32
  retired : List (Std.Usize × Text)
  existing : List Text

structure Patch where
  unimported : List Text
  imported : Std.Usize
  retired : List Text
  unexported : List Text
  unused : List Text
  defined : List Text
  added : Option (List Text)
  numbered : Slice Text

structure Request extends Patch where
  strings : Text

structure Source extends Request where
  symbols : Slice Symbol

structure Inputs extends Source where
  header : Option (Std.U32 × Std.U32)
  cache : Option Cache

def has (xs : List Text) (key : Text) := xs.any fun x => x.val == key.val

def known (p : Inputs) (i : Std.Usize) : Option (Std.U32 × Option Text) := do
  let cache ← p.cache
  if i.val < cache.first.val then none
  else
    let h ← cache.hashes.val[i.val - cache.first.val]?
    some (h, (cache.retired.find? fun x => x.1 == i).map Prod.snd)

def keep (p : Inputs) (t : Text) :=
  !has p.unexported t &&
    !(has p.retired t && !has p.defined t && p.added.isSome && has p.unused t)

def keepRust (p : Inputs) (t : Text) :=
  keep_export (has p.unexported t) (has p.retired t) (if has p.defined t then some () else none)
    p.added.isSome (has p.unused t)

theorem keepEq (p : Inputs) (t : Text) : keepRust p t = ok (keep p t) := by
  unfold keepRust keep keep_export
  cases has p.unexported t <;> cases has p.retired t <;> cases has p.defined t <;>
    cases p.added.isSome <;> cases has p.unused t <;> rfl

structure State where
  sources : List Selection.Source := []
  candidates : List decode.Entry := []
  present : List Text := []

def State.old (st : State) (i : Std.Usize) (h : Std.U32) :=
  { st with candidates := ⟨none,some i,h⟩ :: st.candidates }

def original (p : Inputs) (st : State) (i : Std.Usize) (t : Option Text) : Option State :=
  match known p i with
  | some (h, none) => some (st.old i h)
  | some (h, some key) => some (if keep p key then st.old i h else st)
  | none => do
    let key ← t
    let seen := { st with present := key :: st.present }
    some (if keep p key then seen.old i (hash key.val) else seen)

noncomputable def originalRust (p : Inputs) (st : State) (i : Std.Usize) (t : Option Text) :
    Result (Option State) := do
  match known p i with
  | some (h, none) => ok (some (st.old i h))
  | some (h, some key) => do
    let stays ← keepRust p key
    ok (some (if stays then st.old i h else st))
  | none =>
    match t with
    | none => ok none
    | some key => do
      let h ← gnu_hash key
      let stays ← keepRust p key
      let seen := { st with present := key :: st.present }
      ok (some (if stays then seen.old i h else seen))

theorem originalEq (p : Inputs) (st : State) (i : Std.Usize) (t : Option Text) :
    originalRust p st i t = ok (original p st i t) := by
  unfold originalRust original
  cases known p i with
  | none => cases t <;> simp [hashEq, keepEq]
  | some pair =>
    obtain ⟨h,o⟩ := pair
    cases o <;> simp [keepEq]

def inspect (p : Inputs) (st : State) (i : Std.Usize) (s : Symbol) : Option State :=
  let t := Names.read p.strings s.2
  let withdrawn := t.map (has p.unimported)
  let next := { st with sources := (s.1,withdrawn) :: st.sources }
  match Selection.decision s.1 i (p.header.map Prod.fst) none withdrawn with
  | .Err _ => none
  | .Ok .Export => original p next i t
  | .Ok _ => some next

noncomputable def inspectRust (p : Inputs) (st : State) (i : Std.Usize) (s : Symbol) :
    Result (Option State) := do
  let t ← string p.strings s.2
  let withdrawn := t.map (has p.unimported)
  let next := { st with sources := (s.1,withdrawn) :: st.sources }
  let action ← classify s.1 i (p.header.map Prod.fst) none withdrawn
  match action with
  | .Err _ => ok none
  | .Ok .Export => originalRust p next i t
  | .Ok _ => ok (some next)

theorem inspectEq (p : Inputs) (st : State) (i : Std.Usize) (s : Symbol) :
    inspectRust p st i s = ok (inspect p st i s) := by
  simp only [inspectRust, readEq, Selection.classifyEq, bind_ok, inspect]
  cases Selection.decision s.1 i (p.header.map Prod.fst) none ((Names.read p.strings s.2).map (has p.unimported)) with
  | Err => rfl
  | Ok action => cases action <;> simp [originalEq]

def position (p : Inputs) (key : Text) :=
  let n := p.numbered.val.findIdx fun t => t.val == key.val
  if n < p.numbered.val.length then some (idx n) else none

def State.add (st : State) (key : Text) (numbered : Option Std.Usize) (h : Std.U32) :=
  { st with candidates := ⟨numbered,none,h⟩ :: st.candidates, present := key :: st.present }

def append (p : Inputs) (st : State) (key : Text) :=
  if p.added.any (fun xs => has xs key) && !p.cache.any (fun c => has c.existing key) && !has st.present key
  then st.add key (position p key) (hash key.val)
  else st

noncomputable def appendRust (p : Inputs) (st : State) (key : Text) : Result State := do
  let fresh ← add_export (p.added.any fun xs => has xs key) (p.cache.any fun c => has c.existing key)
    (!has st.present key)
  if fresh then
    let h ← gnu_hash key
    ok (st.add key (position p key) h)
  else ok st

theorem appendEq (p : Inputs) (st : State) (key : Text) :
    appendRust p st key = ok (append p st key) := by
  unfold appendRust append add_export
  cases p.added.any (fun xs => has xs key) <;> cases p.cache.any (fun c => has c.existing key) <;>
    cases has st.present key <;> simp [hashEq]

#print axioms inspectEq
#print axioms appendEq

def originals (p : Inputs) : List Symbol → Nat → State → Option State
  | [], _, st => some st
  | s :: ss, i, st => (inspect p st (idx i) s).bind (originals p ss (i+1))

noncomputable def runOriginals (p : Inputs) : List Symbol → Nat → State → Result (Option State)
  | [], _, st => ok (some st)
  | s :: ss, i, st => do
    let next ← inspectRust p st (idx i) s
    match next with
    | none => ok none
    | some updated => runOriginals p ss (i+1) updated

theorem originalsEq (p : Inputs) (ss : List Symbol) (i : Nat) (st : State) :
    runOriginals p ss i st = ok (originals p ss i st) := by
  induction ss generalizing i st with
  | nil => rfl
  | cons s ss ih =>
    simp only [runOriginals, inspectEq, bind_ok, originals]
    cases inspect p st (idx i) s with
    | none => rfl
    | some updated => exact ih _ _

noncomputable def additions (p : Inputs) : List Text → State → Result State
  | [], st => ok st
  | t :: ts, st => do
    let next ← appendRust p st t
    additions p ts next

theorem additionsEq (p : Inputs) (ts : List Text) (st : State) :
    additions p ts st = ok (ts.foldl (append p) st) := by
  induction ts generalizing st with
  | nil => rfl
  | cons t ts ih => simp [additions, appendEq, ih]

def pack (p : Inputs) (st : State) : Option Selection.Inputs :=
  if h : st.sources.reverse.length ≤ Std.Usize.max ∧ st.candidates.reverse.length ≤ Std.Usize.max then
    some { symbols := Slice.from st.sources.reverse h.1, numbered := p.numbered.len,
           added := p.imported, entries := Slice.from st.candidates.reverse h.2, hash := p.header }
  else none

def spec (p : Inputs) : Option Selection.Inputs := do
  let st ← originals p p.symbols.val 0 {}
  pack p (p.defined.foldl (append p) st)

noncomputable def build (p : Inputs) : Result (Option Selection.Inputs) := do
  let prior ← runOriginals p p.symbols.val 0 {}
  match prior with
  | none => ok none
  | some st => do
    let out ← additions p p.defined st
    ok (pack p out)

theorem buildEq (p : Inputs) : build p = ok (spec p) := by
  simp only [build, originalsEq, bind_ok, spec]
  cases originals p p.symbols.val 0 {} <;> simp [additionsEq]

#print axioms buildEq


private def Bounded (p : Inputs) (e : decode.Entry) :=
  (∀ j, e.old = some j → j.val < p.symbols.val.length) ∧
  (∀ j, e.numbered = some j → j.val < p.numbered.val.length)

private def Good (p : Inputs) (n : Nat) (st : State) :=
  st.sources.length = n ∧ ∀ e ∈ st.candidates, Bounded p e

private theorem oldGood {p : Inputs} {n : Nat} {st : State} {i : Std.Usize}
    (okSt : Good p n st) (lt : i.val < p.symbols.val.length) (h : Std.U32) :
    Good p n (st.old i h) := by
  refine ⟨okSt.1, ?_⟩
  simp only [State.old, List.mem_cons]
  rintro e (rfl | prev)
  · simp [Bounded, lt]
  · exact okSt.2 e prev

private theorem originalGood {p : Inputs} {n : Nat} {st out : State} {i : Std.Usize} {t : Option Text}
    (okSt : Good p n st) (lt : i.val < p.symbols.val.length) (run : original p st i t = some out) :
    Good p n out := by
  unfold original at run
  split at run
  · cases run
    exact oldGood okSt lt _
  · split at run <;> cases run
    · exact oldGood okSt lt _
    · exact okSt
  · cases t with
    | none => contradiction
    | some key =>
      simp only [Option.bind_eq_bind, Option.bind_some] at run
      split at run <;> cases run
      · exact oldGood okSt lt _
      · exact okSt

private theorem inspectGood {p : Inputs} {n : Nat} {st out : State} {s : Symbol}
    (okSt : Good p n st) (lt : n < p.symbols.val.length) (run : inspect p st (idx n) s = some out) :
    Good p (n+1) out := by
  have bound : (idx n).val < p.symbols.val.length := by
    rw [idxVal n (lt.le.trans p.symbols.property)]
    exact lt
  have push (w : Option Bool) : Good p (n+1) { st with sources := (s.1,w) :: st.sources } :=
    ⟨by simp [okSt.1], okSt.2⟩
  unfold inspect at run
  dsimp only at run
  split at run
  · contradiction
  · exact originalGood (push _) bound run
  · cases run
    exact push _

private theorem allOld (p : Inputs) (ss : List Symbol) (n : Nat) (st out : State)
    (okSt : Good p n st) (len : n + ss.length = p.symbols.val.length)
    (run : originals p ss n st = some out) : Good p p.symbols.val.length out := by
  induction ss generalizing st n with
  | nil =>
    simp [originals] at run
    subst out
    rw [show p.symbols.val.length = n by simpa using len.symm]
    exact okSt
  | cons s ss ih =>
    rw [List.length_cons] at len
    rw [originals, Option.bind_eq_some_iff] at run
    obtain ⟨next,step,tail⟩ := run
    exact ih (n+1) next (inspectGood okSt (by omega) step) (by omega) tail

private theorem allNew (p : Inputs) (ts : List Text) (st : State)
    (okSt : Good p p.symbols.val.length st) :
    Good p p.symbols.val.length (ts.foldl (append p) st) := by
  induction ts generalizing st with
  | nil => exact okSt
  | cons key ts ih =>
    rw [List.foldl_cons]
    apply ih
    unfold append
    split
    · refine ⟨okSt.1, ?_⟩
      simp only [State.add, List.mem_cons]
      rintro e (rfl | prev)
      · constructor
        · simp
        · intro j eq
          simp only [position] at eq
          split at eq
          · rename_i h
            cases eq
            rw [idxVal _ (h.le.trans p.numbered.property)]
            exact h
          · contradiction
      · exact okSt.2 e prev
    · exact okSt

private theorem bounds (p : Inputs) (out : Selection.Inputs) (run : spec p = some out) :
    Indices.Valid decode.Entry.old out.ordered.val out.symbols.val.length ∧
    Indices.Valid decode.Entry.numbered out.ordered.val out.numbered.val := by
  unfold spec at run
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨prior,old,packed⟩ := run
  have good := allOld p _ 0 {} prior (by simp [Good]) (by simp) old
  have final := allNew p p.defined prior good
  have mem (x : decode.Entry) (h : x ∈ out.ordered.val) : x ∈ out.entries.val := by
    unfold Selection.Inputs.ordered at h
    split at h
    · exact h
    · simpa [Selection.sorted] using h
  have src : out.symbols.val.length = p.symbols.val.length ∧
      ∀ e ∈ out.entries.val, Bounded p e := by
    unfold pack at packed
    split at packed
    · cases packed
      simpa [Good] using final
    · contradiction
  rw [src.1]
  have count : out.numbered.val = p.numbered.val.length := by
    unfold pack at packed
    split at packed
    · cases packed
      simp
    · contradiction
  rw [count]
  exact ⟨fun e h => (src.2 e (mem e h)).1, fun e h => (src.2 e (mem e h)).2⟩

/-- The replay theorem consumes a successful export rebuild with valid
header and index arithmetic. The candidate list itself is computed. -/
structure Plan where
  raw : Inputs
  success : (spec raw).isSome
  checks : Selection.Checks ((spec raw).get success)

def Plan.selected (p : Plan) : Selection.Plan :=
  have fit := bounds p.raw ((spec p.raw).get p.success) (by simp)
  ⟨(spec p.raw).get p.success, p.checks, fit.1, fit.2⟩

theorem ready (p : Plan) : build p.raw = ok (some p.selected.toInputs) := by
  rw [buildEq, Plan.selected]
  simp

-- Test both name sources. A removed old name stays in the set of
-- observed names, and a repeated new definition gets one entry.
private def a : Text := Slice.from [97#u8] (by scalar_tac)
private def b : Text := Slice.from [98#u8] (by scalar_tac)
private def c : Text := Slice.from [99#u8] (by scalar_tac)
private def sample : Inputs :=
  { strings := Slice.from [0#u8,97#u8,0#u8,98#u8,0#u8,99#u8] (by scalar_tac)
    symbols := Slice.from [(⟨0#u32,0#u64⟩,0#u32), (⟨1#u32,0#u64⟩,1#u32),
      (⟨1#u32,0#u64⟩,3#u32)] (by scalar_tac)
    header := some (1#u32,2#u32)
    cache := none
    unimported := []
    imported := 0#usize
    retired := [b]
    unexported := [a]
    unused := [b]
    defined := [a,b,c,c]
    added := some [a,b,c]
    numbered := Slice.from [a,c,c] (by scalar_tac) }

private def summary (p : Inputs) := (spec p).map fun outcome =>
  outcome.entries.val.map fun e => (e.old.map UScalar.val, e.numbered.map UScalar.val, e.hash.val)

#guard summary sample == some [(some 2,none,177671), (none,some 1,177672)]
#guard summary { sample with defined := [c] } == some [(none,some 1,177672)]
#guard (Names.read sample.strings 5#u32).isNone
#guard (Names.read sample.strings 6#u32).isNone
#guard (Names.read sample.strings 99#u32).isNone

private def cached : Cache :=
  { first := 1#usize, hashes := Slice.from [42#u32,43#u32] (by scalar_tac)
    retired := [(1#usize,a)], existing := [a,b] }

#guard summary { sample with strings := Slice.from [0#u8] (by scalar_tac) } == none
#guard summary { sample with strings := Slice.from [0#u8] (by scalar_tac), cache := some cached } ==
  some [(some 2,none,43), (none,some 1,177672)]

end Relr.Extracted.Changes.Candidates
