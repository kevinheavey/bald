import RelrHashTable

/-! Search a GNU hash bucket. An outer none requests a full scan.
A successful search returns either no symbol or one unambiguous index. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Changes.Gnu
open decode Names Reader InPlace

def bucketsAt (h : Shape) := 16 + h.filter_words.val * 8
def chainAt (h : Shape) (i : Nat) :=
  bucketsAt h + h.buckets.val * 4 + (i - h.first.val) * 4

def next (v : Std.U32) (i : Std.Usize) :=
  if v &&& 1#u32 = 0#u32 then i.wrapping_add 1#usize else 0#usize

abbrev Found := Option Std.Usize
abbrev Step := ControlFlow (Std.Usize × Found) (Option Found)

def step (w : Std.Usize → Option Std.U32) (s : Std.Usize → Option Bool)
    (first : Std.Usize) (wanted : Std.U32) (i : Std.Usize) (found : Found) : Step :=
  if i ≥ first ∧ i ≠ 0#usize then
    match w i, s i with
    | some v, some same =>
      if v ||| 1#u32 = wanted ||| 1#u32 ∧ same then
        if found.isSome then done none else cont (next v i, some i)
      else cont (next v i, found)
    | _, _ => done none
  else done (some found)

set_option linter.unusedSimpArgs false in
theorem stepEq (w : Std.Usize → Option Std.U32) (s : Std.Usize → Option Bool)
    (bound : ∀ i b, s i = some b → i.val < Std.Usize.max)
    (first : Std.Usize) (wanted : Std.U32) (i : Std.Usize) (found : Found) :
    walk_loop.body (BuiltinFn _ _) (BuiltinFn _ _) first wanted (fun j => ok (w j))
      (fun j => ok (s j)) i found = ok (step w s first wanted i found) := by
  simp [walk_loop.body, step, BuiltinFn, core.option.Try.branch,
    core.option.FromResidual.from_residual, core.option.Option.replace, lift]
  by_cases a : first.val ≤ i.val
  · by_cases b : i.val = 0
    · simp [b]
    simp [a,b]
    cases hw : w i <;> simp
    cases hs : s i <;> simp
    rename_i v same
    have plus := plusSize i 1#usize (by have := bound i same hs; simp; omega)
    cases same <;> cases found <;> simp [core.option.Option.is_some,next,plus.1] <;>
      split_ifs <;> rfl
  · simp [a]

def search (w : Std.Usize → Option Std.U32) (s : Std.Usize → Option Bool)
    (first : Std.Usize) (wanted : Std.U32) : Nat → Std.Usize → Found → Option Found
  | 0, i, found => match step w s first wanted i found with
    | done x => x
    | cont _ => none
  | fuel+1, i, found => match step w s first wanted i found with
    | done x => x
    | cont (j,f) => search w s first wanted fuel j f

-- A continuation consumes a real symbol and either advances or stops at zero.
private theorem progress (w : Std.Usize → Option Std.U32) (s : Std.Usize → Option Bool)
    (count : Nat) (fits : count ≤ Std.Usize.max) (bound : ∀ i b, s i = some b → i.val < count)
    (first : Std.Usize) (wanted : Std.U32) (i j : Std.Usize) (found f : Found)
    (h : step w s first wanted i found = cont (j,f)) :
    i.val ≠ 0 ∧ i.val < count ∧ (j.val = 0 ∨ j.val = i.val + 1) := by
  unfold step at h
  split at h <;> try contradiction
  rename_i live
  have nz : i.val ≠ 0 := by simpa using live.2
  cases hw : w i <;> cases hs : s i <;> simp [hw,hs] at h
  rename_i v same
  have cur := bound i same hs
  have inc := (plusSize i 1#usize (by simp; omega)).2
  have move : (next v i).val = 0 ∨ (next v i).val = i.val + 1 := by
    unfold next
    split <;> simp [inc]
  split_ifs at h <;> cases h <;> exact ⟨nz,cur,move⟩

theorem walkEq (w : Std.Usize → Option Std.U32) (s : Std.Usize → Option Bool)
    (count : Nat) (fits : count ≤ Std.Usize.max) (bound : ∀ i b, s i = some b → i.val < count)
    (first : Std.Usize) (wanted : Std.U32) (fuel : Nat) (i : Std.Usize) (found : Found)
    (room : i.val = 0 ∨ count ≤ i.val + fuel) :
    walk_loop (BuiltinFn _ _) (BuiltinFn _ _) i first wanted (fun j => ok (w j))
      (fun j => ok (s j)) found = ok (search w s first wanted fuel i found) := by
  have stepRun := stepEq w s (fun j b h => Nat.lt_of_lt_of_le (bound j b h) fits) first wanted
  induction fuel generalizing i found with
  | zero =>
    unfold walk_loop
    rw [loop.eq_1]
    simp only [stepRun,bind_ok,search]
    cases h : step w s first wanted i found with
    | done x => rfl
    | cont p =>
      obtain ⟨j,f⟩ := p
      have := progress w s count fits bound first wanted i j found f h
      omega
  | succ fuel ih =>
    unfold walk_loop at ih ⊢
    rw [loop.eq_1]
    simp only [stepRun,bind_ok,search]
    cases h : step w s first wanted i found with
    | done x => rfl
    | cont p =>
      obtain ⟨j,f⟩ := p
      have := progress w s count fits bound first wanted i j found f h
      simp only [stepRun] at ih
      exact ih j f (by omega)

#print axioms walkEq

def nameTest (p : Candidates.Source) (key : Text) (i : Std.Usize) : Option Bool := do
  let row ← p.symbols.val[i.val]?
  some ((Names.read p.strings row.2).map Slice.val == some key.val)

noncomputable def nameTestRust (p : Candidates.Source) (key : Text) (i : Std.Usize) :
    Result (Option Bool) := do
  match p.symbols.val[i.val]? with
  | none => ok none
  | some row =>
    let label ← string p.strings row.2
    ok (some (label.map Slice.val == some key.val))

private theorem nameTestEq (p : Candidates.Source) (key : Text) :
    nameTestRust p key = fun i => ok (nameTest p key i) := by
  funext i
  unfold nameTestRust nameTest
  cases p.symbols.val[i.val]? <;> simp [readEq]

-- Only called after Shape.read succeeds. A zero divisor requests a scan.
def bucketAt (h : Shape) (wanted : Std.U32) :=
  bucketsAt h + wanted.val % h.buckets.val * 4

def lookup (p : Candidates.Source) (t : Text) (h : Shape) (key : Text) : Option Found := do
  if h.buckets.val = 0 then none else
    let wanted := Names.hash key.val
    let i ← word t (bucketAt h wanted)
    search (fun j => word t (chainAt h j.val)) (nameTest p key)
      (idx h.first.val) wanted p.symbols.val.length (idx i.val) none

noncomputable def lookupRust (p : Candidates.Source) (t : Text) (h : Shape) (key : Text) :
    Result (Option Found) := do
  if h.buckets.val = 0 then ok none else
    let wanted ← gnu_hash key
    let head ← load t (bucketAt h wanted)
    match head with
    | none => ok none
    | some i =>
      walk (BuiltinFn _ _) (BuiltinFn _ _) (idx i.val) (idx h.first.val) wanted
        (fun j => load t (chainAt h j.val)) (nameTestRust p key)

theorem lookupEq (p : Candidates.Source) (t : Text) (h : Shape) (key : Text) :
    lookupRust p t h key = ok (lookup p t h key) := by
  have bound (i : Std.Usize) (b : Bool) (e : nameTest p key i = some b) :
      i.val < p.symbols.val.length := by
    by_contra h
    simp [nameTest,List.getElem?_eq_none (Nat.le_of_not_lt h)] at e
  unfold lookupRust lookup
  split
  · rfl
  simp only [hashEq,bind_ok,loadEq,nameTestEq]
  cases word t (bucketAt h (Names.hash key.val)) with
  | none => rfl
  | some i =>
    exact walkEq _ _ _ p.symbols.property bound (idx h.first.val) (Names.hash key.val)
      p.symbols.val.length (idx i.val) none (by omega)

#print axioms lookupEq

end Relr.Extracted.Changes.Gnu
