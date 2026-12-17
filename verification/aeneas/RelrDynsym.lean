import RelrSymbol

/-! Model the ordered collection in Elf::symbols. Both Rust paths keep
one row per index and reject the whole table on a failed read. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes.Dynsym
open decode Names InPlace

abbrev Symbols := Slice Candidates.Symbol

def project (s : decode.Symbol) : Candidates.Symbol := (⟨s.shndx,s.value⟩,s.name)

def collect (t : Table) : List Nat → Option (List Candidates.Symbol)
  | [] => some []
  | i::is => do
    let sym ← entry t i
    let rest ← collect t is
    some (project sym :: rest)

def run (t : Table) : List Nat → Result (Option (List Candidates.Symbol))
  | [] => ok (some [])
  | i::is => do
    let result ← symbol_at t.data t.extended (idx i)
    match result with
    | none => ok none
    | some sym =>
      let rest ← run t is
      ok (rest.map (project sym :: ·))

private theorem fits (t : Table) : count t ≤ Std.Usize.max :=
  (Nat.div_le_self _ _).trans t.data.property

theorem runEq (t : Table) (is : List Nat) (valid : ∀ i ∈ is, i < count t) :
    run t is = ok (collect t is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have small := valid i (by simp)
    have pos := idxVal i (small.le.trans (fits t))
    have row := atEq t (idx i) (by rwa [pos])
    rw [pos] at row
    simp only [run,collect,row,bind_ok]
    cases entry t i with
    | none => rfl
    | some sym =>
      rw [ih (fun j h => valid j (by simp [h]))]
      cases collect t is <;> simp

def pack (xs : List Candidates.Symbol) : Option Symbols :=
  if h : xs.length ≤ Std.Usize.max then some (Slice.from xs h) else none

def rows (t : Option Table) : Option Symbols := do
  let table ← t
  let xs ← collect table (List.range (count table))
  pack xs

def readTable : Option Table → Result (Option Symbols)
  | none => ok none
  | some t => do
    let n ← symbol_count t.data
    let xs ← run t (List.range n.val)
    ok (xs.bind pack)

theorem tableEq (t : Option Table) : readTable t = ok (rows t) := by
  cases t with
  | none => rfl
  | some t =>
    have all := runEq t (List.range (count t)) (by simp)
    simp [readTable,countEq,idxVal _ (fits t),all,rows]

private theorem position (t : Table) (is : List Nat) (xs : List Candidates.Symbol)
    (h : collect t is = some xs) :
    xs.length = is.length ∧ ∀ k i : Nat, is[k]? = some i →
      ∃ s, entry t i = some s ∧ xs[k]? = some (project s) := by
  induction is generalizing xs with
  | nil =>
    simp [collect] at h
    simp [← h]
  | cons i is ih =>
    rw [collect] at h
    cases hi : entry t i with
    | none => simp [hi] at h
    | some sym =>
      cases hr : collect t is with
      | none => simp [hi,hr] at h
      | some ys =>
        simp [hi,hr] at h
        subst xs
        obtain ⟨len,atIndex⟩ := ih ys hr
        refine ⟨by simp [len], ?_⟩
        intro k j get
        cases k with
        | zero =>
          simp at get
          subst j
          exact ⟨sym,hi,rfl⟩
        | succ k => exact atIndex k j (by simpa using get)

-- A GNU hash probe reads only the raw name offset. Resolving an extended
-- section index may fail but cannot change that offset on success.
private theorem nameOffset (t : Table) (i : Nat) (sym : decode.Symbol)
    (h : entry t i = some sym) : sym.name = (raw t.data (i * 24)).name := by
  simp only [entry] at h
  split at h
  · cases he : t.extended with
    | none => simp [he] at h
    | some ext =>
      cases hw : Gnu.word ext (i * 4) <;> simp [he,hw] at h
      cases h; rfl
  · cases h; rfl

theorem indexEq (t : Table) (xs : Symbols) (h : readTable (some t) = ok (some xs)) :
    xs.val.length = count t ∧ ∀ i, i < count t →
      ∃ s, symbol_at t.data t.extended (idx i) = ok (some s) ∧
        xs.val[i]? = some (project s) ∧ s.name = (raw t.data (i * 24)).name := by
  rw [tableEq] at h
  simp [rows] at h
  cases hs : collect t (List.range (count t)) with
  | none => simp [hs] at h
  | some ys =>
    have eq : xs.val = ys := by
      simp [hs,pack] at h
      obtain ⟨_,rfl⟩ := h
      simp
    rw [eq]
    obtain ⟨len,get⟩ := position t _ _ hs
    refine ⟨by simpa using len, ?_⟩
    intro i small
    obtain ⟨s,read,atIndex⟩ := get i i (List.getElem?_range small)
    have pos := idxVal i (small.le.trans (fits t))
    refine ⟨s,?_,atIndex,nameOffset t i s read⟩
    rw [atEq _ _ (by rwa [pos]),pos,read]

#print axioms indexEq

-- The relocation filter uses unwrap_or_default, whereas an export
-- rebuild requires a present, readable symbol table.
def forFilter (t : Option Table) := ((rows t).map Slice.val).getD []

def readFilter (t : Option Table) : Result (List Candidates.Symbol) := do
  let syms ← readTable t
  ok ((syms.map Slice.val).getD [])

def sectionAt (xs : List Candidates.Symbol) (i : Std.U32) :=
  xs[i.val]?.map fun s => s.1.shndx

theorem filterEq (t : Option Table) : readFilter t = ok (forFilter t) := by
  simp [readFilter,tableEq,forFilter]

-- Failure at any row discards even a readable prefix. The filter sees
-- no symbols and the export rebuild gets no input table.
theorem missingIndex (t : Table) (i : Nat) (valid : i < count t)
    (needs : (raw t.data (i * 24)).shndx = 65535#u32)
    (short : ∀ ext, t.extended = some ext → ext.val.length < i * 4 + 4) :
    readTable (some t) = ok none ∧ readFilter (some t) = ok [] := by
  have absent : entry t i = none := by
    cases h : t.extended with
    | none => simp [entry,needs,h]
    | some ext => simp [entry,needs,h,Gnu.word,Nat.not_le.mpr (short ext h)]
  have failed : readTable (some t) = ok none := by
    rw [tableEq]
    cases h : rows (some t) with
    | none => rfl
    | some xs =>
      obtain ⟨s,read,_,_⟩ := (indexEq t xs (by rw [tableEq,h])).2 i valid
      have pos := idxVal i (valid.le.trans (fits t))
      rw [atEq _ _ (by rwa [pos]),pos,absent] at read
      simp at read
  exact ⟨failed,by simp [readFilter,failed]⟩

#print axioms missingIndex
#print axioms tableEq
#print axioms filterEq

end Relr.Extracted.Changes.Dynsym
