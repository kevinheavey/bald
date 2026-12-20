import LinkTargetImage

/-! A concrete image lookup using the generated readers and eligibility
test. Scan the symbol table without hashing and keep ambiguity observable. -/
open Aeneas Aeneas.Std Result
open LinkObjects Relr.Elf Relr.Elf.Objects

namespace LinkReference.Binding
open bald_elf_replace_image
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def rowAt (out : ByteArray) (f : FileInfo) (i : Nat) : Result (Option (Sym × Bytes)) :=
  match f.sections[f.table]? with
  | none => fail .arrayOutOfBounds
  | some st =>
    match f.sections[st.link]? with
    | none => fail .arrayOutOfBounds
    | some strings =>
      if h : st.size ≤ Std.Usize.max ∧ strings.size ≤ Std.Usize.max ∧ i*24 ≤ Std.Usize.max then
        readInput (table out st h.1) (table out strings h.2.1)
          (Std.Usize.ofNatCore (i*24) (by have := h.2.2; scalar_tac))
      else fail .maximumSizeExceeded

def probe (out : ByteArray) (f : FileInfo) (spelling : Bytes) (i : Nat) : Result (Option Sym) := do
  let sym ← rowAt out f i
  match sym with
  | none => fail .arrayOutOfBounds
  | some (g,word) =>
    let publish ← bald_elf_replace_image.eligible (asImage g)
    let equal ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 word spelling
    ok (if publish && equal then some g else none)

def Hit (j : Job) (out : ByteArray) (spelling : Bytes) (i : Nat) (g : Sym) : Prop :=
  i < (outputTables j).decoded.symbols.size ∧ Reads out (outputTables j).decoded i g spelling ∧
    bald_elf_replace_image.eligible (asImage g) = ok true

variable {r : Request} {j : Job} {out : ByteArray} {i k : Nat} {g h : Sym} {spelling : Bytes}

theorem Reads.rowAt_ok {f : FileInfo} (read : Reads out f i g spelling) :
    rowAt out f i = ok (some (g,spelling)) := by
  obtain ⟨st,strings,atTable,atStrings,left,right,pos,index,run⟩ := read
  have le : i*24 ≤ Std.Usize.max := by rw [← index]; scalar_tac
  simp only [rowAt,atTable,atStrings,dite_eq_left (And.intro left (And.intro right le))]
  have eq : Std.Usize.ofNatCore (i*24) (by scalar_tac) = pos := UScalar.eq_of_val_eq (by simp [index])
  rw [eq]
  exact run

theorem Hit.unique (ok : prepare r = .ok j) (file : Executable j out)
    (fits : out.size ≤ Std.Usize.max) (one : Hit j out spelling i g) (two : Hit j out spelling k h) :
    i = k ∧ g = h := by
  have row := Array.getElem?_eq_getElem one.1
  have other := Array.getElem?_eq_getElem two.1
  have table := tables (readback ok file)
  obtain ⟨_,_,read,same⟩ := read_row fits table row
  obtain ⟨_,_,read',same'⟩ := read_row fits table other
  obtain ⟨rfl,word⟩ := one.2.1.unique read
  obtain ⟨rfl,word'⟩ := two.2.1.unique read'
  rw [← word] at same
  rw [← word'] at same'
  have first := one.2.2
  have second := two.2.2
  rw [eligible_row ok file row same,Result.ok.injEq,decide_eq_true_eq] at first
  rw [eligible_row ok file other same',Result.ok.injEq,decide_eq_true_eq] at second
  have eq := (global_unique ok file row first other second (same.spelling.symm.trans same'.spelling)).1
  subst k
  exact ⟨rfl,(one.2.1.unique two.2.1).1⟩

theorem probe_exact (ok : prepare r = .ok j) (file : Executable j out)
    (fits : out.size ≤ Std.Usize.max) (lt : i < (outputTables j).decoded.symbols.size) (query : Bytes) :
    ∃ result, probe out (outputTables j).decoded query i = Result.ok result ∧
      ∀ g, result = some g ↔ Hit j out query i g := by
  have row := Array.getElem?_eq_getElem lt
  obtain ⟨g,nm,read,same⟩ := read_row fits (tables (readback ok file)) row
  have pass := eligible_row ok file row same
  let first := (outputTables j).firstGlobal
  let hits := decide (first ≤ i) && (nm.val.map UScalar.val == query.val.map UScalar.val)
  have cond : hits = true ↔ first ≤ i ∧ nm = query := by
    have eq : nm.val.map UScalar.val = query.val.map UScalar.val ↔ nm.val = query.val :=
      (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff
    simp only [hits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,eq,Slice.eq_iff]
  refine ⟨if hits then some g else none,?_,?_⟩
  · simp only [probe,read.rowAt_ok,bind_ok,pass,core.slice.cmp.PartialEqSlice.eq_u8]
    rfl
  intro h
  constructor
  · intro exists'
    split at exists' <;> try contradiction
    rename_i hit
    obtain ⟨first',rfl⟩ := cond.mp hit
    cases exists'
    exact ⟨lt,read,by rw [pass,decide_eq_true first']⟩
  · rintro ⟨_,other,selected⟩
    obtain ⟨rfl,rfl⟩ := read.unique other
    rw [pass,Result.ok.injEq,decide_eq_true_eq] at selected
    rw [ite_eq_left (cond.mpr ⟨selected,rfl⟩)]

end LinkReference.Binding
