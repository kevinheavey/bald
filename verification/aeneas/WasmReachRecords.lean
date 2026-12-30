import WasmReachMembers
import WasmLinkWalked

/-! The marks of the ordered walk in the words of the claim. `selected` and `marksOf` read Bald's objects and marks as the records that all
stages share, and `Reads` says that an object has the relocations of its file. Then the walk's invariant is `Walked.Reached`, from which
closed marks and the stage `Keeps` follow. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
open WasmLink.Meaning (Selected Held Link)
namespace WasmReach
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

def row (r : Ref) : WasmLink.Meaning.Row := (r.1.val, r.2.val)

/-- The kinds of symbols as object files number them. -/
def kindOf : Nat → WasmLink.SymbolKind
  | 0 => .func | 1 => .data | 2 => .global | 3 => .section_ | 4 => .tag | _ => .table

/-- What a symbol of an object stands for. -/
def standing (o : Object) (s : Symbol) : Option Held :=
  if s.flags.val &&& 0x10 ≠ 0 then some (.missing (kindOf s.kind.val))
  else if s.flags.val &&& 0x200 ≠ 0 then some (.number s.offset.val)
  else if s.flags.val &&& 3 = 3 then none
  else match s.kind.val with
    | 0 => some (.item .func (s.index.val-o.imports.val.length))
    | 1 => some (.data s.index.val s.offset.val)
    | 2 => some (.item .global (s.index.val-o.globals.val.length))
    | 4 => some (.item .tag (s.index.val-o.tag_imports.val.length))
    | 5 => some (.item .table (s.index.val-o.tables.val.length))
    | _ => none

/-- Bald's objects and what `resolve` answers, as the records of selection. `object` and `made` are for selection to say. -/
def selected (objs : List Object) (res : Ref → Ref) (object : Nat → Nat) (made : WasmLink.Meaning.Row → Option String) : Selected where
  object
  symbol r := (objs[r.1]?).bind fun o => (o.symbols.val[r.2]?).bind (standing o)
  resolve r := if r.1 < 2^System.Platform.numBits ∧ r.2 < 2^System.Platform.numBits then
    row (res (⟨BitVec.ofNat _ r.1⟩, ⟨BitVec.ofNat _ r.2⟩)) else r
  made

/-- The marks of the walk by plain numbers. -/
def marksOf (m : Marks) : WasmLink.Meaning.Walked where
  symbol r := ∃ q, row q = r ∧ held m.symbols q
  code r := ∃ q, row q = r ∧ held m.code q
  data r := ∃ q, row q = r ∧ held m.data q
  global r := ∃ q, row q = r ∧ Marked.has m.globals q
  tag r := ∃ q, row q = r ∧ Marked.has m.tags q

/-- Bald's objects have the relocations of their files, apart from offsets of sections (9), which the walk skips. That is for the reader of objects. -/
structure Reads (objs : List Object) (l : Link) (object : Nat → Nat) : Prop where
  code : ∀ (f i : Nat) (file : WasmLink.ObjectFile) (n : Nat) fixups, l.files[f]? = some file → file.own .func i = some n →
    l.fields? (.func f i) = some (f, fixups) → ∃ o c, objs[object f]? = some o ∧ o.code.val[n]? = some c ∧
      ∀ fx ∈ fixups, fx.kind ≠ 9 → ∀ j, fx.target = .symbol j → ∃ k ∈ named (relocsOf o c), k.val = j
  data : ∀ (f s p : Nat) fixups, l.fields? (.data f s p) = some (f, fixups) → ∃ o c, objs[object f]? = some o ∧ o.data.val[s]? = some c ∧
      ∀ fx ∈ fixups, fx.kind ≠ 9 → ∀ j, fx.target = .symbol j → ∃ k ∈ named (relocsOf o c), k.val = j

theorem fields_file {l : Link} {t f fixups} (h : l.fields? t = some (f, fixups)) :
    (∃ i, t = .func f i) ∨ ∃ s p, t = .data f s p := by
  cases t <;> simp only [WasmLink.Meaning.Link.fields?, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq] at h
  · obtain ⟨_, _, _, _, _, _, h⟩ := h
    cases h; exact .inl ⟨_, rfl⟩
  · obtain ⟨_, _, h⟩ := h
    cases h; exact .inr ⟨_, _, rfl⟩

omit [Calls σ] in
/-- **The marks of the ordered walk are those that the claim asks for.** -/
theorem reached_exact {objs : List Object} {res : Ref → Ref} {m : Marks} {l : Link} {object : Nat → Nat} {made} {live : List Nat}
    (inv : Inv objs res [] m) (reads : Reads objs l object) :
    (marksOf m).Reached (selected objs res object made) l ((marksOf m).marks (selected objs res object made) l live) where
  defined := by
    rintro r ⟨q, rfl, marked⟩
    simp only [selected, row]
    cases ho : objs[q.1.val]? with
    | none => simp
    | some o =>
      cases hs : o.symbols.val[q.2.val]? with
      | none => simp [hs]
      | some s =>
        simp only [Option.bind_some, hs]
        by_cases own : s.flags.val &&& 0x10 ≠ 0
        · simp only [standing, ite_eq_left own]
        by_cases fixed : s.flags.val &&& 0x200 ≠ 0
        · simp only [standing, ite_eq_right own, ite_eq_left fixed]
        by_cases tied : s.flags.val &&& 3 = 3
        · simp only [standing, ite_eq_right own, ite_eq_right fixed, ite_eq_left tied]
        have d := (inv.defined q o s marked ho hs own).resolve_left (fun e => e.elim tied fixed)
        simp only [standing, ite_eq_right own, ite_eq_right fixed, ite_eq_right tied]
        split at d <;> rename_i k <;> simp only [k]
        · obtain ⟨c, e, h⟩ := d
          exact ⟨(q.1, c), by simp [row]; omega, h⟩
        · obtain ⟨c, e, h⟩ := d
          exact ⟨(q.1, c), by simp [row, e], h⟩
        · obtain ⟨c, e, h⟩ := d
          exact ⟨(q.1, c), by simp [row]; omega, h⟩
        · obtain ⟨c, e, h⟩ := d
          exact ⟨(q.1, c), by simp [row]; omega, h⟩
  named t f fixups fx i marked fields mem kind target := by
    -- The chunk names the symbol, so the walk has marked what that resolves to.
    have finish : ∀ (q : Ref) (o : Object) (k : Std.Usize), q.1.val = object f → k.val = i → Covered res [] m (q.1, k) →
        (marksOf m).symbol ((selected objs res object made).to f i) := by
      intro q o k at_ is_ covered
      have h := covered.resolve_left (by simp)
      have small : object f < 2^System.Platform.numBits ∧ i < 2^System.Platform.numBits :=
        ⟨at_ ▸ q.1.bv.isLt, is_ ▸ k.bv.isLt⟩
      refine ⟨res (q.1, k), ?_, h⟩
      have same : ((⟨BitVec.ofNat _ (object f)⟩, ⟨BitVec.ofNat _ i⟩) : Ref) = (q.1, k) :=
        Prod.ext (UScalar.eq_of_val_eq ((Nat.mod_eq_of_lt small.1).trans at_.symm)) (UScalar.eq_of_val_eq ((Nat.mod_eq_of_lt small.2).trans is_.symm))
      exact ((ite_eq_left (show (object f, i).1 < 2^System.Platform.numBits ∧ (object f, i).2 < 2^System.Platform.numBits from small)).trans
        (congrArg (fun q => row (res q)) same)).symm
    rcases fields_file fields with ⟨j, rfl⟩ | ⟨s, p, rfl⟩
    · obtain ⟨file, n, hf, own, q, e, h⟩ := marked
      obtain ⟨o, c, ho, hc, all⟩ := reads.code f j file n fixups hf own fields
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨k, hk, is_⟩ := all fx mem kind i target
      exact finish q o k e1 is_ (inv.code q o c h (by rw [e1]; exact ho) (by rw [e2]; exact hc) k hk)
    · obtain ⟨q, e, h⟩ := marked
      obtain ⟨o, c, ho, hc, all⟩ := reads.data f s p fixups fields
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨k, hk, is_⟩ := all fx mem kind i target
      exact finish q o k e1 is_ (inv.data q o c h (by rw [e1]; exact ho) (by rw [e2]; exact hc) k hk)

#print axioms reached_exact
end WasmReach
