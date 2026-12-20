import RelrEndToEnd
import RelrChecked

/-!
ELF64 little-endian, symbol-free R_X86_64_RELATIVE. A RELA row has a
full-width offset, an r_info word of 8 and an explicit addend represented
by its two's-complement bit pattern. Unlike RELR, zero address and zero
addend together still describe a real record. There is no terminator.
-/

namespace Relr.Dual

open History Refinement Store FileHistory MappedHistory Directory

abbrev Rows := List (Nat × Nat)

def triples : Rows → List Nat
  | [] => []
  | r :: rs => r.1 :: 8 :: r.2 :: triples rs

def encodeRela (rows : Rows) := serialize 8 false (triples rows)

def decodeTriples : List Nat → Option Rows
  | [] => some []
  | p :: 8 :: x :: rest => ((p, x) :: ·) <$> decodeTriples rest
  | _ => none

def decodeRela (bytes : List Nat) : Option Rows :=
  if bytes.length % 24 = 0 then decodeTriples (readWords 8 false (bytes.length / 8) bytes)
  else none

def Representable (rows : Rows) : Prop :=
  ∀ r ∈ rows, r.1 < 256^8 ∧ r.2 < 256^8

theorem triples_length (rows : Rows) : (triples rows).length = 3 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [triples, List.length_cons, ih]; omega

theorem rela_size (rows : Rows) : (encodeRela rows).length = 24 * rows.length := by
  rw [encodeRela, byteSize, triples_length, ← Nat.mul_assoc]

private theorem triples_fit {rows : Rows} (rep : Representable rows) :
    ∀ x ∈ triples rows, x < 256^8 := by
  induction rows with
  | nil => simp [triples]
  | cons r rs ih =>
    simp only [Representable, List.forall_mem_cons] at rep
    simp only [triples, List.forall_mem_cons]
    exact ⟨rep.1.1, by decide, rep.1.2, ih rep.2⟩

theorem rela_roundtrip {rows : Rows} (rep : Representable rows) :
    decodeRela (encodeRela rows) = some rows := by
  have size := rela_size rows
  have ok : (encodeRela rows).length % 24 = 0 := by omega
  have n : (encodeRela rows).length / 8 = (triples rows).length := by
    rw [triples_length]; omega
  rw [decodeRela, ite_eq_left ok, n, encodeRela, readSerialized _ _ _ (triples_fit rep)]
  clear rep size ok n
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [triples, decodeTriples, ih]

/-- Addresses of both pairs of dynamic values are virtual addresses.
Use a shared set of segments and fields throughout the edits. -/
structure Layouts where
  relr : Map
  relaAddr : Nat
  relaSize : Nat
  region : Region

def Layouts.rela (d : Layouts) : Map :=
  {d.relr with addrTag := d.relaAddr, sizeTag := d.relaSize}

def Layouts.left (d : Layouts) := layout d.relr
def Layouts.right (d : Layouts) := layout d.rela

structure Plan where
  relr : Decisions.Plan
  rela : Rows

def Plan.sites (p : Plan) := canonical p.relr.sites ++ p.rela.map Prod.fst

def Plan.actions (p : Plan) : List Mixed.Action :=
  (canonical p.relr.sites).map (fun a => ⟨a, none⟩) ++ p.rela.map (fun r => ⟨r.1, some r.2⟩)

theorem action_sites (p : Plan) : p.actions.map Mixed.Action.site = p.sites := by
  simp [Plan.actions, Plan.sites, Function.comp_def]

/-- Candidate relative operations. Layout requests give the complete
explicit table. In a patch, the same removal predicate acts on both
tables. The caller may supply additional explicit even-addressed rows
when migrating sites out of the packed table. -/
structure Edit where
  request : Request
  address : Nat
  capacity : Nat
  explicitRows : Rows

def Edit.next (e : Edit) (old : Rows) : Rows :=
  match e.request.cmd with
  | .patch gone records _ _ =>
    old.filter (fun r => !gone r.1) ++
      (records.filter (fun r => !packed r)).map (fun r => (r.site, r.addend % modulus 8)) ++
      e.explicitRows
  | _ => e.explicitRows

def Edit.relative (e : Edit) : Bool :=
  match e.request.cmd with
  | .patch _ records _ _ => records.all fun r => r.relative && r.symbol == 0
  | _ => true

/-- These checks concern a candidate, never prior disk state. A RELA
collision (including one with a packed site) is a refusal, whereas
duplicates among packed records still follow last-addend semantics. -/
def screen (d : Layouts) (e : Edit) (sites : List Nat) (rows : Rows) : Bool :=
  e.relative && decide (24 * rows.length ≤ e.capacity) &&
  rows.all (fun r => decide (r.1 < 256^8 ∧ r.2 < 256^8)) &&
  (sites ++ rows.map Prod.fst).all (fun p => decide (p ∈ d.relr.fields)) &&
  decide ((sites ++ rows.map Prod.fst).Nodup)

structure Valid (d : Layouts) (p : Plan) : Prop where
  packed : Decisions.Valid 8 p.relr
  bounded : Representable p.rela
  covered : ∀ a ∈ p.sites, a ∈ d.relr.fields
  unique : p.sites.Nodup

theorem screened {d : Layouts} {e : Edit} {p : Plan}
    (ok : Decisions.Valid 8 p.relr) (pass : screen d e (canonical p.relr.sites) p.rela) :
    Valid d p ∧ (encodeRela p.rela).length ≤ e.capacity := by
  simp only [screen, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at pass
  exact ⟨⟨ok, pass.1.1.2, pass.1.2, pass.2⟩, by rw [rela_size]; exact pass.1.1.1.2⟩

theorem rendered (p : Decisions.Plan) (ok : Decisions.Valid 8 p) :
    readWire 8 false (Decisions.render 8 false p).image.table = canonical p.sites :=
  wireRoundTrip 8 (.inr rfl) false _ (canonical_sorted p.sites)
    (fun x h => (ok x ((canonical_mem _ _).mp h)).1)
    (fun x h => (ok x ((canonical_mem _ _).mp h)).2) p.padding

end Relr.Dual
