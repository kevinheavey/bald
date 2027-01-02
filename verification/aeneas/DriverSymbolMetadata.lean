import DriverSymbolMetadataArithmetic
import DriverHeaderTailProjection

/-! Close the gather fields of the PC header request at the actual
layout. The Layout translation makes GlobalSymbols abstract. Its owner
must expose the records and the local prefix produced by new (or the
empty default). No count of globals, chunking, or name totals are
parameters of the projection. -/
open Aeneas Aeneas.Std
namespace DriverSymbolMetadata
open DriverHeaderTail DriverProductionExtent

/-- A successful GlobalSymbols constructor retains its two arguments.
The empty default is also obtained by new. -/
abbrev Final := {p : Slice Sym × Nat // ∃ v k, create v k = some p}

theorem constructor_iff (v : Slice Sym) (k : Nat) (p : Slice Sym × Nat) :
    create v k = some p ↔ k ≤ v.val.length ∧ p = (v,k) := by
  simp [create,eq_comm]

theorem bounded (g : Final) : g.val.2 ≤ g.val.1.val.length := by
  obtain ⟨v,k,h⟩ := g.property
  obtain ⟨bound,e⟩ := (constructor_iff ..).mp h
  rw [e]; exact bound

/-- Use the actual worker-dependent width even outside the tiny domain.
The global partition and local_count refer to the same vector. -/
def globals (w : Nat) (g : Final) : Globals :=
  let v := g.val.1
  let n := max (v.val.length / min (max (w * 2) 16) 64) 1024
  ⟨(bald_par.pieces n v).map (·.val),g.val.2,by
    rw [ParLaws.pieces_flatten n (by unfold n; omega)]
    exact bounded g⟩

theorem back (w : Nat) (g : Final) :
    (globals w g).chunks.flatten = g.val.1.val := by
  unfold globals
  exact ParLaws.pieces_flatten _ (by omega) _

variable {δ : Type} [bald_output_header_layout.Foreign δ]
structure Decode (δ : Type) [bald_output_header_layout.Foreign δ] where
  globalRows : bald_output_header_layout.bald_layout_records.GlobalSymbols (σ := δ) Symbol → Final
  indexed : bald_output_header_layout.bald_layout_locals.Indexed (σ := δ) → List Sym

def read (w : Nat) (decode : Decode δ) : GlobalsOf δ := ⟨globals w ∘ decode.globalRows,decode.indexed⟩

def chunks (l : HeaderHandover.Layout (σ := δ)) (d : Decode δ) : List (List Sym) :=
  l.symbols.symtab.local_chunks.val.map (localRecords (δ := δ) d.indexed)

variable (l : HeaderHandover.Layout (σ := δ)) (decode : Decode δ)
  (tail : bald_output_section_headers.TailLayout) (strip : Bool) (workers : Nat)

/-- The two name arrays in the request are the two collections from
symbol_metadata, including zero-length local chunks. In particular an
empty global list does not introduce a spurious zero-byte chunk. -/
theorem returns
    (few : (chunks l decode).length ≤ 16)
    (total : (decode.globalRows l.symbols.symtab.global_syms).val.1.val.length + (chunks l decode).flatten.length ≤ 16) :
    let g := decode.globalRows l.symbols.symtab.global_syms
    let r := requestFrom l tail (read workers decode) strip
    tiny (chunks l decode) g.val.1 = true ∧
    direct workers (chunks l decode) g.val.1 = some ⟨r.locals,r.localNames,1024,r.globalNames⟩ ∧
    r.locals = (chunks l decode).flatten.length ∧ r.globals = g.val.1.val.length ∧
    r.localGlobals = g.val.2 ∧ r.localGlobals ≤ r.globals ∧
    r.globalNames = (if g.val.1.val = [] then [] else [nameBytes g.val.1.val]) := by
  let g := decode.globalRows l.symbols.symtab.global_syms
  have small : g.val.1.val.length ≤ 16 := Nat.le_trans (Nat.le_add_right _ _) total
  have yes : tiny (chunks l decode) g.val.1 = true := tiny_iff.mpr ⟨few,total⟩
  have parts : (globals workers g).chunks.map nameBytes =
      if g.val.1.val = [] then [] else [nameBytes g.val.1.val] := by
    simp only [globals,width small,pieces small]
    split <;> rfl
  refine ⟨yes,?_,?_,congrArg List.length (back workers g),rfl,(globals workers g).bounded,parts⟩
  · change direct workers (chunks l decode) g.val.1 = _
    simp only [direct,yes,ite_true]
    simp only [serial,requestFrom,read,Function.comp_apply,chunks,globals,List.map_map]
    unfold g at small ⊢
    simp only [width small]
    rfl
  · simp only [requestFrom,chunks,List.length_flatten,List.map_map]
    rfl

/-- A pointwise bound on the input name slices suffices for both the
serial and Rayon reductions. Rust does this work even if stripped. -/
theorem gather
    (threads : workers ≤ Std.Usize.max / 2)
    (few : (chunks l decode).length ≤ 16)
    (total : (decode.globalRows l.symbols.symtab.global_syms).val.1.val.length + (chunks l decode).flatten.length ≤ 16)
    (short : ∀ s ∈ (chunks l decode).flatten ++ (decode.globalRows l.symbols.symtab.global_syms).val.1.val,
      s.2.val.length < 2^26) :
    let g := decode.globalRows l.symbols.symtab.global_syms
    let r := requestFrom l tail (read workers decode) strip
    direct workers (chunks l decode) g.val.1 = some ⟨r.locals,r.localNames,1024,r.globalNames⟩ ∧
    r.locals + r.globals ≤ 2^24 ∧ r.localGlobals ≤ r.globals ∧
    r.localNames.sum + r.globalNames.sum ≤ 2^30 ∧
    r.strings = (if strip then 0 else 1 + nameBytes ((chunks l decode).flatten ++ g.val.1.val)) ∧
    r.symbols * 24 = (if strip then 0 else (1 + (chunks l decode).flatten.length + g.val.1.val.length) * 24) ∧
    r.first < 2^32 ∧ r.strings ≤ Std.Usize.max ∧
    workers * 2 ≤ Std.Usize.max ∧ 0 < min (max (workers * 2) 16) 64 := by
  let g := decode.globalRows l.symbols.symtab.global_syms
  let r := requestFrom l tail (read workers decode) strip
  obtain ⟨_,actual,loc,glob,_,bound,_⟩ := returns l decode tail strip workers few total
  have all : r.localNames.sum + r.globalNames.sum =
      nameBytes ((chunks l decode).flatten ++ g.val.1.val) := by
    have eq : r.localNames = (chunks l decode).map nameBytes := by
      simp only [r,requestFrom,chunks,List.map_map]; rfl
    change r.localNames.sum + ((globals workers g).chunks.map nameBytes).sum = _
    rw [eq,chunkBytes,chunkBytes,back]
    simp [nameBytes]
  have cap : r.localNames.sum + r.globalNames.sum ≤ 2^30 := by
    rw [all]
    have := byteCap _ short
    rw [List.length_append] at this
    change localSize ((chunks l decode).flatten ++ (decode.globalRows l.symbols.symtab.global_syms).val.1.val) ≤ _
    omega
  have size : r.locals + r.globals ≤ 16 := by
    rw [loc,glob,Nat.add_comm]
    exact total
  change r.localGlobals ≤ r.globals at bound
  refine ⟨actual,le_trans size (by decide),bound,cap,?_,?_,?_,?_,by omega,by omega⟩
  · change r.strings = _
    rw [Request.strings,all]; rfl
  · rw [Request.symbols,loc,glob]
    cases strip <;> rfl
  · change r.first < _
    unfold Request.first
    split <;> omega
  · change r.strings ≤ _
    have := usize
    unfold Request.strings
    split <;> omega

#print axioms constructor_iff
#print axioms bounded
#print axioms back
#print axioms returns
#print axioms gather
end DriverSymbolMetadata
