import DriverGlobalsViewLayout
import DriverHeaderTailProjection

/-! Supply the actual reader consumed by DriverHeaderTail.requestFrom.
The width is the positive chunk size from the metadata worker. Neither
the flattened records nor the total byte count depend on its choice. -/
namespace DriverGlobalsView
open Aeneas Aeneas.Std Result HeaderHandover DriverProductionExtent
open bald_layout_types.bald_layout_records
variable {δ : Type} [f : bald_output_header_layout.Foreign δ]

def view (width : Nat) (pos : 0 < width) : @DriverHeaderTail.GlobalsOf (WithGlobals δ) (layout δ) :=
  @DriverHeaderTail.GlobalsOf.mk (WithGlobals δ) (layout δ) (fun g : Bounded HeaderSymbol =>
    ⟨chunks width g,g.val.local_count.val,by
      rw [ordered width pos]
      exact g.property⟩) id

variable (l : @Layout (WithGlobals δ) (layout δ)) (tail : bald_output_section_headers.TailLayout)
    (strip : Bool) (width : Nat) (pos : 0 < width)

/-- All layouts with the concrete interpretation, including GNU x86-64.
The `tail` argument can in particular be DriverHeaderTail.tail l.
The prefix enters sh_info, but never increases the symbol table size. -/
theorem request :
    letI := layout δ
    let g := l.symbols.symtab.global_syms
    let r := DriverHeaderTail.requestFrom l tail (@view δ f width pos) strip
    r.globals = g.val.records.val.length ∧
    r.localGlobals = g.val.local_count.val ∧
    r.globalNames = (chunks width g).map DriverHeaderTail.nameBytes ∧
    r.globalNames.sum = DriverHeaderTail.nameBytes g.val.records.val ∧
    r.localGlobals ≤ r.globals ∧ r.first ≤ r.symbols := by
  dsimp only [DriverHeaderTail.requestFrom,view]
  rw [DriverHeaderTail.chunkBytes,ordered width pos]
  let inst := layout δ
  have h := l.symbols.symtab.global_syms.property
  refine ⟨rfl,rfl,rfl,rfl,h,?_⟩
  simp only [Request.first,Request.symbols]
  split <;> omega

/-- Start with the vector and local count at the finish call. Install the
result in any layout, preserving local chunks, origins and unrelated fields.
Read the same rows through the concrete accessor and through the header
request. No success or equality of the two reads is assumed. -/
theorem supply {σ : Type} [bald_layout_types.Foreign σ] (p : bald_layout_types.SymtabPlan (σ := σ))
    (v : alloc.vec.Vec Symbol) (n : Std.Usize) (fits : n.val ≤ v.val.length) :
    letI := layout δ
    let g := store v n fits
    let updated := {l with symbols.symtab.global_syms := g}
    let r := DriverHeaderTail.requestFrom updated tail (@view δ f width pos) strip
    GlobalSymbols.new v n = ok (some ⟨v,n⟩) ∧
    bald_layout_types.SymtabPlan.globals {p with global_syms := ⟨v,n⟩} = ok (v.deref,n) ∧
    ((@view δ f width pos).globalRows g).chunks.flatten = v.val.map symbol ∧
    r.globals = (Slice.len v.deref).val ∧ r.localGlobals = n.val ∧
    r.globalNames.sum = (v.val.map fun s => s.2.val.length + 1).sum ∧
    r.symbols = (if strip then 0 else 1 + r.locals + v.val.length) ∧
    r.first = (if strip then 0 else 1 + r.locals + n.val) := by
  have rows : (chunks width (store v n fits)).flatten = v.val.map symbol :=
    (ordered width pos _).trans (mapped_val symbol v)
  have size := (access (GlobalSymbols.mk v n)).2.2.2
  change (Slice.len v.deref).val = v.val.length at size
  dsimp only [DriverHeaderTail.requestFrom,view]
  refine ⟨?_,globals _,rows,?_,rfl,?_,?_,rfl⟩
  · rw [construct,ite_eq_left fits]
  · rw [rows,List.length_map,size]
  · rw [DriverHeaderTail.chunkBytes,rows,DriverHeaderTail.nameBytes,List.map_map]
    rfl
  · simp only [Request.symbols,rows,List.length_map]

#print axioms request
#print axioms supply
end DriverGlobalsView
