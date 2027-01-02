import DriverGlobalsView
import OutputHeaderLayout
import ParLaws

/-! OutputHeaderLayout leaves GlobalSymbols abstract. Use its bounded records from LayoutTypes and interpret an indexed
local chunk by its selected input records in order. -/
namespace DriverGlobalsView
open Aeneas Aeneas.Std Result bald_layout_types.bald_layout_records

structure WithGlobals (δ : Type) where
  base : δ

variable {δ : Type} [bald_output_header_layout.Foreign δ]

abbrev HeaderSymbol := bald_output_header_layout.bald_elf_abi.Sym × Slice Std.U8

abbrev layout (δ : Type) [f : bald_output_header_layout.Foreign δ] : bald_output_header_layout.Foreign (WithGlobals δ) :=
  { f with type18 := List HeaderSymbol, type22 := Bounded }


/-- These are independent extractions of the same ABI record. Keep all
six fields as well as the complete name slice, without decoding it. -/
def symbol (s : Symbol) : HeaderSymbol :=
  (⟨s.1.st_name,s.1.st_info,s.1.st_other,s.1.st_shndx,s.1.st_value,s.1.st_size⟩,s.2)

def source (s : HeaderSymbol) : Symbol :=
  (⟨s.1.st_name,s.1.st_info,s.1.st_other,s.1.st_shndx,s.1.st_value,s.1.st_size⟩,s.2)

theorem inverse (s : Symbol) : source (symbol s) = s := rfl
theorem restore (s : HeaderSymbol) : symbol (source s) = s := rfl

def mapped {A B : Type} (fn : A → B) (v : alloc.vec.Vec A) : alloc.vec.Vec B :=
  ⟨.from (v.val.map fn) (by rw [List.length_map]; exact v.slice.property)⟩

theorem mapped_val {A B : Type} (fn : A → B) (v : alloc.vec.Vec A) :
    (mapped fn v).val = v.val.map fn := by
  simp [mapped,alloc.vec.Vec.val,Slice.from_val]

/-- The representation used in the header layout. -/
def store (v : alloc.vec.Vec Symbol) (n : Std.Usize) (h : n.val ≤ v.val.length) :
    Bounded HeaderSymbol :=
  ⟨⟨mapped symbol v,n⟩,by change n.val ≤ (mapped symbol v).val.length; rwa [mapped_val,List.length_map]⟩

theorem installed (v : alloc.vec.Vec Symbol) (n : Std.Usize) (h : n.val ≤ v.val.length) :
    GlobalSymbols.new (mapped symbol v) n = ok (some (store v n h).val) := by
  rw [construct,ite_eq_left (show n.val ≤ (mapped symbol v).val.length from (store v n h).property)]
  rfl

/-- Every value in the chosen interpretation is produced by the Rust
constructor. No corresponding claim holds for arbitrary private fields. -/
theorem reachable (g : Bounded HeaderSymbol) :
    GlobalSymbols.new g.val.records g.val.local_count = ok (some g.val) := by
  rw [construct,ite_eq_left g.property]

def chunks (width : Nat) (g : Bounded HeaderSymbol) :=
  (bald_par.pieces width g.val.records.deref).map (·.val)

theorem ordered (width : Nat) (pos : 0 < width) (g : Bounded HeaderSymbol) :
    (chunks width g).flatten = g.val.records.val :=
  (ParLaws.pieces_flatten width pos _).trans (access g.val).2.2.1

theorem positions (width : Nat) (pos : 0 < width) (v : alloc.vec.Vec Symbol)
    (n : Std.Usize) (h : n.val ≤ v.val.length) (i : Nat) :
    (chunks width (store v n h)).flatten[i]? = v.val[i]?.map symbol := by
  rw [ordered width pos]
  change (mapped symbol v).val[i]? = _
  rw [mapped_val,List.getElem?_map]

/-- Read the committed records back into the accessor extraction. -/
def records (g : Bounded HeaderSymbol) := mapped source g.val.records

theorem reconstruct (g : Bounded HeaderSymbol) :
    (records g).val.map symbol = g.val.records.val := by
  simp [records,mapped_val,List.map_map,Function.comp_def,restore]

theorem count (g : Bounded HeaderSymbol) :
    (records g).val.length = g.val.records.val.length := by
  rw [records,mapped_val,List.length_map]

theorem roundTrip (v : alloc.vec.Vec Symbol) (n : Std.Usize) (h : n.val ≤ v.val.length) :
    records (store v n h) = v := by
  apply alloc.vec.Vec.ext
  change (mapped source (mapped symbol v)).val = _
  simp [mapped_val,List.map_map,Function.comp_def,inverse]

/-- The accessor ignores local chunks and optional provenance. Hold these
arbitrary, so this works for their actual values without an origins decoder. -/
theorem observe {σ : Type} [bald_layout_types.Foreign σ] (p : bald_layout_types.SymtabPlan (σ := σ))
    (g : Bounded HeaderSymbol) :
    let v := records g
    let n := g.val.local_count
    GlobalSymbols.new v n = ok (some ⟨v,n⟩) ∧
    bald_layout_types.SymtabPlan.globals {p with global_syms := ⟨v,n⟩} = ok (v.deref,n) ∧
    v.deref.val.map symbol = g.val.records.val ∧
    n.val ≤ (Slice.len v.deref).val := by
  have bound : g.val.local_count.val ≤ (records g).val.length := by
    rw [count]
    exact g.property
  have facts := (access (GlobalSymbols.mk (records g) g.val.local_count)).2.2
  refine ⟨?_,globals _,?_,?_⟩
  · rw [construct,ite_eq_left bound]
  · exact (congrArg (List.map symbol) facts.1).trans (reconstruct g)
  · exact bound.trans_eq facts.2.symm

/-- The real output-header conversion never reads the symbol records.
Changing them leaves even failure of that call unchanged. The later
tail request, in contrast, consumes their length and prefix. -/
theorem header (l : @bald_output_header_layout.bald_layout_types.Layout (WithGlobals δ) (layout δ))
    (g : Bounded HeaderSymbol) :
    letI := layout δ
    bald_output_header_layout.of {l with symbols.symtab.global_syms := g} =
      bald_output_header_layout.of l := by
  rfl

#print axioms header
#print axioms reconstruct
#print axioms count
#print axioms roundTrip
#print axioms observe
#print axioms inverse
#print axioms restore
#print axioms installed
#print axioms reachable
#print axioms ordered
#print axioms positions
end DriverGlobalsView
