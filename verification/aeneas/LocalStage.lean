import LocalValues
import SymbolStage

/-! The values of local symbols in the terms of stage 85. Every translation has types of its own
for the same Rust structures, so their fields are compared as numbers. -/
open Aeneas Aeneas.Std Result
namespace LocalStage
open LinkObjects LinkPlan LinkReference
open BaldStage (Plan Addresses Target)
open bald_layout_local_value bald_layout_local_value.bald_input_types bald_layout_local_value.bald_layout_placement
open bald_layout_local_value.bald_layout_merge_types
variable {σ τ : Type} [Foreign σ] [Calls σ] [bald_output_apply_types.Foreign τ]

/-- The row of a section, as later stages read it. -/
def row (p : Placement) : bald_output_apply_types.bald_layout_placement.Placement := ⟨p.out_sec,p.offset⟩

theorem row_output (p : Placement) : (row p).out_sec.output_section = p.out_sec.output_section := by
  unfold row bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section PlacementTarget.output_section
  rw [bald_output_apply_types.bald_layout_placement.PlacementTarget.MERGE,PlacementTarget.MERGE]
  rfl

/-- The output sections have the addresses of the finished layout. -/
structure Same (l : LocalValues.Tables σ) (s : BaldStage.Sections) (a : Addresses) : Prop where
  count : l.outsecs.val.length = s.outputs.length
  addresses : ∀ (k : Nat) x, l.outsecs.val[k]? = some x → SymbolStage.At a k x.addr.val

/-- A local symbol of a section that is copied as a whole gets the address of its definition. -/
theorem placed_whole {d : BaldStage.Demand} {sizes : List Nat} {s : BaldStage.Sections} {m : BaldStage.Match} {b : BaldStage.Binding τ}
    {a : Addresses} {g : Plan} {t : Target} (arranged : BaldStage.Arranged d sizes s m b t g)
    (numbered : BaldStage.Numbered s m b t.job.source.input) (files : (m.slots ++ m.note.toList).Nodup)
    (distinct : ((g.layout a t).map Base.id).Nodup) {l : LocalValues.Tables σ} (same : Same l s a) {file i : Std.Usize}
    {obj : LocalValues.Object σ} {sym sec} {p : Placement} (reads : LocalValues.Reads l file obj i sym (some (sec,p)))
    (defined : sym.st_shndx.val ≠ 0) (abs : sym.st_shndx.val ≠ 0xfff1) (elf64 : obj.elf32 = false)
    (inside : file.val < m.slots.length) (placed : s.placements file.val sec.val = some (row p)) {c : LinkResolve.Defn}
    (value : c.value = sym.st_value.val) (own : c.sectionId = m.section file.val sec.val)
    (alone : ∀ e ∈ g.entries, e.owner ≠ c.sectionId ∧ e.id ≠ c.sectionId) {q : Part} (mem : q ∈ g.parts t)
    (part : q.block.id = c.sectionId)
    (room : ∀ x ∈ l.outsecs.val, x.addr.val + p.offset.val + sym.st_value.val < 2^64) {v : SymbolValue}
    (run : LocalValues.Gives l file obj i v) : g.address (g.layout a t) c = some v.val := by
  obtain ⟨o,_,out,found,address⟩ := SymbolStage.address_of_spots arranged numbered files distinct inside sec.hBounds placed own
    alone mem part
  have lt : o.val < l.outsecs.val.length := same.count ▸ (List.getElem?_eq_some_iff.mp found).1
  have at_ : l.outsecs.val[o.val]? = some l.outsecs.val[o.val] := List.getElem?_eq_getElem lt
  rw [address _ (same.addresses _ _ at_),LocalValues.ordinary reads defined abs elf64 (o := o) (row_output p ▸ out) at_ run,
    Nat.mod_eq_of_lt (room _ (List.getElem_mem lt)),value]
  rfl

/-- One of a merged section gets the address of its place in the entry that holds it, if `section_sym_value` gives that. -/
theorem placed_merged {a : Addresses} {g : Plan} {t : Target} {l : LocalValues.Tables σ} {file i : Std.Usize} {obj : LocalValues.Object σ}
    {sym sec} {p : Placement} (reads : LocalValues.Reads l file obj i sym (some (sec,p))) (defined : sym.st_shndx.val ≠ 0)
    (kind : p.out_sec.val = 2) (elf64 : obj.elf32 = false) {c : LinkResolve.Defn} {n : Nat}
    -- `SymbolStage.entry_of_tables` proves this about the same function in another translation.
    (value : ∃ w : Std.U64, w.val = n ∧ ∀ id del, id.sym.val = i.val →
      bald_layout_local_value.bald_layout_assign_symbols.section_sym_value obj id (some (sec,p)) l.outsecs l.merge del = ok (.Ok w))
    (gives : g.address (g.layout a t) c = some n) {v : SymbolValue} (run : LocalValues.Gives l file obj i v) :
    g.address (g.layout a t) c = some v.val := by
  obtain ⟨w,is,value⟩ := value
  rw [LocalValues.merged reads defined kind elf64 value run,is,gives]

/-- What the tables say about a local symbol, for each kind of definition. `n` is the address of its definition in the reference. -/
inductive Described (s : BaldStage.Sections) (m : BaldStage.Match) (a : Addresses) (g : Plan) (t : Target) (l : LocalValues.Tables σ)
    (file i : Std.Usize) (obj : LocalValues.Object σ) (sym : bald_elf_abi.Sym) (c : LinkResolve.Defn) (n : Nat) : Prop
  /-- The section is copied as a whole. -/
  | whole {sec p q} : LocalValues.Reads l file obj i sym (some (sec,p)) → sym.st_shndx.val ≠ 0 → sym.st_shndx.val ≠ 0xfff1 →
      s.placements file.val sec.val = some (row p) → c.sectionId = m.section file.val sec.val →
      (∀ e ∈ g.entries, e.owner ≠ c.sectionId ∧ e.id ≠ c.sectionId) → q ∈ g.parts t → q.block.id = c.sectionId →
      (∀ x ∈ l.outsecs.val, x.addr.val + p.offset.val + sym.st_value.val < 2^64) → Described s m a g t l file i obj sym c n
  /-- The section is merged. `SymbolStage.entry_of_tables` proves the last part about the same function in another translation. -/
  | merged {sec p} : LocalValues.Reads l file obj i sym (some (sec,p)) → sym.st_shndx.val ≠ 0 → p.out_sec.val = 2 →
      (∃ w : Std.U64, w.val = n ∧ ∀ id del, id.sym.val = i.val →
        bald_layout_local_value.bald_layout_assign_symbols.section_sym_value obj id (some (sec,p)) l.outsecs l.merge del = ok (.Ok w)) →
      Described s m a g t l file i obj sym c n
  /-- An absolute symbol. `SymbolValues.absolute` proves the last part about the other translation. -/
  | absolute : LocalValues.Reads l file obj i sym none → sym.st_shndx.val = 0xfff1 → c.sectionId ∈ t.job.absoluteIds →
      (∀ id del, id.sym.val = i.val →
        bald_layout_local_value.bald_layout_assign_symbols.section_sym_value obj id none l.outsecs l.merge del = ok (.Ok sym.st_value)) →
      Described s m a g t l file i obj sym c n
  /-- The first symbol of each table has no definition. -/
  | undefined {at_} : LocalValues.Reads l file obj i sym at_ → sym.st_shndx.val = 0 → sym.st_value.val = 0 → c.sectionId ∈ t.job.absoluteIds →
      Described s m a g t l file i obj sym c n

/-- **The field `values` of `AddressedStage.Valued` for local symbols.** `visit` gives each the address of its definition. -/
theorem value {d : BaldStage.Demand} {sizes : List Nat} {s : BaldStage.Sections} {m : BaldStage.Match} {b : BaldStage.Binding τ}
    {a : Addresses} {g : Plan} {t : Target} (sited : BaldStage.Sited t) (scanned : BaldStage.Scanned t)
    (arranged : BaldStage.Arranged d sizes s m b t g) (merged : BaldStage.Merged s m b t g)
    (numbered : BaldStage.Numbered s m b t.job.source.input) (files : (m.slots ++ m.note.toList).Nodup)
    (distinct : ((g.layout a t).map Base.id).Nodup) {l : LocalValues.Tables σ} (same : Same l s a) {file i : Std.Usize}
    {obj : LocalValues.Object σ} (elf64 : obj.elf32 = false) (inside : file.val < m.slots.length) {sym} {c : LinkResolve.Defn}
    (value : c.value = sym.st_value.val) {n : Nat} (described : Described s m a g t l file i obj sym c n)
    (gives : g.address (g.layout a t) c = some n) {v : SymbolValue} (run : LocalValues.Gives l file obj i v) : v.val = n := by
  cases described with
  | whole reads defined abs placed own alone mem part room =>
    exact Option.some.inj ((placed_whole arranged numbered files distinct same reads defined abs elf64 inside placed value own alone mem part
      room run).symm.trans gives)
  | merged reads defined kind w => exact Option.some.inj ((placed_merged reads defined kind elf64 w gives run).symm.trans gives)
  | absolute reads abs outside own =>
    rw [LocalValues.absolute reads abs elf64 own run,BaldStage.address_constant sited scanned merged outside gives,value]
  | undefined reads none_ zero outside =>
    rw [LocalValues.undefined reads none_ run,BaldStage.address_constant sited scanned merged outside gives,value,zero]

#print axioms value
#print axioms placed_whole
#print axioms placed_merged
end LocalStage
