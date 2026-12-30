import SymbolValues
import StartupTable

/-! The address that Bald puts into a row of `.rela.iplt` is the resolver of an indirect function of the inputs, as `StartupTable.Own` asks. `finish` in `bald-layout-assign-finish` gets
it from `section_sym_value`, with the symbol and the place of its section. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (Case)
open bald_layout_assign_symbols bald_layout_assign_symbols.bald_input_types bald_layout_assign_symbols.bald_layout_merge_types bald_layout_assign_symbols.bald_layout_placement
namespace ResolverHome
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- `f` and `j` are the claim's file and symbol. It has the definition at the same offset of section `n`, whose place in the image is the one that Bald gave it. -/
theorem own {c : Case} (obj : ObjectFile) (id : InputSymbolId) (sec : SectionId) (p : Placement) (outs : Slice OutputSection) (merge : Slice FragMap) (del : Deletions)
    {sym : SymbolValues.Sym} (row : obj.symbols.val[id.sym.val]? = some sym) (abs : sym.st_shndx.val ≠ 0xfff1) (elf64 : obj.elf32 = false) (still : del.moves_symbols = ok false)
    {o : OutputSectionId} (output : p.out_sec.output_section = ok (some o)) {s : OutputSection} (there : outs.val[o.val]? = some s)
    (room : s.addr.val+p.offset.val+sym.st_value.val < 2^64) {f j g n : Nat} (file : f < c.link.source.files.size) (symbol : j < c.link.source.files[f]!.symbols.size)
    (kind : c.plan.kind (c.link.key f j) = 10) (place : c.place (c.link.key f j) = .inside g n sym.st_value.val) (base : c.places.base[(g,n)]? = some (s.addr.val+p.offset.val))
    {v : Std.U64} (ran : section_sym_value obj id (some (sec,p)) outs merge del = ok (.Ok v)) : StartupTable.Own c v.val := by
  obtain ⟨w,run,is⟩ := SymbolValues.placed obj id sec p outs merge del row abs elf64 still output there
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective (run.symm.trans ran))
  refine ⟨f,j,g,n,_,file,symbol,kind,place,?_⟩
  unfold Case.home
  rw [base,is,Nat.mod_eq_of_lt room]; rfl

#print axioms own
end ResolverHome
