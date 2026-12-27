import GlobalStage
import DriverProductionApplyValueAddress
import DriverProductionApplyValueSlots

/-! From the winning definition to the global value vector that the
eager loop actually reads. -/
open Aeneas Aeneas.Std Result
open BaldStage (Plan Addresses Target)
open bald_layout_assign_values bald_layout_assign_values.bald_input_types
namespace DriverProductionApplyValue

variable {ρ τ : Type} [bald_layout_assign_symbols.Foreign ρ]
    [bald_layout_assign_symbols.ForeignCalls ρ] [Foreign τ] [actual : Calls τ]
    {x : Site ρ} {c : GlobalValues.Context τ} {g : Plan} {a : Addresses} {t : Target}
    {d : LinkResolve.Defn}

def Site.origin (x : Site ρ) : InputSymbolId := ⟨x.id.file,x.id.sym⟩

def Site.place (x : Site ρ) : bald_layout_placement.Placement := ⟨x.p.out_sec,x.p.offset⟩

/-- The two catalogs give distinct types to Rust objects. Preserve the
output addresses. CallsSite also checks the selected ELF row. Deletions
and fragment maps are abstract in the caller. -/
structure Views (τ ρ : Type) [Foreign τ] [_root_.bald_layout_assign_symbols.Foreign ρ] where
  base : Calls τ
  file : ObjectFile (σ := τ) → _root_.bald_layout_assign_symbols.bald_input_types.ObjectFile (σ := ρ)
  outputs : Slice bald_layout_merge_types.OutputSection →
    Slice _root_.bald_layout_assign_symbols.bald_layout_merge_types.OutputSection
  addresses : ∀ os, (outputs os).val.map (·.addr) = os.val.map (·.addr)
  merge : Slice bald_layout_merge_types.FragMap →
    Slice _root_.bald_layout_assign_symbols.bald_layout_merge_types.FragMap
  edits : bald_layout_placement.Deletions → _root_.bald_layout_assign_symbols.bald_layout_placement.Deletions

/-- Replace only the external section_sym_value method. The callee
receives the actual file/symbol indices and placement, and a projected
view of the output tables. The caller erases error messages. -/
abbrev Views.link (views : Views τ ρ) : Calls τ :=
  { views.base with function5 := fun obj id placed outputs merge del => do
      let r ← _root_.bald_layout_assign_symbols.section_sym_value (views.file obj)
        ⟨id.file,id.sym⟩ (placed.map fun (s,p) => (s,⟨p.out_sec,p.offset⟩))
        (views.outputs outputs) (views.merge merge) (views.edits del)
      match r with
      | .Ok v => ok (.Ok v)
      | .Err _ => ok (.Err ()) }

/-- Same input symbol, same placement row. All correspondence
conditions concern the call dictionary or arguments, before evaluation. -/
structure CallsSite (c : GlobalValues.Context τ) (x : Site ρ) : Prop where
  read : ∃ obj sym row, ∃ (views : Views τ ρ),
    actual = views.link ∧
    views.file obj = x.obj ∧ views.outputs (alloc.vec.Vec.deref c.layout.sections.outsecs) = x.outs ∧
    views.edits c.deletions = x.del ∧
    Slice.index_usize c.files (UScalar.cast .Usize x.id.file) = ok obj ∧
    obj.symbols.val[x.id.sym.val]? = some sym ∧
    sym.st_info = x.sym.st_info ∧ sym.st_shndx = x.sym.st_shndx ∧ sym.st_value = x.sym.st_value ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_layout_placement.Placement))
      c.layout.sections.placements (UScalar.cast .Usize x.id.file) = ok row ∧
    row.val[x.sec.val]? = some x.place ∧
    ∀ merge, bald_layout_placement.merge.MergeRows.Insts.CoreOpsDerefDerefSliceFragMap.deref
      c.layout.sections.merge = ok merge →
      views.merge merge = x.merge

/-- Evaluate placed_section, including the reserved-section guard,
before invoking the resolver theorem. -/
theorem resolve (reg : Regular x d) (linked : CallsSite c x)
    (kept : 2 < (x.p.out_sec : Std.U32).val) {v : Std.U64} (run : x.run = ok (.Ok v))
    {i h old w} (kind : h.def = .Section x.origin) (gave : GlobalValues.Gives c i h old w) :
    w = v := by
  obtain ⟨obj,sym,row,views,calls,object,outputs,edits,file,read,info,sec,_,places,here,maps⟩ :=
    linked.read
  have lookup : Slice.index_usize obj.symbols (UScalar.cast .Usize x.origin.sym) = ok sym := by
    simp [Slice.index_usize,Site.origin,read]
  have nz : sym.st_shndx.val ≠ 0 := sec ▸ reg.defined
  have direct : sym.st_shndx.val < 0xff00 := sec ▸ reg.direct
  have real : ObjectFile.sym_real_section obj (UScalar.cast .Usize x.origin.sym) = ok (some x.sec) := by
    unfold ObjectFile.sym_real_section bald_elf_types.SHN_UNDEF bald_elf_types.SHN_LORESERVE
    have ne : (sym.st_shndx != 0#u16) = true := by simpa using fun h => nz (by rw [h])
    have lt : sym.st_shndx < 65280#u16 := direct
    simp only [lookup,bind_ok,ne,lt,ite_true,lift,SectionId.from_u32]
    rw [sec]; rfl
  have placed : placed_section obj x.origin row = ok (some (x.sec,x.place)) := by
    simp [placed_section,SymbolId.index,real,SectionId.index,core.slice.Slice.get,here,
      core.option.Try.branch,core.option.FromResidual.from_residual]
  refine GlobalValues.defined kind file lookup places placed ?_ (by rw [info]; exact reg.ordinary)
    ?_ gave
  · intro s p eq
    cases eq
    change x.p.out_sec ≠ (0#u32 : Std.U32) ∧ x.p.out_sec ≠ (1#u32 : Std.U32)
    constructor <;> intro bad <;> simp [bad] at kept
  · intro merge same
    unfold bald_layout_assign_values.bald_layout_assign_symbols.section_sym_value
    rw [calls]
    unfold Views.link
    change (do
      let r ← _root_.bald_layout_assign_symbols.section_sym_value (views.file obj)
        x.id (some (x.sec,x.p)) (views.outputs (alloc.vec.Vec.deref c.layout.sections.outsecs))
        (views.merge merge) (views.edits c.deletions)
      match r with
      | .Ok w => ok (.Ok w)
      | .Err _ => ok (.Err ())) = ok (core.result.Result.Ok v)
    unfold Site.run at run
    rw [object,outputs,edits,maps merge same,run,bind_ok]

/-- GlobalStage.Driven runs resolve_general at the same ID used by the
file map. Its output vector is the slot context's resolver table. -/
structure Generation (c : GlobalValues.Context τ) (x : Site ρ)
    (slots : Slots.FileSymbolContext) (id : Std.U32) : Prop where
  kept : DriverProductionApplyValue.swept slots id = false
  global : ∃ h, slots.resolution.globals.val[id.val]? = some h ∧
    h.def = .Section ⟨x.id.file,x.id.sym⟩
  records : ∃ gs olds swept h old, GlobalStage.Driven c swept gs olds slots.resolution.values.val ∧
    gs[id.val]? = some h ∧ h.def = .Section x.origin ∧ olds[id.val]? = some old ∧
    swept id.val = DriverProductionApplyValue.swept slots id

theorem generated {slots id} (reg : Regular x d) (linked : CallsSite c x)
    (kept : 2 < (x.p.out_sec : Std.U32).val) (target : x.target g a t d)
    (generation : Generation c x slots id) :
    ∃ v h, g.address (g.layout a t) d = some v.val ∧ v ≠ 0#u64 ∧
      DriverProductionApplyValue.Live slots id h v := by
  obtain ⟨v,run,addr,nz⟩ := target
  obtain ⟨gs,olds,swept,h,old,driven,hit,kind,prior,same⟩ := generation.records
  let i := LinkReference.Slots.index id
  have eq : i.val = id.val := by simp [i,LinkReference.Slots.index]
  obtain ⟨w,read,ran⟩ := driven.2 i h old (by rw [eq,hit]) (by rw [eq,prior])
  rw [eq,same,generation.kept] at ran
  have value := resolve reg linked kept run kind (i := i) (old := old) (w := w) (by simpa using ran)
  obtain ⟨winner,win,defn⟩ := generation.global
  refine ⟨v,winner,addr,nz,generation.kept,?_,?_,by rw [defn]; simp⟩
  · rw [eq,win]
  · rw [read,value]

#print axioms resolve
#print axioms generated

end DriverProductionApplyValue
