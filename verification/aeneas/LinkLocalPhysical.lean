import LinkLocalRead
import Lean

/-! Apply the translated planner's local lookup to the file and symbol
named by a live RELA entry. No global map or symbol address is supplied. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types Relr.Extracted.Reader
open LinkPlan LinkLayout LinkResolve LinkObjects Relr.Elf
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem physical {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site} {k : Nat}
    (prepared : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (internal : external k = false) :
    ∃ ms p idx b f sec pos s spelling d resolved,
      r.members = .ok ms ∧ p ∈ j.parts ∧ Origin (r.regular ++ ms) p idx b f sec ∧
      Rela b f sec pos ∧ Binding.Reads b f (number b (pos+12) 4) s spelling ∧
      Binding.SectionField (Binding.extra b f) (number b (pos+12) 4) s.shndx.val resolved ∧
      k = localKey idx (number b (pos+12) 4) ∧ lookup j.source.input k = some d ∧
      a.owner = p.block.id ∧ d.size = s.size.val ∧
      ∀ (ctx : LocalLayout) (obj : ObjectFile) (file index : Std.Usize),
        file.val = idx → index.val = number b (pos+12) 4 →
        file.val ≤ Std.U32.rMax → index.val ≤ Std.U32.rMax →
        obj.elf32 = false → obj.symbols.val[index.val]? = some (symbol s) →
        (s.shndx.val = 0xffff → obj.shndx_ext.val[index.val]? = some (scalar resolved)) →
        (resolved ≠ inputAbs →
          Placed ctx file resolved (atId l (resolved + LinkIndex.stride * idx)).address) →
        ∃ v, value ctx file obj index = ok v ∧ v.val = target l d := by
  obtain ⟨ms,p,idx,b,f,sec,pos,sym,archive,mem,src,table,real,row,
    _,_,owner,_,nm,win,placed⟩ := local_origin prepared image live named internal
  have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
  obtain ⟨s,spelling,read,same,field,_⟩ := Binding.read_projected size src.2.1 row
  refine ⟨ms,p,idx,b,f,sec,pos,s,spelling,_,sym.sect,archive,mem,src,real,read,field,nm,win,
    owner,same.size.symm,?_⟩
  intro ctx obj file index fileId symbolId fits small wide cell extra base
  rcases placed with ⟨abs,addr⟩ | ⟨nz,lt,bound⟩
  · rw [addr]
    exact absoluteRead same cell wide abs fits small
  · have limit := Nat.lt_trans lt table.2.1
    have supplied := base (by unfold inputAbs; omega)
    rw [← symbolId] at field
    exact ordinary same cell wide (field.transfer extra) nz limit supplied
      (lt_of_le_of_lt (Nat.le_add_right _ _) bound)

run_cmd do
  for thm in [``Locals.value, ``bald_layout_assign_symbols.section_sym_value,
      ``missing, ``missingFile, ``undefined, ``discarded, ``assigned, ``absolute,
      ``assignedAt, ``sectionAt, ``ordinary, ``absoluteRead, ``physical] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {thm}"

end LinkReference.LocalValue
