import LinkLocalRead
import Lean

/-! Apply the translated planner's local lookup to the file and symbol
named by a live RELA entry. No global map or symbol address is supplied. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types
open LinkPlan LinkLayout LinkResolve LinkObjects Relr.Elf
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem physical {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site} {k : Nat}
    (prepared : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r) (direct : Binding.Direct r)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (internal : external k = false) :
    ∃ ms p idx b f sec pos s spelling d,
      r.members = .ok ms ∧ p ∈ j.parts ∧ Origin (r.regular ++ ms) p idx b f sec ∧
      Rela b f sec pos ∧ Binding.Reads b f (number b (pos+12) 4) s spelling ∧
      k = localKey idx (number b (pos+12) 4) ∧ lookup j.source.input k = some d ∧
      a.owner = p.block.id ∧ d.size = s.size.val ∧
      ∀ (ctx : LocalLayout) (obj : ObjectFile) (file index : Std.Usize),
        file.val = idx → index.val = number b (pos+12) 4 →
        file.val ≤ Std.U32.rMax → index.val ≤ Std.U32.rMax →
        obj.elf32 = false → obj.symbols.val[index.val]? = some (symbol s) →
        (s.shndx.val ≠ shnAbs →
          Placed ctx file s.shndx.val (atId l (s.shndx.val + LinkIndex.stride * idx)).address) →
        ∃ v, value ctx file obj index = ok v ∧ v.val = target l d := by
  obtain ⟨ms,p,idx,b,f,sec,pos,sym,archive,mem,src,table,real,row,
    _,_,owner,_,nm,win,placed⟩ := local_origin prepared image live named internal
  have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
  obtain ⟨s,spelling,read,same⟩ := Binding.read_row size table row
  refine ⟨ms,p,idx,b,f,sec,pos,s,spelling,_,archive,mem,src,real,read,nm,win,
    owner,same.size.symm,?_⟩
  intro ctx obj file index fileId symbolId fits small wide cell base
  rcases placed with ⟨abs,addr⟩ | ⟨nz,lt,bound⟩
  · rw [addr]
    exact absoluteRead same cell wide abs fits small
  · have small := Nat.lt_trans lt
      (direct ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩) f src.2.1)
    have supplied := base (by rw [same.sect.direct small]; unfold shnAbs; omega)
    rw [same.sect.direct small] at supplied
    exact ordinary same cell wide nz small supplied (lt_of_le_of_lt (Nat.le_add_right _ _) bound)

run_cmd do
  for thm in [``Locals.value, ``bald_layout_assign_symbols.section_sym_value,
      ``missing, ``missingFile, ``undefined, ``discarded, ``assigned, ``absolute,
      ``ordinary, ``absoluteRead, ``physical] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {thm}"

end LinkReference.LocalValue
