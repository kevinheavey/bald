import LinkReferenceDynamicSelectionProofs
import LinkReferenceDynamicTlsConsumer
import LinkReferenceDynamicVersionProofs
import LinkReferenceDynamicGotProofs
import LinkReferenceDynamicZeroProofs
import LinkReferenceDynamicCommonProofs

/-! Libraries, weak imports and tentative definitions in the older description of
a link. `SystemLinkChosenProofs` has the same results for planned images. -/
namespace LinkReference.Dynamic

namespace Selection

theorem published {j : Job} {b : ByteArray} {x : Inputs} {ds : List Library}
    (c : Certificate j b) (run : x.selection = some ds) (accepted : check x j.needed = .ok ()) :
    c.obj.dir.needed = (selected ds).map Library.soname ∧
    c.obj.dir.needed.Nodup ∧ c.obj.dir.needed.Sublist (ds.map Library.soname) := by
  have eq : j.needed = (selected ds).map Library.soname := by
    simpa [check,Relr.Elf.need,Matches,run] using accepted
  have names : c.obj.dir.needed = j.needed := c.published.2.1
  rw [names,eq]
  exact ⟨rfl,unique ds,(ordered ds).map Library.soname⟩

/-- A PIE adds its system ABI dependencies and a GD use adds the
loader. Between them the consumer emits exactly the retained providers. -/
theorem publishedTLS {y : TlsUse.Image} {b : ByteArray} {x : Inputs} {ds : List Library}
    (c : TlsUse.Certificate y b) (run : x.selection = some ds)
    (accepted : check x (y.direct) = .ok ()) :
    let retained := (selected ds).map Library.soname
    let abi := y.job.imports.filter fun i =>
      i.kind != 6 && i != TlsUse.service && !i.provider.isEmpty && !retained.contains i.provider
    c.obj.dir.needed = (abi.map Import.provider).eraseDups ++ retained ++
      (if y.job.imports.contains TlsUse.service then [TlsUse.loader] else []) ∧
    retained.Nodup ∧ retained.Sublist (ds.map Library.soname) := by
  have eq : y.direct = (selected ds).map Library.soname := by
    simpa [check,Relr.Elf.need,Matches,run] using accepted
  obtain ⟨_,names,_,_,_,actual,_⟩ := c.published
  refine ⟨?_,unique ds,(ordered ds).map Library.soname⟩
  rw [names,actual,TlsUse.needed,eq]

end Selection

section
open Relr.Dynamic

variable {j : Job} {b : ByteArray} {imp : Import} {i : Nat}

/-- An imported symbol's binding comes from the declarations in the
consumer. The definition in the provider can have either binding. -/
theorem importBinding {o : Dso} {m : Map} {extra : List (Option Relr.Dynamic.Request)}
    (pub : PublishesAt j o m extra) (row : j.imports[i]? = some imp) (kind : imp.kind < 16) :
    ∃ s, o.symbols[i+1]? = some s ∧ s.defined = false ∧ s.visibility = 0 ∧
      s.bindLocal = false ∧ s.weak = j.weakImports.contains imp := by
  have raw := importRow pub row
  have bind : ((if j.weakImports.contains imp then 32 else 16)+imp.kind)/16 =
      (if j.weakImports.contains imp then 2 else 1) := by split <;> omega
  simp only [Dso.symbols,symbolsOf,List.getElem?_map,List.indexed,List.getElem?_indexedFrom,
    raw,Option.map_some,Nat.zero_add]
  simp only [interpret,bind]
  cases j.weakImports.contains imp <;> simp

/-- For an absent optional definition, the GOT word remains zero after
any history. A caller can therefore test it before invoking the PLT. -/
theorem weakZero (c : Certificate j b) (row : j.imports[i]? = some imp)
    (kind : imp.kind < 16) (weak : imp ∈ j.weakImports)
    {r : Access} (use : r ∈ j.fixups.indirect) (index : r.sym = i+1) :
    let site := j.fixups.target (plan j).spots r
    ∃ s, c.obj.symbols[i+1]? = some s ∧ s.weak = true ∧
      (search false (scopeOf c.group.objects) s = none →
        ∀ history, Relr.Elf.peek 8 (c.group.after c.obj history).mem site = 0) := by
  intro site
  obtain ⟨s,sym,_,vis,ext,w⟩ := importBinding c.published row kind
  have isWeak : s.weak = true := w.trans (List.contains_iff_mem.mpr weak)
  refine ⟨s,sym,isWeak,?_⟩
  intro absent history
  have zero := missing_import vis ext absent
  rw [isWeak,ite_eq_left rfl] at zero
  obtain ⟨t,ht,req⟩ := gotRequest c use
  rw [index,show c.obj.symbols[i+1]? = _ from sym] at ht
  cases ht
  have valid := (((Lazy.group_sound c.group).2.2 c.obj (inScope c)).2.2.2.2 history).1
  obtain ⟨v,win,word⟩ := valid.rows _ (List.mem_iff_getElem?.mpr ⟨_,req⟩)
  have addr := (resolve_iff ..).mpr win
  rw [zero] at addr
  cases addr
  exact word

end

namespace Batch.Common
open Relr.Elf Relr.Dynamic

variable {fs : List ObjectFile} {gs out : List Group} {ds : List Objects.Symbol}
    {q : LinkResolve.Common}

/-- Even after arbitrary lazy calls, each requested byte of the
allocated definition is in memory only, aligned and initially zero. -/
theorem loaded {j : Job} {b : ByteArray} (c : Certificate j b)
    (ok : install fs gs = .ok (out,ds)) (mem : q ∈ allocations fs)
    (kept : ∀ g ∈ out, g.piece.label = ".bss" → g.piece ∈ j.pieces) :
    ∃ d ∈ ds, d.name = q.name ∧ d.info = 0x11 ∧ d.size = q.size ∧
      let base := addr (plan j).spots ".bss" + d.value
      base % q.alignment = 0 ∧
      ∀ calls i, i < q.size → Relr.Mapping.offsetOf c.obj.dir.ss (base+i) = none ∧
        Relr.Mapping.loadedByte c.obj.dir.ss (bytes b) (base+i) = some 0 ∧
        (c.group.after c.obj calls).mem (base+i) = 0 := by
  obtain ⟨g,hg,⟨name,_,_,_,_,_,_,_,each,_⟩,_⟩ := planned ok mem
  obtain ⟨d,hd,eq,info,_,size,_,div,al,_,bound⟩ := each q mem
  obtain ⟨s,_,pos,aligned,_,_,zero⟩ := c.covered g.piece (kept g hg name)
  rw [pos,name] at aligned
  have start := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero div) (Nat.dvd_of_mod_eq_zero aligned)
  refine ⟨d,hd,eq,info,size,Nat.mod_eq_zero_of_dvd (Nat.dvd_add start (Nat.dvd_of_mod_eq_zero al)),?_⟩
  intro calls i lt
  have tail := zero name
  rw [pos,name] at tail
  rw [Nat.add_assoc]
  exact zeroAfter c.group tail calls (by omega)

end Batch.Common
end LinkReference.Dynamic
