import LinkReferenceDynamicLibcAbiProofs

/-! A data address requested by generated Rust code is a real exported
object in the supplied libstd. The loader can still interpose another
definition according to its runtime scope. -/
namespace LinkReference.Dynamic
open Relr.Dynamic Relr.Elf Relr.Dynamic.PltX86

namespace RustStd

def ObjectRow (b : ByteArray) (imp : Import) :=
  ∃ d count raw vers addr off i s r,
    readDir b = .ok d ∧ imp.provider = d.soname ∧ imp.version = none ∧
    readSymbols b d count = .ok raw ∧ versions b d.ss d.ts d.strs count = .ok vers ∧
    d.ts.lookup 6 = some addr ∧ Relr.Mapping.mapRange d.ss b.size addr (count*24) = some off ∧
    ((symbolsOf ⟨b,0,none⟩ d vers raw).zip raw)[i]? = some (s,r) ∧
    publicRow s ∧ s.hiddenVersion = false ∧ s.versionName = none ∧
    r.name = imp.name ∧ r.info = 0x11 ∧ r.shndx < 0xff00 ∧
    let size := number b (off+i*24+16) 8
    0 < size ∧ ∃ g ∈ d.ss, g.kind = 1 ∧ g.vaddr ≤ r.value ∧ r.value+size ≤ g.vaddr+g.memsz

theorem object {b : ByteArray} {lib : Library} {imp : Import} (ok : read b = .ok lib)
    (mem : imp ∈ lib.exports) (kind : imp.kind = 1) : ObjectRow b imp := by
  unfold read at ok
  obtain ⟨d,dir,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨⟨count,_⟩,_,ok⟩ := Dir.bound ok
  obtain ⟨raw,syms,ok⟩ := Dir.bound ok
  obtain ⟨vers,vs,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  split at ok
  · next addr table =>
    split at ok
    · next off mapped =>
      obtain ⟨_,_,ok⟩ := Dir.bound ok
      cases ok
      obtain ⟨⟨i,s,r⟩,here,h⟩ := List.mem_filterMap.mp mem
      rw [exportRow] at h
      split at h
      · next valid =>
        cases h
        change r.info%16 = 1 at kind
        simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
          beq_iff_eq,decide_eq_true_eq,List.any_eq_true,Relr.Mapping.resident] at valid
        obtain ⟨⟨⟨⟨⟨pub,vis⟩,ver⟩,info⟩,defined⟩,g,seg,⟨load,lo,_⟩,hi⟩ := valid
        obtain ⟨⟨ty,sz⟩,_⟩ := info.resolve_left (by rintro ⟨eq,_⟩; omega)
        exact ⟨d,count,raw,vers,addr,off,i,s,r,dir,rfl,rfl,syms,vs,table,mapped,
          List.mk_mem_indexed_iff_getElem?.mp here,pub,vis,ver,rfl,ty,defined,sz,g,seg,load,lo,hi⟩
      · contradiction
    · contradiction
  · contradiction

end RustStd

namespace Libc

/-- A strong data import selects the same spelled, unversioned object
through its GLOB_DAT cell after any sequence of lazy calls. -/
theorem rustData {x : Image} {b src : ByteArray} {lib : RustStd.Library}
    (c : Certificate x b) (std : RustStd.read src = .ok lib) (used : x.rust = some lib)
    {i : Nat} {imp : Import} (row : x.job.imports[i]? = some imp)
    (provider : imp.provider = lib.soname) (kind : imp.kind = 1)
    (strong : x.job.weakImports.contains imp = false)
    {a : Access} (load : a ∈ x.fixups.indirect) (index : a.sym = i+1)
    (bias : Nat) {scope : List Relr.Dynamic.Symbol} (ok : Lazy.ready policy scope c.obj)
    (calls : List Relr.Dynamic.Request) :
    let p := addr x.layout.spots ".text" + a.offset
    let dest := x.fixups.target x.layout.spots a
    RustStd.ObjectRow src imp ∧ c.obj.raw[i+1]? = some ⟨imp.name,0x11,0,0,0⟩ ∧
    a.operand.Intact b p ∧ rip (bias+(p+a.operand.width)) (number b p 4) = bias+dest ∧
    ∃ s v, c.obj.symbols[i+1]? = some s ∧ s.name = imp.name ∧ s.versionName = none ∧
      ResolvedWith false scope s v ∧ peek 8 (afterCalls c.obj scope calls).mem dest = v % 2^64 := by
  have hit := List.all_eq_true.mp c.application.bound (i,imp)
    (List.mk_mem_indexed_iff_getElem?.mpr row)
  have exportRow : imp ∈ lib.exports := by
    simpa [matchesProvider,external,system,used,provider] using hit
  have obj := RustStd.object std exportRow kind
  have unversioned : imp.version = none := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,v,_⟩ := obj
    exact v
  obtain ⟨code,reach,s,sym,req,_⟩ := indirectAccess c load bias
  obtain ⟨_,w,eq,_,name,ver⟩ := publishedVersion c.published row
  rw [index,eq] at sym
  cases Option.some.inj sym
  have raw := importRow c.published row
  rw [strong,kind] at raw
  have got := (Lazy.history ok calls).rows _ req
  simp only [Lazy.startup,Value] at got
  obtain ⟨v,win,word⟩ := got
  exact ⟨obj,raw,code,reach,s,v,eq,name,ver.trans unversioned,win,word⟩

end Libc
end LinkReference.Dynamic
