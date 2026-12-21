import LinkReferenceDynamic

namespace LinkReference.Dynamic
open Relr.Dynamic

variable {j : Job} {b : ByteArray}

/-- Construction alone establishes the field equations. The independent
reader additionally checks the dynamic directory, versions and lookup. -/
theorem linked (ok : link j = .ok b) :
    (plan j).Present b ∧ ∃ c, audit j b = .ok c ∧ Indexed c.obj := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := Dir.bound ok
    cases ok
    exact ⟨built made,c,read,indexed c.obj⟩
  · contradiction

/-- Both hash formats must find the planned row under its input spelling,
including when several names visit the same bucket. -/
theorem searchable (c : Certificate j b) {i : Nat} {s : Relr.Elf.Objects.Symbol}
    (row : j.exports[i]? = some s) :
    let o := c.obj
    let sym := definition j (plan j).spots s
    o.raw[i+1]? = some ⟨s.name,s.info,0,sym.shndx,sym.value⟩ ∧
    ∃ tables, HashIndex.decode b o.dir.ss o.dir.ts = .ok (o.raw.length,tables) ∧
      tables ≠ [] ∧ ∀ t ∈ tables,
        i+1 ∈ t.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) s.name := by
  intro o sym
  obtain ⟨_,_,raw,_,pub⟩ := c.published
  have found : o.raw[i+1]? = some (DynSym.mk s.name s.info 0 sym.shndx sym.value) := by
    simp [o,raw,expected,symbols,row,sym,definition]
  obtain ⟨ts,h,ne,each⟩ := (indexed o).lookup
  have src : o.src.bytes = b := congrArg Source.bytes c.source
  rw [src] at h
  refine ⟨found,ts,h,ne,fun t ht => (each t ht _ _).mpr ⟨?_,?_⟩⟩
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp row
    rw [show publicIndices o.symbols = _ from pub]
    simp only [List.mem_range']
    exact ⟨i,lt,by omega⟩
  · simp [found]

/-- The loader sees every initialized byte at the assigned address. -/
theorem loaded (c : Certificate j b) {p : Piece} (hp : p ∈ j.pieces)
    {i x : Nat} (hx : p.content[i]? = some x) :
    let base := addr (plan j).spots p.label
    base % p.align = 0 ∧
    Relr.Mapping.loadedByte c.obj.dir.ss (Relr.Elf.bytes b) (base+i) = some x := by
  obtain ⟨s,hs,pos,aligned,body,mapped⟩ := c.covered p hp
  have mem : Cell.mk (0+i) 1 x ∈ s.chunk.body := by
    rw [body]
    exact List.mem_map.mpr ⟨(i,x),List.mk_mem_indexed_iff_getElem?.mpr hx,rfl⟩
  have val := field c.present hs mem
  have byte : Relr.Elf.bytes b (s.pos+i) = x := by
    simpa [Relr.Elf.number,Relr.Store.read,Relr.value] using val
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have h := (Relr.Mapping.loaded_range (header_sound c.obj.directoryRead).loads
    mapped (Relr.Elf.bytes b) i lt).2
  dsimp only
  rw [← pos,h,byte]
  exact ⟨aligned,rfl⟩

end LinkReference.Dynamic
