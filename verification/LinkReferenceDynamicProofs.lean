import LinkReferenceDynamicTlsProofs
import LinkReferenceDynamic
import DynSearch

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

/-- Any filesystem inventory entry containing these bytes presents the
requested tag to the path searcher, independently of aliases and bias.
A present path occupies a terminated string in the mapped DT_STRTAB. -/
theorem searchPath (c : Certificate j b) (e : Search.Entry) (file : e.src.bytes = b) :
    c.obj.dir.ts.lookup j.otherTag = none ∧ Search.rawTag e c.obj.dir j.searchTag = .ok j.runpath ∧
    ∀ p, j.runpath = some p → ∃ i, c.obj.dir.ts.lookup j.searchTag = some i ∧
      Dir.StringAt b c.obj.dir.strs i p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨old,path⟩,_⟩ := c.published
  have src : c.obj.src.bytes = b := congrArg Source.bytes c.group.rootRead
  have tag : Search.rawTag e c.obj.dir j.searchTag = .ok j.runpath := by
    have h : (Search.rawTag e c.obj.dir j.searchTag).toOption = some j.runpath := by
      unfold Search.rawTag
      rw [file.trans src.symm]
      exact path
    cases eq : Search.rawTag e c.obj.dir j.searchTag <;> simp [eq,Except.toOption] at h
    exact congrArg Except.ok h
  refine ⟨old,tag,fun p requested => ?_⟩
  rw [requested] at tag
  simpa only [file] using Search.rawTag_sound tag

/-- All emitted hash tables must find the planned row under its input spelling,
including when several names visit the same bucket. -/
theorem searchable (c : Certificate j b) {i : Nat} {s : Export}
    (row : j.exports[i]? = some s) :
    let o := c.obj
    let sym := definition j (plan j).spots s
    o.raw[j.imports.length+1+i]? = some ⟨s.name,s.info,s.other,sym.shndx,sym.value⟩ ∧
    ∃ tables, HashIndex.decode b o.dir.ss o.dir.ts = .ok (o.raw.length,tables) ∧
      tables ≠ [] ∧ ∀ t ∈ tables,
        j.imports.length+1+i ∈ t.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) s.name := by
  intro o sym
  obtain ⟨_,_,raw,_,_,_,_,pub,_⟩ := c.published
  have found : o.raw[j.imports.length+1+i]? = some (DynSym.mk s.name s.info s.other sym.shndx sym.value) := by
    rw [show o.raw = _ from raw]
    simp only [expected,symbols,List.getElem?_map]
    rw [List.getElem?_append_right (by simp)]
    simp [row,sym,definition]
  obtain ⟨ts,h,ne,each⟩ := (indexed o).lookup
  have src : o.src.bytes = b := congrArg Source.bytes c.group.rootRead
  rw [src] at h
  refine ⟨found,ts,h,ne,fun t ht => (each t ht _ _).mpr ⟨?_,?_⟩⟩
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp row
    rw [show publicIndices o.symbols = _ from pub]
    simp only [List.mem_range']
    exact ⟨i,lt,by omega⟩
  · simp [found]

/-- The loader sees every initialized byte at the assigned address. -/
theorem loaded (c : Certificate j b) {p : Piece} (hp : p ∈ j.pieces)
    {i x : Nat} (hx : (materialize j (plan j).spots p)[i]? = some x) :
    let base := addr (plan j).spots p.label
    base % p.align = 0 ∧
    Relr.Mapping.loadedByte c.obj.dir.ss (Relr.Elf.bytes b) (base+i) = some x := by
  obtain ⟨s,hs,pos,aligned,body,mapped,_⟩ := c.covered p hp
  have mem : Cell.mk (0+i) 1 x ∈ s.chunk.body := by
    rw [body]
    exact List.mem_map.mpr ⟨(i,x),List.mk_mem_indexed_iff_getElem?.mpr hx,rfl⟩
  have val := field c.present hs mem
  have byte : Relr.Elf.bytes b (s.pos+i) = x := by
    simpa [Relr.Elf.number,Relr.Store.read,Relr.value] using val
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have h := (Relr.Mapping.loaded_range (header_sound c.obj.directoryRead).loads
    (mapped (Nat.zero_lt_of_lt lt)) (Relr.Elf.bytes b) i lt).2
  dsimp only
  rw [← pos,h,byte]
  exact ⟨aligned,rfl⟩

/-- Outside the displacement and implicit-addend fields these are the original
input bytes. -/
theorem untouched (c : Certificate j b) {p : Piece} (hp : p ∈ j.pieces)
    {i x : Nat} (hx : p.content[i]? = some x)
    (away : ∀ w ∈ patches j (plan j).spots p.label, i < w.offset ∨ w.offset+w.bytes.length ≤ i) :
    Relr.Mapping.loadedByte c.obj.dir.ss (Relr.Elf.bytes b)
      (addr (plan j).spots p.label+i) = some x := by
  suffices h : (materialize j (plan j).spots p)[i]? = some x from (loaded c hp h).2
  simp only [materialize]
  split
  · exact hx
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hx
    refine List.getElem?_eq_some_iff.mpr ⟨by simpa using lt,?_⟩
    rw [Relr.Store.read_at,Nat.zero_add,Relr.Store.frame]
    · simp [List.getD,hx]
    exact away

theorem rootInScope {src libs} (g : Lazy.Group src libs policy []) : g.main ∈ g.objects := by
  have h := (discover_sound g.discovery).rootFirst
  refine List.mem_flatMap.mpr ⟨g.main.node.soname,?_,?_⟩
  · exact List.mem_of_mem_head? h
  · exact List.mem_filter.mpr ⟨List.mem_cons_self,by simp⟩

theorem inScope (c : Certificate j b) : c.obj ∈ c.group.objects := rootInScope c.group

theorem absoluteRequest {o : Dso} {m : Map} {extra : List (Option Request)}
    (pub : PublishesAt j o m extra) {i : Nat} {r : Reference}
    (row : j.pointers[i]? = some r) :
    let site := addr m r.source + r.offset
    ∃ s, o.symbols[r.sym]? = some s ∧ o.rs[(j.packedRows m).length+i]? = some ⟨site,.absolute s r.addend⟩ := by
  intro site
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := pub
  have eq := congrArg (fun xs => xs[i]?) rows
  rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp row).1)] at eq
  simp only [List.getElem?_map,List.getElem?_drop,row,Option.map_some] at eq
  change o.rs[(j.packedRows m).length+i]?.map some = some (absolute m o r) at eq
  cases h : o.symbols[r.sym]? with
  | none => simp [absolute,h] at eq
  | some s =>
    have request : o.rs[(j.packedRows m).length+i]? = some ⟨site,.absolute s r.addend⟩ := by
      simpa [absolute,h,site] using eq
    exact ⟨s,rfl,request⟩

/-- Each symbolic pointer keeps its ordinal in RELA after the RELR prefix.
After any sequence of calls the loaded word still contains the selected
address plus the input's two's-complement addend, modulo 2^64. -/
theorem pointer (c : Certificate j b) {i : Nat} {r : Reference}
    (row : j.pointers[i]? = some r) (calls : List Request) :
    let site := addr (plan j).spots r.source + r.offset
    ∃ s v, c.obj.symbols[r.sym]? = some s ∧
      c.obj.rs[(j.packedRows (plan j).spots).length+i]? = some ⟨site,.absolute s r.addend⟩ ∧
      ResolvedWith false (scopeOf c.group.objects) s v ∧
      Relr.Elf.peek 8 (c.group.after c.obj calls).mem site = (v+r.addend) % 2^64 := by
  intro site
  obtain ⟨s,sym,request⟩ := absoluteRequest c.published row
  have valid := (((Lazy.group_sound c.group).2.2 c.obj (inScope c)).2.2.2.2 calls).1
  obtain ⟨v,selected,word⟩ := valid.rows _ (List.mem_of_getElem? request)
  exact ⟨s,v,sym,request,selected,word⟩

theorem publishedRequirement {o : Dso} {m : Map} {extra : List (Option Request)}
    (pub : PublishesAt j o m extra) {i : Import} (hi : i ∈ j.imports)
    {v : Name} (version : i.version = some v) :
    (i.provider,v) ∈ o.vers.requirements := by
  obtain ⟨_,_,_,_,_,reqs,_⟩ := pub
  have req : (i.provider,v) ∈ j.versions.required := by
    apply List.mem_eraseDups.mpr
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨i,hi,by simp [Import.requirement,version]⟩
  rw [show o.vers.requirements = _ from reqs]
  exact List.mem_flatMap.mpr ⟨i.provider,List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨_,req,rfl⟩),List.mem_filter.mpr ⟨req,by simp⟩⟩

/-- Each versioned import has a requirement on the selected SONAME,
and discovery finds a real definition of that version in that file. -/
theorem required (c : Certificate j b) {i : Import} (hi : i ∈ j.imports)
    {v : Name} (version : i.version = some v) :
    (i.provider,v) ∈ c.obj.vers.requirements ∧ i.provider ∈ j.needed ∧
    ∃ d ∈ c.group.objects, d.dir.soname = i.provider ∧ v ∈ d.vers.definitions := by
  have needed : c.obj.dir.needed = j.needed := c.published.2.1
  have h := publishedRequirement c.published hi version
  have met := ((Lazy.group_sound c.group).2.2 c.obj (inScope c)).2.2.2.1
  obtain ⟨mem,d,hd,owner,defn⟩ := ((needs_exact ..).mp met).1 _ _ h
  exact ⟨h,needed ▸ mem,d,hd,owner,defn.resolve_right (by simp [policy])⟩

end LinkReference.Dynamic
