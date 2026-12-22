import LinkReferenceDynamicVersionProofs

/-! A version definition can have no matching symbol at all. Read its
flags, index, name and ordered dependency list from the actual chained
Verdef and Verdaux records, independently of the symbol lookup proofs. -/
namespace LinkReference.Dynamic
open Relr.Elf
open Relr.Dynamic (Dso versions_origin)
open Relr.Dynamic.VersionTable

theorem VersionScript.explicit (s : VersionScript) (base : Name) (v : Relr.Dynamic.Version)
    (fallback : Option Name) : (s.assign base (some v) fallback).2 = some v := by
  simp [assign,Option.or]

theorem VersionScript.literal {s : VersionScript} {base : Name} {r : VersionRule}
    (first : ((s.rules.filter (·.matchesName base)).find? VersionRule.exact) = some r) :
    s.select base none = some r := by
  simp only [select,choose,first,Option.or]

namespace VersionScript

private theorem last {rs : List VersionRule} {r : VersionRule} (hit : rs.getLast? = some r) : r ∈ rs := by
  obtain ⟨_,rfl⟩ := List.getLast?_eq_some_iff.mp hit
  simp

private theorem chosen {rs : List VersionRule} {r : VersionRule} {lld : Bool}
    (hit : choose rs lld = some r) : r ∈ rs := by
  have glob (star : Bool) :
      let xs := rs.filter (fun a => a.star == star)
      (if lld then xs.getLast?.bind (fun a => xs.find? (·.version == a.version))
       else (xs.filter (!·.hidden)).getLast?.or xs.getLast?) = some r → r ∈ rs := by
    intro xs ok
    suffices r ∈ xs from (List.mem_filter.mp this).1
    split at ok
    · obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp ok
      exact List.mem_of_find?_eq_some found
    · rcases Option.or_eq_some_iff.mp ok with found|⟨_,found⟩
      · exact (List.mem_filter.mp (last found)).1
      · exact last found
  rcases Option.or_eq_some_iff.mp hit with found|⟨_,other⟩
  · exact List.mem_of_find?_eq_some found
  rcases Option.or_eq_some_iff.mp other with h|⟨_,h⟩
  · exact glob false h
  · exact glob true h

/-- Every selected rule, even for an explicit alias with a hidden
version, matches the complete base spelling in the glob language. -/
theorem matched {s : VersionScript} {name : Name} {v : Option Relr.Dynamic.Version}
    {r : VersionRule} (hit : s.select name v = some r) :
    r ∈ s.rules ∧ r.pattern.Matches name := by
  suffices r ∈ s.rules.filter (·.matchesName name) from
    ⟨(List.mem_filter.mp this).1,(VersionPattern.test_iff _ _).mp (List.mem_filter.mp this).2⟩
  unfold select at hit
  dsimp only at hit
  split at hit
  · exact chosen hit
  split at hit
  · exact List.mem_of_find?_eq_some hit
  rename_i x _
  suffices r ∈ (s.rules.filter (·.matchesName name)).filter (·.version == x.name) from (List.mem_filter.mp this).1
  split at hit
  · exact chosen hit
  rcases Option.or_eq_some_iff.mp hit with found|⟨_,first⟩
  · exact List.mem_of_find?_eq_some found
  · obtain ⟨_,eq⟩ := List.head?_eq_some_iff.mp first
    rw [eq]
    simp

end VersionScript

namespace Versions
variable {v : Versions} {o : Dso} {i : Nat} {n : VersionNode}

private theorem read {t : Pool} (ok : v.Agrees o)
    (table : Relr.Dynamic.VersionTable.pool o.src.bytes o.dir.ss o.dir.ts o.dir.strs o.raw.length = .ok t) :
    readNodes t = v.catalog.indexedFrom 2 := by
  simpa [tableMatches,table,Except.toOption] using ok.1

private theorem alias {t : Pool} (nodes : readNodes t = v.catalog.indexedFrom 2)
    (row : v.catalog[i]? = some n) :
    ∃ a ∈ t.aliases, a.provider = none ∧ a.index = 2+i ∧ a.name = n.name ∧
      a.parents = n.parents ∧ a.weak = n.weak := by
  have mem : (2+i,n) ∈ readNodes t := by
    rw [nodes]
    exact List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_indexedFrom,row]⟩
  obtain ⟨a,ha,pair⟩ := List.mem_filterMap.mp mem
  cases h : a.provider with
  | none =>
    simp only [h,Option.isSome_none,Bool.false_eq_true,ite_false,Option.some.injEq,
      Prod.mk.injEq] at pair
    obtain ⟨eq,rfl⟩ := pair
    exact ⟨a,ha,h,eq,rfl,rfl,rfl⟩
  | some _ => simp [h] at pair

theorem record (ok : v.Agrees o) (row : v.catalog[i]? = some n) :
    let b := o.src.bytes
    let d := o.dir
    ∃ a p, Linked b d.ss d.ts 0x6ffffffc 20 a ∧
      Relr.Mapping.mapRange d.ss b.size a 20 = some p ∧
      Relr.Elf.number b (p+4) 2 = 2+i ∧ Relr.Elf.number b (p+8) 4 = Relr.Dynamic.VersionTable.hash n.name ∧
      Relr.Elf.number b (p+2) 2 = (if n.weak then 2 else 0) ∧ Relr.Elf.number b (p+6) 2 = 1+n.parents.length ∧
      ∀ j name, (n.name :: n.parents)[j]? = some name →
        ∃ q, AuxPath b d.ss 8 (a + Relr.Elf.number b (p+12) 4) j q ∧
          Named b d.strs (Relr.Elf.number b q 4) name ∧ (Relr.Elf.number b (q+4) 4 = 0 ↔ j = n.parents.length) := by
  obtain ⟨t,table,_,origins,_⟩ := versions_origin o.versionsRead
  obtain ⟨a,mem,defn,idx,name,parents,weak⟩ := alias (read ok table) row
  have src := origins a mem
  simp only [Origin,defn] at src
  obtain ⟨linked,p,mapped,checked⟩ := src
  have aux := checked
  obtain ⟨index,h,flags,count,_⟩ := checked
  rw [parents,List.length_cons] at count
  refine ⟨a.addr,p,linked,mapped,index.trans idx,by rw [h,name],by rw [flags,weak],
    by omega,?_⟩
  intro j sym found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  rw [List.length_cons] at lt
  obtain ⟨s,q,got,path,ref,last⟩ := verdaux (i := j) aux (by omega)
  rw [name,parents,found] at got
  cases got
  exact ⟨q,path,ref,by rw [last]; omega⟩

theorem acyclic (ok : v.Agrees o) :
    ∃ rank : Name → Nat, ∀ d ∈ v.catalog, ∀ parent ∈ d.parents,
      (∃ p ∈ v.catalog, p.name = parent) ∧ rank parent < rank d.name := by
  obtain ⟨t,table,sound,_⟩ := versions_origin o.versionsRead
  obtain ⟨rank,edge⟩ := sound.inheritance
  have nodes := read ok table
  refine ⟨rank,fun d hd parent hp => ?_⟩
  obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨a,mem,defn,_,name,parents,_⟩ := alias nodes row
  obtain ⟨p,pm,own,eq,lt⟩ := edge a mem defn parent (parents.symm ▸ hp)
  have hit : (p.index,VersionNode.mk p.name p.parents p.weak) ∈ v.catalog.indexedFrom 2 := by
    rw [← nodes]
    exact List.mem_filterMap.mpr ⟨p,pm,by simp [own]⟩
  have inside := List.mem_map_of_mem (f := Prod.snd) hit
  rw [List.indexedFrom_map_snd] at inside
  rw [eq,name] at lt
  exact ⟨⟨_,inside,eq⟩,lt⟩

end Versions

theorem versionMap {j : Job} {b : ByteArray} (c : Certificate j b) :
    j.versions.Agrees c.obj := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,versions,_⟩ := c.published
  exact versions

/-- The spelling name@ produces VERSYM 0x8001 when a version table
is present. There is no named version definition at index one. -/
theorem hiddenGlobal {j : Job} {b : ByteArray} (c : Certificate j b)
    {i : Nat} {e : Export} (row : j.exports[i]? = some e)
    (marked : e.hiddenGlobal = true) (table : j.versions.names.isEmpty = false) :
    let o := c.obj
    let k := j.imports.length+1+i
    k ∈ o.vers.hiddenGlobals ∧
    ∃ t, Relr.Dynamic.VersionTable.pool o.src.bytes o.dir.ss o.dir.ts o.dir.strs o.raw.length = .ok t ∧
      raw o.src.bytes t k = 0x8001 := by
  intro o k
  have mem : k ∈ o.vers.hiddenGlobals := by
    rw [show o.vers.hiddenGlobals = _ from (versionMap c).2,Versions.hiddenGlobals,ite_eq_right (by simp [table])]
    exact List.mem_filterMap.mpr ⟨(i,e),List.mk_mem_indexed_iff_getElem?.mpr row,by simp [marked,k]⟩
  obtain ⟨t,readTable,sound,_⟩ := versions_origin o.versionsRead
  exact ⟨mem,t,readTable,((sound.hiddenGlobal k).mp mem).2⟩

end LinkReference.Dynamic
