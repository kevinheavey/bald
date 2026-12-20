import IndexedList
import DynSelect

/-! Obtain provider candidates from mapped ELF symbol and version records. -/
namespace Relr.Dynamic.Select
open Mapping Elf

def keys (o : Mixed.Image) (i : Nat) (s : DynSym) : List NameBytes :=
  let row := interpret o.src o.dir o.ver i s
  if publicRow row && !s.name.isEmpty then
    (if row.hiddenVersion then [] else [s.name]) ++
      (row.versionName.toList.map fun v => s.name ++ [64] ++ v)
  else []

def exportAt (o : Mixed.Image) (i : Nat) (r : DynSym) : Export :=
  ⟨i,r.info%16,o.size i,(interpret o.src o.dir o.ver i r).versionName⟩

def library (o : Mixed.Image) (id : Nat) (used : Bool) : Library where
  id := id
  soname := o.dir.soname
  used := used
  defs := o.raw.indexed.flatMap fun (i,r) => (keys o i r).map fun k => (k,exportAt o i r)
  refs := (o.dir.needed.map fun n => ⟨true,n,0⟩) ++ o.raw.indexed.filterMap fun (i,s) =>
    let row := interpret o.src o.dir o.ver i s
    let key := match row.versionName with
      | some v => s.name ++ [64] ++ v
      | none => s.name
    if s.shndx == 0 && !row.bindLocal && (s.visibility == 0 || s.visibility == 3) &&
       !s.name.isEmpty then some ⟨false,key,s.info%16⟩ else none

private theorem member {xs : List (NameBytes × Export)} {k : NameBytes} {v : Export}
    (h : xs.lookup k = some v) : (k,v) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨n,w⟩ := p
    rw [List.lookup_cons] at h
    by_cases eq : k = n
    · simp [eq] at h
      simp [eq,h]
    · exact List.mem_cons_of_mem _ (ih (by simpa [show (k == n) = false from by simp [eq]] using h))

def Physical (o : Mixed.Image) (s : Export) : Prop :=
  ∃ a off r, o.dir.ts.lookup 6 = some a ∧
    mapRange o.dir.ss o.src.bytes.size a (o.raw.length*24) = some off ∧
    o.raw[s.ordinal]? = some r ∧ publicRow (interpret o.src o.dir o.ver s.ordinal r) ∧
    s.kind = r.info%16 ∧ s.version = (o.ver.entries[s.ordinal]?.join.map Version.name) ∧
    s.size = number o.src.bytes (off+s.ordinal*24+16) 8

theorem physical {o : Mixed.Image} {id : Nat} {used : Bool} {n : NameBytes} {s : Export}
    (h : definition (library o id used) n = some s) : Physical o s := by
  have mem : ∃ k, (k,s) ∈ (library o id used).defs := by
    rcases (default_version _ _ _).mp h with hit | ⟨_,i,_,hit,_⟩
    · exact ⟨_,member hit⟩
    · exact ⟨_,member hit⟩
  obtain ⟨k,m⟩ := mem
  obtain ⟨⟨i,r⟩,hi,map⟩ := List.mem_flatMap.mp m
  obtain ⟨key,hkey,eq⟩ := List.mem_map.mp map
  change (key,exportAt o i r) = (k,s) at eq
  cases eq
  have pub : publicRow (interpret o.src o.dir o.ver i r) := by
    apply Classical.byContradiction; intro bad
    simp [keys,bad] at hkey
  obtain ⟨a,p,tag,offset,rows⟩ := Mixed.size_physical o
  obtain ⟨lt,e⟩ := List.mem_indexed hi
  obtain ⟨_,_,_,size⟩ := rows i lt
  exact ⟨a,p,r,tag,offset,by simp [exportAt,e,lt],pub,rfl,rfl,size⟩

theorem derived {ds : List Library} {q : Query} {o : Mixed.Image} {id : Nat}
    {used : Bool} {s : Export} (mode : route ds q = .search)
    (h : resolve ds q = some (library o id used,s)) :
    metadata ds q = ⟨some id,if s.kind = 10 then 2 else s.kind,s.size⟩ ∧ Physical o s := by
  obtain ⟨m,d,_⟩ := selected ds q _ _ mode h
  exact ⟨m,physical d⟩

end Relr.Dynamic.Select
