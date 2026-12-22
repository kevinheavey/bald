import LinkReferenceArchive

/-! Both the dynamic archive reader and the static reference use the same
big-endian word decoder and NUL-delimited name stream. The static reader
also checks the padding and the complete order of providers. -/
namespace LinkObjects.Ar
open Relr.Elf Relr.Dynamic
set_option maxRecDepth 4096

/-- Only alignment follows the names: fewer than eight bytes, all zero. -/
def ZeroTail (b : ByteArray) (pos : Nat) :=
  pos ≤ b.size ∧ b.size < pos+8 ∧ ∀ i, pos ≤ i → i < b.size → bytes b i = 0

theorem zeroTail_iff {b : ByteArray} {pos : Nat} : zeroTail b pos = true ↔ ZeroTail b pos := by
  simp only [zeroTail,ZeroTail,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨bound,short,zero⟩
    refine ⟨bound,by omega,fun i lo hi => ?_⟩
    have h := zero (i-pos) (by omega)
    rwa [Nat.add_sub_cancel' lo] at h
  · rintro ⟨bound,short,zero⟩
    exact ⟨bound,by omega,fun i hi => zero (pos+i) (by omega) (by omega)⟩

/-- Exactly the given number of offsets and names, then only NULs
used to round up the length. -/
theorem index_iff {b : ByteArray} {wide : Bool} {es : List Entry} :
    readIndex b wide = .ok es ↔
      ∃ rs : List Thin.Row, es = rs.map indexEntry ∧
        let w := if wide then 8 else 4
        let start := (rs.length+1)*w
        Thin.be b 0 w = rs.length ∧ start ≤ b.size ∧ b.size < 2^64 ∧
        Thin.Physical b w w start rs ∧ (∀ r ∈ rs, r.2 ≠ []) ∧
        ZeroTail b (namesEnd rs wide) := by
  constructor
  · intro ok
    obtain ⟨rs,read,more⟩ := bind_read ok
    obtain ⟨_,names,more⟩ := bind_read more
    obtain ⟨_,pad,last⟩ := bind_read more
    cases last
    obtain ⟨count,fit,limit,rows⟩ := Thin.decoded read
    refine ⟨rs,rfl,count,fit,limit,rows,?_,?_⟩
    · simpa using checked names
    · exact zeroTail_iff.mp (checked pad)
  · rintro ⟨rs,rfl,count,fit,limit,rows,all,pad⟩
    have read : Thin.decode b wide = .ok rs := Thin.decode_iff.mpr ⟨count,fit,limit,rows⟩
    have names : (rs.all fun r => !r.2.isEmpty) = true := by simpa using all
    have stop := zeroTail_iff.mpr pad
    simp only [readIndex,read,bind,Except.bind,need,names,stop,↓reduceIte,pure,Except.pure]

/-- Every slot in the parsed directory addresses the corresponding
physical header. Both the count and the offset use the width from
the table header. The name is present and terminated in that table. -/
def MapRows (b : ByteArray) (es : List Entry) : Prop :=
  ∃ wide table next label rs,
    Span b 8 (mapHeader wide) table next label ∧
    es = rs.map indexEntry ∧
    let w := if wide then 8 else 4
    let start := (es.length+1)*w
    Thin.be table 0 w = es.length ∧ start ≤ table.size ∧ table.size < 2^64 ∧
    Thin.Physical table w w start rs ∧
    ZeroTail table (namesEnd rs wide) ∧
    ∀ i e, es[i]? = some e →
      e.offset = Thin.be table (w+i*w) w ∧
      ∃ q ≥ start, ∃ n, Dir.StringAt table (Thin.table table) q n ∧
        n ≠ [] ∧ e.name = key n

theorem at_start {b es pos} (ok : indexAtStart b = .ok (es,pos)) : MapRows b es := by
  unfold indexAtStart at ok
  dsimp only at ok
  obtain ⟨⟨table,next,label⟩,head,more⟩ := bind_read ok
  obtain ⟨ans,parsed,last⟩ := bind_read more
  cases last
  obtain ⟨rs,rfl,count,bound,limit,physical,all,even⟩ := index_iff.mp parsed
  refine ⟨_,table,next,label,rs,header_span head,rfl,?_⟩
  simp only [List.length_map]
  refine ⟨count,bound,limit,physical,even,?_⟩
  intro i e hit
  rw [List.getElem?_map] at hit
  obtain ⟨r,slot,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨val,q,lo,name⟩ := Thin.slot physical slot
  have nonempty := all r (List.mem_of_getElem? slot)
  exact ⟨val,q,lo,r.2,name,nonempty,rfl⟩

theorem raw_map {b es names pos} (ok : directory b = .ok (es,names,pos)) :
    (b.size = 8 ∧ es = [] ∧ names = [] ∧ pos = 8) ∨ MapRows b es := by
  obtain ⟨_,_,more⟩ := bind_read ok
  split at more
  · rename_i h
    cases more
    exact .inl ⟨beq_iff_eq.mp h,rfl,rfl,rfl⟩
  obtain ⟨⟨index,next⟩,read,more⟩ := bind_read more
  right
  obtain ⟨⟨_,_⟩,_,last⟩ := bind_read more
  cases last
  exact at_start read

/-- The actual map entries, including their multiplicity, agree with
the symbols of the decoded members in physical order. -/
theorem providers {decode b base mode data} (ok : archiveMembers b base mode decode = .ok data) :
    ∃ names pos ms, Chain b mode names decode base pos ms ∧ data = ms.map Member.data ∧
      ((b.size = 8 ∧ expected ms = [] ∧ names = [] ∧ pos = 8) ∨ MapRows b (expected ms)) := by
  obtain ⟨es,names,pos,ms,head,chain,files,rfl,_⟩ := indexed ok
  exact ⟨names,pos,ms,chain,files,raw_map head⟩

end LinkObjects.Ar

namespace LinkReference.Thin
open LinkObjects

/-- An indexed thin archive supplies the same physical map evidence as
an embedded archive. A missing map is allowed only for a mandatory
archive or an empty file containing just the magic. -/
theorem raw_map {decode b fs base whole mode files} (ok : members b fs base whole mode decode = .ok files) :
    ∃ ms, files = ms.map Ar.Member.data ∧
      (Ar.MapRows b (Ar.expected ms) ∨ whole ∨ b.size = 8) := by
  obtain ⟨_,ms,dir,eq,_,index,_⟩ := providers ok
  refine ⟨ms,eq,?_⟩
  obtain ⟨_,_,next⟩ := bind_read dir
  split at next
  · obtain ⟨⟨es,pos⟩,head,more⟩ := bind_read next
    obtain ⟨⟨_,_⟩,_,last⟩ := bind_read more
    cases last
    rw [← index es rfl]
    exact .inl (Ar.at_start head)
  obtain ⟨_,test,_⟩ := bind_read next
  exact .inr (by simpa using checked test)

end LinkReference.Thin
