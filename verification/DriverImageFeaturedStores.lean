import DriverFeaturePair
import DriverNoUnwindHeaderBytes
import DriverWritersPieces

/-! The final header job is the prefix emitted by DriverDeliveredHeaders.Projected.
Only the locator, count and one stack tag matter. The LOAD count can come
from BaldStage.Table.loaded, which by itself says nothing about other rows. -/
namespace DriverImageFeatured
open LinkRoutes DriverWriters Relr.Elf LinkReference
set_option maxHeartbeats 1000000

/-- No constraints on the payloads of program headers, nor on the other
tags. The stack may be anywhere among the n+1 entries. -/
def Front (n : Nat) (ws : Stores) : Prop :=
  n + 1 < 65536 ∧ ∃ (i : Nat) (a d e before tail : List UInt8),
    i ≤ n ∧ a.length = 32 ∧ d.length = 14 ∧ e.length = 6 ∧ before.length = 56*i ∧
    ws = emit 0 (a ++ digits 8 64 ++ d ++ digits 2 56 ++ digits 2 (n+1) ++
      e ++ before ++ digits 4 0x6474e551 ++ tail)

/-- Adapter for the projected take of the intermediate header slice.
The row type is abstract so the translated Phdr can be used directly.
Only the stack row needs a tag equation. -/
theorem Front.ofRows {α : Type} (encode : α → List UInt8)
    (width : ∀ r, (encode r).length = 56)
    {n : Nat} {rows : List α} (count : rows.length = n+1) (small : rows.length < 65536)
    (stack : ∃ r ∈ rows, ∃ tail, encode r = digits 4 0x6474e551 ++ tail)
    {a d e rest : List UInt8} (first : a.length = 32) (middle : d.length = 14)
    (last : e.length = 6) {mid : List UInt8}
    (bytes : mid = a ++ digits 8 64 ++ d ++ digits 2 56 ++ digits 2 rows.length ++
      e ++ rows.flatMap encode ++ rest) :
    Front n (emit 0 (mid.take (64 + 56 * rows.length))) := by
  have size (rs : List α) : (rs.flatMap encode).length = 56 * rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.flatMap_cons,List.length_append,width,ih,List.length_cons]; omega
  let head := a ++ digits 8 64 ++ d ++ digits 2 56 ++ digits 2 rows.length ++ e
  have len : (head ++ rows.flatMap encode).length = 64 + 56 * rows.length := by
    simp [head,digits_length,first,middle,last,size]; omega
  change mid = (head ++ rows.flatMap encode) ++ rest at bytes
  rw [bytes,← len,List.take_left]
  unfold head
  obtain ⟨r,mem,tail,tag⟩ := stack
  obtain ⟨xs,ys,split⟩ := List.append_of_mem mem
  refine ⟨by omega,xs.length,a,d,e,xs.flatMap encode,tail ++ ys.flatMap encode,
    ?_,first,middle,last,size xs,?_⟩
  · rw [split,List.length_append,List.length_cons] at count
    omega
  · rw [count,split,List.flatMap_append,List.flatMap_cons,tag]
    simp only [List.append_assoc]

private theorem fits {bs : List UInt8} {p n : Nat} (start : p ≤ n)
    (safe : ∀ x ∈ emit p bs, x.1 < n) : p + bs.length ≤ n := by
  induction bs generalizing p with
  | nil => exact start
  | cons x xs ih =>
    have first : p < n := safe (p,x) List.mem_cons_self
    have next := ih (p := p+1) first (fun y hy => safe y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons]
    omega

private theorem installed (old : ByteArray) (bs : List UInt8)
    (safe : ∀ x ∈ emit 0 bs, x.1 < old.size) :
    ∃ rest, (write old (emit 0 bs)).data.toList = bs ++ rest := by
  let data : ByteArray := ⟨bs.toArray⟩
  have room : 0 + data.size ≤ old.size := by
    rw [show data.size = bs.length by simp [data,ByteArray.size]]
    exact fits (Nat.zero_le _) safe
  have ok : ∃ out, CoreLink.Patch.put old 0 data = .ok out := by
    unfold CoreLink.Patch.put
    rw [ite_eq_left room]
    exact ⟨_,rfl⟩
  obtain ⟨out,put⟩ := ok
  have done := DriverWriters.put put
  have list : data.data.toList = bs := by simp [data]
  rw [list] at done
  obtain ⟨rest,eq⟩ := DriverNoUnwindHeader.installed put .empty
  exact ⟨rest,by simpa [done,list] using eq⟩

theorem Front.read {n : Nat} {ws : Stores} {old : ByteArray} (h : Front n ws)
    (safe : ∀ x ∈ ws, x.1 < old.size) :
    let b := write old ws
    (loads b).length = n + 1 ∧ ∃ r ∈ loads b, r.segment.kind = 0x6474e551 := by
  obtain ⟨small,i,a,d,e,pre,tail,lt,first,middle,last,len,rfl⟩ := h
  obtain ⟨rest,eq⟩ := installed old _ safe
  intro b
  obtain ⟨start,stride,count⟩ := DriverNoUnwindHeader.locator (b := b) a d
    (e ++ pre ++ digits 4 0x6474e551 ++ tail ++ rest) first middle
    (by simpa only [b,List.append_assoc] using eq) small
  refine ⟨by simp [loads,count],readProgram b i,List.mem_map.mpr
    ⟨i,List.mem_range.mpr (by omega),rfl⟩,?_⟩
  change number b (number b 32 8 + i * number b 54 2) 4 = _
  rw [start,stride]
  exact DriverNoUnwindHeader.field
    (a ++ digits 8 64 ++ d ++ digits 2 56 ++ digits 2 (n+1) ++ e ++ pre)
    (tail ++ rest) (by simp [digits_length,first,middle,last,len]; omega)
    (by simpa only [b,List.append_assoc] using eq) (by decide)

/-- Count occurrences, so even identical LOADs consume distinct slots. -/
theorem noProperty {b : ByteArray} {n : Nat} (headers : DriverOpenStatic.Headers b)
    (loaded : ((loads b).filter (·.segment.kind == 1)).length = n)
    (count : (loads b).length = n+1)
    (stack : ∃ r ∈ loads b, r.segment.kind = 0x6474e551) :
    DriverFeaturePair.NoProperty b := by
  have split := List.length_eq_countP_add_countP (l := loads b) (·.segment.kind == 1)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,loaded,count] at split
  obtain ⟨x,only⟩ := List.length_eq_one_iff.mp (Nat.add_left_cancel split.symm)
  have unique (r) (mem : r ∈ loads b) (other : r.segment.kind ≠ 1) : r = x := by
    have hit : r ∈ (loads b).filter (fun y => decide (¬(y.segment.kind == 1) = true)) :=
      List.mem_filter.mpr ⟨mem,by simp [other]⟩
    rwa [only,List.mem_singleton] at hit
  unfold DriverFeaturePair.NoProperty
  rw [DriverMappedHeaders.access headers,List.map_map]
  intro hit
  obtain ⟨r,mem,k⟩ := List.mem_map.mp hit
  change r.segment.kind = 0x6474e553 at k
  obtain ⟨s,m,t⟩ := stack
  rw [unique r mem (by omega),← unique s m (by omega)] at k
  omega

#print axioms Front.ofRows
#print axioms Front.read
#print axioms noProperty
end DriverImageFeatured
