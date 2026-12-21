import LinkBatchBuckets
import LinkOccCheck

/-! Take the string-table extent from the actual symbol table link.
Every nonlocal name ends at a NUL strictly inside that extent. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
open OccData.bald_input_facts.member
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

def stringSize (f : FileInfo) :=
  ((f.sections[f.table]?.bind fun st => f.sections[st.link]?).map Section.size).getD 0

theorem terminated_names {b : ByteArray} {f : FileInfo} (read : readInfoAs 8 1 b = .ok f) :
    stringSize f ≤ b.size ∧ ∀ x ∈ names f, x.bytes.length < stringSize f := by
  obtain ⟨_,_,_,st,strings,tab,_,_,_,link,_,endAt,_,rows⟩ := tables read
  have extent : stringSize f = strings.size := by simp [stringSize,tab,link]
  rw [extent]
  refine ⟨by omega,?_⟩
  intro x mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  rw [names,List.getElem?_map,List.getElem?_drop,Array.getElem?_toList] at hit
  obtain ⟨s,slot,rfl⟩ := Option.map_eq_some_iff.mp hit
  have nul := (rows _ s slot).2.1.2.1
  change s.name.length < strings.size
  omega

/-- Other metadata flags are immaterial to resolution's length check. -/
def NameData.meta (d : NameData) (flags : InputRow → Std.U32) (x : InputRow) : GsymMeta :=
  let bs := x.spelling.bytes
  ⟨Keys.narrow bs.length,flags x,d.hash bs,d.confirm bs⟩

def checkLengths (d : NameData) (flags : InputRow → Std.U32) (size : Nat)
    (xs : List InputRow) : Result Bool :=
  let ms := xs.map (d.meta flags)
  if h : ms.length ≤ Std.Usize.max then
    OccData.original_lengths_fit (Keys.hostIndex size) (.from ms h)
  else fail .integerOverflow

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {o : Object}

theorem lengths_iff (d : NameData) (flags : InputRow → Std.U32) {size : Nat} {xs : List InputRow}
    (bytes : size ≤ Std.Usize.max) (room : xs.length < 2^32)
    (terminated : ∀ x ∈ xs, x.spelling.bytes.length < size)
    (encoded : ∀ x ∈ xs, x.spelling.bytes.length < 2^32) :
    checkLengths d flags size xs = ok true ↔ ∀ x ∈ xs, x.spelling.bytes.length < 2^31-1 := by
  have fit : (xs.map (d.meta flags)).length ≤ Std.Usize.max := by
    rw [List.length_map,Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have len (x) (h : x ∈ xs) :
      (d.meta flags x).len.val = x.spelling.bytes.length := Keys.narrow_val (encoded x h)
  simp only [checkLengths,dite_eq_left fit]
  rw [Occurrence.accepted]
  · rw [Slice.from_val,List.forall_mem_map]
    exact forall_congr' (fun x => forall_congr' fun h => by rw [len x h])
  · rw [Slice.from_val,List.forall_mem_map,Keys.host_index bytes]
    intro x h
    rw [len x h]
    exact terminated x h

end LinkReference.Batch
