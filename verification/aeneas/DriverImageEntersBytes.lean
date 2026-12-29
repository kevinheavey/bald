import DriverHeaderReturnPc
import DriverNoUnwindHeaderBytes
import DriverMappedHeaders

/-! Decode the entry and the RX row of the GNU PC32 header return.
The bytes before the two copies can include arbitrary earlier stores. -/
namespace DriverImageEnters
open DriverHeaderReturn Relr.Elf LinkReference

private theorem digits_eq (n v : Nat) : little n v = digits n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [digits,← ih]
    simp [little,List.range_succ_eq_map,Function.comp_def,Nat.div_div_eq_div_mul,
      Nat.pow_succ',Nat.succ_eq_add_one]

private theorem word {b : ByteArray} {p n v : Nat} (room : p ≤ b.size)
    (slice : (b.data.toList.drop p).take n = little n v) (fit : v < 256^n) :
    number b p n = v := by
  rw [digits_eq] at slice
  refine DriverNoUnwindHeader.field (b.data.toList.take p) ((b.data.toList.drop p).drop n)
    (by rw [List.length_take,Array.length_toList]; exact Nat.min_eq_left room) ?_ fit
  rw [← slice,List.append_assoc,List.take_append_drop,List.take_append_drop]

private theorem front {h : Bytes} {t b : ByteArray} {ε : Type} {err : ε}
    (ok : copy err h t = .ok b) : ∃ rest, b.data.toList = h.front ++ rest := by
  by_cases fits : h.front.length ≤ t.size
  · rw [copied err h t fits] at ok
    cases ok
    exact ⟨_,splice h t fits⟩
  · rw [copy,ite_eq_right fits] at ok
    contradiction

def segment (s : Segment) : Relr.Mapping.Segment :=
  ⟨1,s.offset.toNat,s.vaddr.toNat,s.filesz.toNat,s.memsz.toNat⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- The second LOAD is read at the offset computed by the reader, using
the written e_phoff, e_phentsize and e_phnum. No table equality premise. -/
theorem decode {e : Extra} {r x d : Segment} {t b : ByteArray} {ε : Type} {err : ε}
    (wrote : copy err (encodePc e 62 4 4096 [r,x,d]) t = .ok b) :
    number b 24 8 = e.entry.toNat ∧
    ∃ p ∈ loads b, p.segment = segment x ∧ p.flags = x.flags.toNat := by
  obtain ⟨rest,bytes⟩ := front wrote
  have room : 288 ≤ b.size := by
    change 288 ≤ b.data.size
    rw [← Array.length_toList,bytes,List.length_append]
    rw [length]
    exact Nat.le_add_right _ _
  simp only [Bytes.front,encodePc,elf,List.flatMap_cons,load,row,digits_eq,digits,
    List.cons_append,List.nil_append] at bytes
  have loc : number b 32 8 = 64 ∧ number b 54 2 = 56 ∧ number b 56 2 = 4 := by
    refine ⟨?_,?_,?_⟩
    all_goals
      apply word
      · omega
      · simp only [bytes,digits_eq,digits] <;> rfl
      · decide
  obtain ⟨off,stride,count⟩ := loc
  refine ⟨?_,readProgram _ 1,List.mem_map_of_mem (List.mem_range.mpr (by rw [count]; decide)),?_⟩
  · apply word
    · omega
    · simp only [bytes,digits_eq,digits] <;> rfl
    · exact e.entry.toNat_lt
  simp only [readProgram,off,stride,header,segment,Relr.Mapping.Segment.mk.injEq,
    Nat.reduceMul,Nat.reduceAdd]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals
    apply word
    · omega
    · simp only [bytes,digits_eq,digits] <;> rfl
    · first | exact UInt64.toNat_lt _ | exact UInt32.toNat_lt _ | decide

#print axioms decode
end DriverImageEnters
