import LinkReferenceArchLiterals
import RelrParsedDual

/-! Packed input fields cover precisely the bytes outside relocations.
Read each field back at its final offset, including after a section
has moved, grown, or been shortened. -/
namespace LinkReference.Arch.Literals
open LinkObjects LinkPlan LinkLayout Relr.Elf Relr.Elf.Objects

def covers (s : Site) (i : Nat) := s.offset ≤ i ∧ i < s.offset + s.kind.form.width

def source (b : ByteArray) (sec : Section) (id : Nat) (rs : List Fixup) (i : Nat) :=
  let off := 8 * (i/8)
  if whole sec.size rs off then word64 b sec id off else literal b sec id i

private theorem inside {size rs off i} (ok : whole size rs off)
    (lo : off ≤ i) (hi : i < off + 8) : i < size ∧ gap rs i := by
  simp only [whole, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨by omega,?_⟩
  simp only [gap,Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
  intro r mem
  have bound := ok.2 r mem
  omega

/-- Each input byte either belongs to its unique constant field
or is left to the relocation encoder. -/
theorem coverage {b sec id rs i s} :
    s ∈ collect b sec id rs ∧ covers s i ↔
      i < sec.size ∧ gap rs i ∧ s = source b sec id rs i := by
  constructor
  · rintro ⟨mem,span⟩
    obtain ⟨n,_,atGroup⟩ := List.mem_flatMap.mp mem
    simp only [group] at atGroup
    split at atGroup
    · rename_i full
      obtain rfl := List.mem_singleton.mp atGroup
      change 8*n ≤ i ∧ i < 8*n + 8 at span
      obtain ⟨lt,free⟩ := inside full span.1 span.2
      exact ⟨lt, free, by simp only [source, show i/8 = n by omega, full, ite_true]⟩
    · rename_i partialGroup
      obtain ⟨j,js,rfl⟩ := List.mem_map.mp atGroup
      obtain ⟨jm,valid⟩ := List.mem_filter.mp js
      obtain ⟨k,lt,rfl⟩ := List.mem_map.mp jm
      have hk := List.mem_range.mp lt
      change 8*n+k ≤ i ∧ i < 8*n+k+1 at span
      have same : i = 8*n+k := by omega
      subst i
      simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
      exact ⟨valid.1, valid.2, by simp only [source, show (8*n+k)/8 = n by omega,
        ite_eq_right partialGroup]⟩
  · rintro ⟨lt,free,rfl⟩
    refine ⟨List.mem_flatMap.mpr ⟨i/8,List.mem_range.mpr (by omega),?_⟩,?_⟩
    · simp only [group,source]
      split
      · exact List.mem_singleton_self _
      · refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
        · exact List.mem_map.mpr ⟨i%8,List.mem_range.mpr (by omega),by omega⟩
        · simp [lt,free]
    · simp only [source]
      split
      · change 8*(i/8) ≤ i ∧ i < 8*(i/8)+8
        omega
      · exact ⟨Nat.le_refl _,Nat.lt_succ_self _⟩

/-- When only the low half of an instruction is relocated, the high
bytes are still individually visible to the prologue recognizer. -/
theorem neighbor {b sec id rs i r} (atRow : r ∈ rs) (inSection : i < sec.size)
    (nearby : r.offset ≤ i ∧ i < r.offset+4) (free : gap rs i) :
    literal b sec id i ∈ collect b sec id rs := by
  have partialGroup : ¬whole sec.size rs (8*(i/8)) := by
    simp only [whole,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    intro full
    have separate := full.2 r atRow
    omega
  exact (coverage.mpr ⟨inSection,free, by simp [source,partialGroup]⟩).1

private theorem first {n k : Nat} (short : n ≤ k) :
    ((List.range k).filter fun i => decide (i < n)) = List.range n := by
  induction short with
  | refl => exact List.filter_eq_self.mpr fun _ h => decide_eq_true (List.mem_range.mp h)
  | @step k h ih => simp [List.range_succ,ih,Nat.not_lt.mpr h]

/-- The private section representing a data directive contains the
same ordered byte sites as the ordinary script reader expects. -/
theorem short_input {b : ByteArray} {sec : Section} {id : Nat} (small : sec.size ≤ 8) :
    collect b sec id [] = (List.range sec.size).map (literal b sec id) := by
  by_cases empty : sec.size = 0
  · simp [collect,empty]
  have index : List.range ((sec.size+7)/8) = [0] := by
    rw [show (sec.size+7)/8 = 1 by omega]
    rfl
  simp [collect,index,group,whole,gap,Nat.not_lt.mpr small,first small]

private theorem shapes {b sec id rs s} (mem : s ∈ collect b sec id rs) :
    ∃ off, s = word64 b sec id off ∨ s = literal b sec id off := by
  obtain ⟨_,_,atGroup⟩ := List.mem_flatMap.mp mem
  simp only [group] at atGroup
  split at atGroup
  · exact ⟨_,.inl (List.mem_singleton.mp atGroup)⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp atGroup
    exact ⟨i,.inr rfl⟩

/-- All 64 input bits survive the signed addend convention. -/
theorem signed_round_trip {x : Nat} (fits : x < 2^64) :
    -(2^63) ≤ signed64 x ∧ signed64 x < 2^63 ∧ unpack (signed64 x) = x := by
  unfold unpack signed64 modulus
  split <;> omega

private theorem bits {src l f id pos val} (valid : ValidAt src l f)
    (live : ⟨id,pos,.abs64,none,val,false⟩ ∈ sites src (oracle src.input)) :
    number f ((atId l id).file + pos) 8 = unpack val := by
  have field := List.mem_map_of_mem (f := place l (oracle src.input)) live
  have read := raw_ok valid.valid field
  change number f ((atId l id).file + pos) 8 =
    ((0 + val - 0) % 18446744073709551616).toNat at read
  rw [Int.zero_add, Int.sub_zero] at read
  exact read

private theorem same {b f : ByteArray} {x y n : Nat} (h : number f y n = number b x n) :
    Relr.Store.read (bytes f) y n = Relr.Store.read (bytes b) x n := by
  rw [← (Metadata.number_octets f y n).2, ← (Metadata.number_octets b x n).2, h]

/-- A retained field reads back the exact input bytes in a produced
or audited image. Allow the final offset to differ from the original. -/
theorem preserved {b sec id rs s src l f pos} (mem : s ∈ collect b sec id rs)
    (valid : ValidAt src l f)
    (live : {s with offset := pos} ∈ sites src (oracle src.input)) :
    Relr.Store.read (bytes f) ((atId l id).file + pos) s.kind.form.width =
      Relr.Store.read (bytes b) (sec.start+s.offset) s.kind.form.width := by
  apply same
  obtain ⟨off,rfl|rfl⟩ := shapes mem
  · have fit := (Metadata.number_octets b (sec.start+off) 8).1
    have small : number b (sec.start+off) 8 < 2^64 := by omega
    simp only [word64] at live ⊢
    have placed := bits (val := signed64 (number b (sec.start+off) 8)) (id := id) (pos := pos) valid live
    rw [(signed_round_trip small).2.2] at placed
    exact placed
  · have fit := (Metadata.number_octets b (sec.start+off) 1).1
    have field := List.mem_map_of_mem (f := place l (oracle src.input)) live
    have read := raw_ok valid.valid field
    change number f ((atId l id).file + pos) 1 =
      ((0 + (bytes b (sec.start+off) : Int) - 0) % 256).toNat at read
    change number f ((atId l id).file + pos) 1 = number b (sec.start+off) 1
    simp [number,Relr.Store.read,Relr.value] at read fit ⊢
    omega

private theorem octet {n i : Nat} (x : Nat) (bound : i < n) :
    (Relr.octets n x)[i]? = some ((x / 256^i) % 256) := by
  induction i generalizing n x with
  | zero =>
    cases n with
    | zero => omega
    | succ k => simp [Relr.octets]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ k =>
      rw [Relr.octets, List.getElem?_cons_succ, ih (x/256) (by omega),
        Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- A scanner can start partway into an eight-byte field. Recover
the exact input octet at the scanner's offset. -/
theorem scan_byte (b : ByteArray) (pos : Nat) {i : Nat} (bound : i < 8) :
    (unpack (signed64 (number b pos 8)) / 256^i).toUInt8.toNat = bytes b (pos+i) := by
  obtain ⟨fit,raw⟩ := Metadata.number_octets b pos 8
  have small : number b pos 8 < 2^64 := by omega
  rw [(signed_round_trip small).2.2]
  have atIndex := octet (number b pos 8) bound
  rw [raw, Relr.Store.read, List.getElem?_map, List.getElem?_range bound] at atIndex
  exact (Option.some.inj atIndex).symm

end LinkReference.Arch.Literals
