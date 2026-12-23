import WasmLinkMeaning

/-! Memory as it is when a module starts, written out once. `byteAt` looks
through every segment for each byte, which is too slow for a large program. -/
namespace WasmLink.Meaning
open CoreLink

def readByte (memory : ByteArray) (i : Nat) : UInt8 := if h : i < memory.size then memory[i] else 0

theorem readByte_eq (b : ByteArray) (i : Nat) : readByte b i = (b.data[i]?).getD 0 := by
  unfold readByte
  split
  · rename_i h
    have h' : i < b.data.size := h
    rw [Array.getElem?_eq_getElem h']
    rfl
  · rename_i h
    have h' : ¬ i < b.data.size := h
    rw [Array.getElem?_eq_none (by omega)]
    rfl

def zeros : Nat → ByteArray → ByteArray
  | 0, b => b
  | n+1, b => zeros n (b.push 0)

theorem zeros_size {n : Nat} {b} : (zeros n b).data.size = b.data.size+n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [zeros, ih, ByteArray.data_push, Array.size_push]; omega

theorem zeros_read {n : Nat} {b : ByteArray} (h : ∀ i : Nat, (b.data[i]?).getD 0 = 0) (i : Nat) :
    ((zeros n b).data[i]?).getD 0 = 0 := by
  induction n generalizing b with
  | zero => exact h i
  | succ n ih =>
    refine ih fun j => ?_
    rw [ByteArray.data_push, Array.getElem?_push]
    split
    · rfl
    · exact h j

/-- Store the first `n` bytes of a segment from address `p`. -/
def store (bytes : ByteArray) (p : Nat) : Nat → ByteArray → ByteArray
  | 0, memory => memory
  | n+1, memory => store bytes p n (memory.set! (p+n) (readByte bytes n))

theorem set_data (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).data = b.data.setIfInBounds i v := rfl

theorem store_size {bytes p n memory} : (store bytes p n memory).data.size = memory.data.size := by
  induction n generalizing memory with
  | zero => rfl
  | succ n ih => rw [store, ih, set_data, Array.size_setIfInBounds]

theorem store_read {bytes p n memory a} (ha : a < memory.data.size) :
    ((store bytes p n memory).data[a]?).getD 0 =
      if p ≤ a ∧ a-p < n then readByte bytes (a-p) else (memory.data[a]?).getD 0 := by
  induction n generalizing memory with
  | zero => simp [store]
  | succ n ih =>
    rw [store, ih (by rwa [set_data, Array.size_setIfInBounds]), set_data, Array.getElem?_setIfInBounds]
    by_cases h : p+n = a
    · subst h
      have ha : p+n < memory.size := ha
      simp [ha]
    · by_cases h1 : p ≤ a ∧ a-p < n
      · simp [h1, show a-p < n+1 by omega]
      · simp only [h1, h, ite_false]
        rw [ite_eq_right (by omega)]

/-- What `byteAt` finds in one segment. -/
def segmentByte (m : Module) (a : Nat) (d : Data) : Option UInt8 :=
  match d.placement with
  | .active 0 e => (origin? m e).bind fun p => if p ≤ a then d.bytes[a-p]? else none
  | _ => none

def storeSegment (m : Module) (memory : ByteArray) (d : Data) : ByteArray :=
  match d.placement with
  | .active 0 e => match origin? m e with
    | some p => store d.bytes p d.bytes.size memory
    | none => memory
  | _ => memory

theorem storeSegment_size {memory d} : (storeSegment m memory d).data.size = memory.data.size := by
  unfold storeSegment
  split
  · split
    · exact store_size
    · rfl
  · rfl

theorem storeSegment_read {memory d a} (ha : a < memory.data.size) :
    ((storeSegment m memory d).data[a]?).getD 0 = (segmentByte m a d).getD ((memory.data[a]?).getD 0) := by
  unfold storeSegment segmentByte
  split
  · split
    · rename_i p hp
      rw [store_read ha, hp, Option.bind_some]
      by_cases h : p ≤ a
      · by_cases h1 : a-p < d.bytes.size
        · simp [h, h1, readByte]
        · simp [h, h1]
      · simp [h]
    · rename_i hp
      simp [hp]
  · rfl

/-- The whole memory of a module when it starts. -/
def startMemory (m : Module) : ByteArray :=
  m.data.toList.foldl (storeSegment m) (zeros (memorySize m) (.emptyWithCapacity (memorySize m)))

theorem foldl_read {segments : List Data} {memory : ByteArray} {a} (ha : a < memory.data.size) :
    ((segments.foldl (storeSegment m) memory).data[a]?).getD 0 =
      (segments.reverse.findSome? (segmentByte m a)).getD ((memory.data[a]?).getD 0) := by
  induction segments generalizing memory with
  | nil => rfl
  | cons d rest ih =>
    rw [List.foldl_cons, ih (by rwa [storeSegment_size]), storeSegment_read ha, List.reverse_cons,
      List.findSome?_append]
    cases rest.reverse.findSome? (segmentByte m a) with
    | some b => rfl
    | none => cases h : segmentByte m a d <;> simp [h]

theorem startMemory_read {m a} (ha : a < memorySize m) : readByte (startMemory m) a = byteAt m a := by
  have hz : a < (zeros (memorySize m) (.emptyWithCapacity (memorySize m))).data.size := by
    rw [zeros_size]; exact Nat.lt_of_lt_of_le ha (Nat.le_add_left ..)
  rw [readByte_eq, startMemory, foldl_read hz, zeros_read (b := .emptyWithCapacity (memorySize m)) fun i => congrArg (Option.getD · 0) (Array.getElem?_empty (i := i))]
  rfl

/-- `size` bytes from address `n`. -/
def readBytes (memory : ByteArray) (n size : Nat) : Bytes :=
  (List.range size).map fun i => readByte memory (n+i)

theorem startMemory_bytes {m n size} (h : n+size ≤ memorySize m) :
    readBytes (startMemory m) n size = (List.range size).map fun i => byteAt m (n+i) :=
  List.map_congr_left fun i hi => startMemory_read (by have := List.mem_range.mp hi; omega)

end WasmLink.Meaning
