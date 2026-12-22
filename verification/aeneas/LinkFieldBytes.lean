import LinkFieldWrite

/-! Interpret a validated field in the byte-addressed store model.
The old output may have arbitrary bytes, including bytes written by
any preceding operation. All addresses outside the field are framed. -/
open Aeneas Aeneas.Std Result ValidatedField ValidatedField.bald_output_patch_validate
open Relr.Store Relr.Elf
namespace LinkPatch.Field
set_option maxHeartbeats 1000000

def write (w : ValidatedWrite) : Write :=
  ⟨w.output.start.val,(payload w).map UScalar.val⟩

def memory (s : Buffer) : File := fun i => (s.val[i]?.map UScalar.val).getD 0

theorem exact_write {w : ValidatedWrite} {s : Buffer} (v : Valid w s.val.length) :
    ∃ t, apply_validated_write s w = ok t ∧ t.val.length = s.val.length ∧
      memory t = applyWrite (memory s) (write w) := by
  obtain ⟨t,ran,put⟩ := store v
  refine ⟨t,ran,by simp [put],?_⟩
  have len := length v
  unfold width at len
  obtain ⟨le,hi,_⟩ := v
  funext i
  by_cases base : w.output.start.val ≤ i
  · by_cases endOfField : i < w.output.end.val
    · have inside : i - w.output.start.val < (payload w).length := by omega
      rw [changed _ _ _ (by simp only [write,List.length_map]; omega)]
      simp only [memory,put,List.setSlice!_getElem?_middle s.val (payload w) w.output.start.val i ⟨base,inside,by omega⟩,
        List.getElem?_eq_getElem inside,Option.map_some,Option.getD_some,write,List.getElem_map]
    · rw [unchanged _ _ _ (.inr (by simp only [write,List.length_map]; omega))]
      rw [memory,put,List.setSlice!_getElem?_suffix _ _ _ _ (by omega)]
      rfl
  · rw [unchanged _ _ _ (.inl (by exact Nat.lt_of_not_ge base))]
    rw [memory,put,List.setSlice!_getElem?_prefix _ _ _ _ (Nat.lt_of_not_ge base)]
    rfl

def byte (n : Nat) : Std.U8 := ⟨BitVec.ofNat _ n⟩

def buffer (b : ByteArray) (fits : b.size ≤ Std.Usize.max) : Buffer :=
  Slice.from ((List.range b.size).map fun i => byte (bytes b i)) (by simpa)

theorem buffer_size {b fits} : (buffer b fits).val.length = b.size := by
  simp [buffer]

theorem buffer_bytes {b fits} : memory (buffer b fits) = bytes b := by
  funext i
  by_cases h : i < b.size
  · simp [memory,buffer,byte,UScalar.val,h,bytes]
  · rw [memory,List.getElem?_eq_none (by rw [buffer_size]; omega)]
    simp [bytes,h]

/-- Realize any short write using the actual fixed-size field type.
Only the used bytes are in the capture. -/
theorem realize {w : Write} {n : Nat} (room : stop w ≤ n) (host : n ≤ Std.Usize.max)
    (fits : w.bytes.length ≤ 8) (octets : ∀ a ∈ w.bytes, a < 256) :
    ∃ r, Valid r n ∧ write r = w := by
  have h : w.offset + w.bytes.length ≤ n := room
  let a := Std.Usize.ofNatCore w.offset (by scalar_tac)
  let b := Std.Usize.ofNatCore (stop w) (by scalar_tac)
  have ha : a.val = w.offset := by simp [a]
  have hb : b.val = w.offset + w.bytes.length := by simp [b,stop]
  let bs := w.bytes.map byte ++ List.replicate (8-w.bytes.length) 0#u8
  let r : ValidatedWrite := ⟨⟨a,b⟩,Array.from bs (by simp [bs]; omega)⟩
  have wid : width r = w.bytes.length := by simp [width,r,ha,hb]
  refine ⟨r,⟨by change a.val ≤ b.val; omega,by change b.val ≤ n; omega,wid ▸ fits⟩,?_⟩
  have used : payload r = w.bytes.map byte := by
    rw [payload,wid]
    simp [r,bs]
  rw [write,used,List.map_map]
  have same : w.bytes.map (UScalar.val ∘ byte) = w.bytes := by
    calc
      _ = w.bytes.map id := by
        apply List.map_congr_left
        intro i m
        simp [byte,UScalar.val,octets i m]
      _ = _ := List.map_id _
  rw [same]
  exact congrArg (fun p => Write.mk p w.bytes) ha

end LinkPatch.Field
