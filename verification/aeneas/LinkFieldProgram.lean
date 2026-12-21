import LinkFieldBytes

/-! Compose the translated store on every field-sized operation with
bulk copies in their recorded order. This does not require disjoint
stores, a particular relocation width or a final-writer assumption. -/
open Aeneas Aeneas.Std Result ValidatedField ValidatedField.bald_output_patch_validate
open Relr Relr.Store Relr.Elf LinkObjects.Observed
namespace LinkPatch.Field
set_option maxHeartbeats 1000000

/-- A concrete argument exists. Every choice of the unused bytes of
the input array yields this very same output slice. -/
def Small (s : Buffer) (w : Write) (t : Buffer) :=
  (∃ r, Valid r s.val.length ∧ write r = w) ∧
  ∀ r, Valid r s.val.length → write r = w → apply_validated_write s r = ok t

inductive Steps : Buffer → List Write → Buffer → Prop where
  | done {s} : Steps s [] s
  | field {s w t ws u} (run : Small s w t) (rest : Steps t ws u) : Steps s (w :: ws) u
  | bulk {s w t ws u} (long : 8 < w.bytes.length)
      (length : t.val.length = s.val.length) (value : memory t = applyWrite (memory s) w)
      (rest : Steps t ws u) : Steps s (w :: ws) u

variable {s t : Buffer} {w : Write} {ws : List Write} {b d : ByteArray}

private theorem unique (size : s.val.length = t.val.length) (same : memory s = memory t) : s = t := by
  apply (Slice.eq_iff _ _).mpr
  apply List.ext_getElem size
  intro i l r
  apply UScalar.eq_of_val_eq
  simpa only [memory,List.getElem?_eq_getElem l,List.getElem?_eq_getElem r,Option.map_some,
    Option.getD_some] using congrFun same i

theorem Steps.effect (run : Steps s ws t) :
    t.val.length = s.val.length ∧ memory t = queue (memory s) ws := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | field run _ ih =>
    obtain ⟨⟨r,valid,rfl⟩,call⟩ := run
    obtain ⟨t,op,len,effect⟩ := exact_write valid
    rw [call r valid rfl,Result.ok.injEq] at op
    cases op
    exact ⟨ih.1.trans len,by rw [ih.2,effect,queue_cons]⟩
  | bulk _ len effect _ ih => exact ⟨ih.1.trans len,by rw [ih.2,effect,queue_cons]⟩

private theorem fits_byte (b : ByteArray) (i : Nat) : bytes b i < 256 := by
  unfold bytes
  split
  · exact UInt8.toNat_lt _
  · decide

private theorem ready (effect : bytes d = applyWrite (bytes b) w) : ∀ i ∈ w.bytes, i < 256 := by
  intro i mem
  obtain ⟨pos,lt,rfl⟩ := List.getElem_of_mem mem
  have bound := fits_byte d (w.offset+pos)
  rw [effect,changed _ _ _ (by omega)] at bound
  simpa using bound

theorem execute (ok : ByteStore.batch b ws = some d)
    (bounded : ∀ w ∈ ws, stop w ≤ b.size)
    (size : b.size ≤ Std.Usize.max) :
    ∃ fit, Steps (buffer b size) ws (buffer d fit) := by
  induction ws generalizing b with
  | nil =>
    cases ok
    exact ⟨size,.done⟩
  | cons w ws ih =>
    rw [ByteStore.batch,Option.bind_eq_some_iff] at ok
    obtain ⟨a,first,rest⟩ := ok
    have alone : ByteStore.batch b [w] = some a := by
      rw [ByteStore.batch,first]; rfl
    obtain ⟨len,value⟩ := ByteStore.batchExact _ _ _ alone
    change bytes a = applyWrite (bytes b) w at value
    have host : a.size ≤ Std.Usize.max := len ▸ size
    obtain ⟨fit,later⟩ := ih rest (fun z m => by rw [len]; exact bounded z (by simp [m])) host
    refine ⟨fit,?_⟩
    by_cases short : w.bytes.length ≤ 8
    · refine .field ⟨?_,?_⟩ later
      · rw [buffer_size]
        exact realize (bounded w (by simp)) size short (ready value)
      intro r valid matchRow
      obtain ⟨t,call,n,eq⟩ := exact_write valid
      have same : t = buffer a host := unique (by rw [n,buffer_size,buffer_size,len])
        (by rw [eq,matchRow,buffer_bytes,buffer_bytes,value])
      rwa [same] at call
    · exact .bulk (Nat.lt_of_not_ge short) (by rw [buffer_size,buffer_size,len])
        (by rw [buffer_bytes,buffer_bytes,value]) later

/-- Applies directly to the validated in-place plans of static,
dynamic and TLS publications. The only host premise is addressability
of the existing mapping. -/
theorem publication {last data} (made : Produced last .patch (.patch b data) d)
    (host : b.size ≤ Std.Usize.max) :
    last = some b ∧ ∃ ws fit, program data b.size = .ok ws ∧
      Steps (buffer b host) ws (buffer d fit) ∧ bytes d = queue (bytes b) ws := by
  cases made with
  | patch prior read ok =>
    obtain ⟨_,_,_,room,_⟩ := program_exact read
    obtain ⟨fit,run⟩ := execute ok room host
    exact ⟨prior,_,fit,read,run,by simpa only [buffer_bytes] using run.effect.2⟩

#print axioms store
#print axioms exact_write
#print axioms Steps.effect
#print axioms publication
end LinkPatch.Field
