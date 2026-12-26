import CacheHeadEncode
import CacheStage
import CacheWritten
import CacheBytes

/-! The front of a cache file, once its header and notes are written and sealed. -/
open Aeneas Aeneas.Std Result
namespace CacheFront
open CacheImage CacheClaims CacheFields CacheWrites CacheBytes CacheEncode CacheChecks CacheHead CacheHeadEncode CacheStage CacheWritten bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- **`seal_notes` completes the front.** -/
theorem front_sealed {hash : Checksum} (is : Checks σ hash) {exe symbol : Nat} {h : Header} {k : Bytes} {d : Slice Std.U8} (w : Heading hash exe symbol h k d.val)
    (within : h.notesAt + h.notesLength ≤ d.val.length) (behind : 8456 ≤ h.notesAt) :
    ∃ e, seal_notes (σ := σ) d = ok (some (),e) ∧ Front hash exe symbol h k (notesOf d.val h) e.val ∧ ∀ a n, 8456 ≤ a → part e.val a n = part d.val a n := by
  have cap : d.val.length ≤ Std.Usize.max := d.property
  have long : 8456 ≤ d.val.length := by omega
  have at_ : num d.val 72 8 = h.notesAt := w.holds.notesAt
  have len : num d.val 80 8 = h.notesLength := w.holds.notesLength
  have r1 : bald_binary_read.read_u64_le d 72#usize = ok (some (w64 d 72)) := read64 d 72#usize (Nat.le_trans (by decide) long)
  have r2 : bald_binary_read.read_u64_le d 80#usize = ok (some (w64 d 80)) := read64 d 80#usize (Nat.le_trans (by decide) long)
  have v1 : (w64 d 72).val = h.notesAt := (w64_val d 72).trans at_
  have v2 : (w64 d 80).val = h.notesLength := (w64_val d 80).trans len
  have t1 := narrow (v := w64 d 72) (by omega)
  have t2 := narrow (v := w64 d 80) (by omega)
  have s1 := size_val (v := w64 d 72) (by omega)
  have s2 := size_val (v := w64 d 80) (by omega)
  have span : CacheHeader.notes_span d = ok (some (size (w64 d 72),size (w64 d 80))) := by
    unfold CacheHeader.notes_span
    simp only [global_simps]
    follow [↓known r1,↓known (some_try (w64 d 72)),↓known t1,ok_option,↓known (some_try (size (w64 d 72))),↓known r2,↓known (some_try (w64 d 80)),↓known t2,↓known (some_try (size (w64 d 80)))]
  obtain ⟨m,sum,mv⟩ := add_ok (size (w64 d 72)) (size (w64 d 80)) (by omega)
  have sum : lift (Std.Usize.checked_add (size (w64 d 72)) (size (w64 d 80))) = ok (some m) := congrArg ok sum
  obtain ⟨n,cut,nv⟩ := range_get d (size (w64 d 72)) m (by omega) (by omega)
  have nv : n.val = notesOf d.val h := by rw [nv,notesOf,s1,v1,show m.val - h.notesAt = h.notesLength by omega]
  obtain ⟨q,patch,off,value⟩ := notes_patch is n
  have made : notes_seal (σ := σ) d = ok (some q) := by
    unfold notes_seal
    follow [↓known span,↓known (some_try (size (w64 d 72),size (w64 d 80))),↓known sum,↓known (some_try m),↓known cut,↓known (some_try n),↓known patch]
  have ql : q.bytes.val.length = 4 := q.bytes.property
  obtain ⟨j,plus,raw,jv⟩ := Straight.plusSize q.offset 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have wrap : lift (Std.Usize.wrapping_add q.offset 4#usize) = ok j := congrArg ok raw
  simp only [UScalar.ofNatCore_val_eq] at jv
  obtain ⟨t,back,cut2,tv,set⟩ := get_mut_exact d q.offset j (by omega) (by omega)
  have same : (Std.Array.to_slice q.bytes).val = q.bytes.val := as_slice _
  have tl : t.val.length = 4 := by rw [tv,part_length _ _ _ (by omega)]; omega
  obtain ⟨c,copy,ci⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t (Std.Array.to_slice q.bytes) (tl.trans (congrArg List.length same |>.trans ql).symm))
  rw [ci] at copy
  have ev := set (Std.Array.to_slice q.bytes) (by rw [same,ql]; omega)
  rw [same,off] at ev
  generalize kept : back (some (Std.Array.to_slice q.bytes)) = e at ev
  have el : e.val.length = d.val.length := by rw [ev,put_length]
  have other : ∀ a n, (a + n ≤ 40 ∨ 44 ≤ a) → part e.val a n = part d.val a n := fun a n apart => by
    rw [ev]; exact part_other _ _ _ _ _ (by omega) (by omega)
  have notes : notesOf e.val h = notesOf d.val h := other _ _ (.inr (by omega))
  refine ⟨e,?_,⟨w.keep el fun a k side => other a k (by omega),notes,by omega,?_⟩,fun a n lo => other a n (.inr (by omega))⟩
  · unfold seal_notes
    follow [↓known made,↓known (some_try q),CacheHeaderPatch.impl.offset,CacheHeaderPatch.impl.bytes,↓known plus,↓known wrap,raw,↓known cut2,↓known (branch_some t),↓known copy,kept]
  · rw [← nv,← value]
    have := part_self d.val 40 q.bytes.val (by omega)
    rw [ql,← ev] at this
    rw [num,this]

/-- **The header, the notes and their checksum.** After `encode_prefix`, the notes are written at the end of the file and sealed. -/
theorem front_written {hash : Checksum} (is : Checks σ hash) {exe : Std.U64} (self : bald_running_build_id.exe_identity (σ := σ) = ok exe) (known : exe.val ≠ 0) {symbol : Std.Usize}
    (size : core.mem.size_of (σ := σ) bald_input_facts.member.GsymMeta = ok symbol) (small : symbol.val ≤ Std.U32.max) (h : CacheHeader) (words : bald_input_name.NameHashKeys) {d d' : Slice Std.U8}
    (long : 8456 ≤ d.val.length) (behind : 8456 ≤ h.notes_offset.val) (within : h.notes_offset.val + h.notes_len.val ≤ d.val.length) :
    ∃ e, CacheHeader.encode_prefix (σ := σ) h words d d.len = ok e ∧ (d'.val.length = e.val.length → (∀ a n, a + n ≤ h.notes_offset.val → part d'.val a n = part e.val a n) →
      ∃ f, seal_notes (σ := σ) d' = ok (some (),f) ∧ Front hash exe.val symbol.val (headOf h) (words.val.flatMap le64) (notesOf d'.val (headOf h)) f.val ∧
        ∀ a n, 8456 ≤ a → part f.val a n = part d'.val a n) := by
  obtain ⟨e,run,holds,check,ours,keys_,len,_,_⟩ := header_written is self size small h words d d.len long
  refine ⟨e,run,fun size_ same => ?_⟩
  have first : Heading hash exe.val symbol.val (headOf h) (words.val.flatMap le64) e.val := ⟨by have := ours known; rwa [show d.len.val = e.val.length by rw [len]; simp] at this,check,holds,keys_⟩
  obtain ⟨f,run',front,rest⟩ := front_sealed is (first.keep size_ fun a n side => same a n (by omega)) (by change h.notes_offset.val + h.notes_len.val ≤ _; rw [size_,len]; exact within) behind
  exact ⟨f,run',front,rest⟩

#print axioms front_sealed
#print axioms front_written
