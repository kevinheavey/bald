import LinkBatchRead
import LinkLegacyOffset
import LinkReferenceLegacyProofs

/-! Keep the record order and symbol numbers from the Rust reader.
For a reversed constructor or destructor contribution, run the Rust
word-offset calculation on the decoded offset before dispatch. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding

namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def CallbackRows (b : ByteArray) (f : FileInfo) (sec : Section) :=
  LinkLegacy.reversed b f sec = true → sec.size % 8 = 0 ∧ sec.size ≤ b.size ∧
    ∀ pos, Rela b f sec pos → number b (pos+12) 4 ≠ 0 ∧
      number b pos 8 < sec.size ∧ number b pos 8 % 8 = 0 ∧
      LinkLegacy.destination b f sec pos = sec.size - 8 - number b pos 8

variable {b : ByteArray} {f : FileInfo} {sec : Section} {idx id pos : Nat}

theorem callback_rows {inputs p rs} (src : Origin inputs p idx b f sec)
    (rows : Rows idx b f sec id rs) : CallbackRows b f sec := by
  intro rev
  have kind : sec.kind = 1 := by
    simp only [LinkLegacy.reversed,Bool.and_eq_true,beq_iff_eq] at rev
    exact rev.1.1.1
  obtain ⟨whole,_,perm,sites⟩ := Arrays.legacy_format src kind (.inr rev)
  have len := LinkObjects.extent src.2.1 src.2.2.1 (.inl kind)
  refine ⟨whole,by omega,?_⟩
  intro pos valid
  have atRow := (rows.1 pos).mpr valid
  obtain ⟨_,symbol,destination⟩ := sites pos atRow
  obtain ⟨i,mem,off⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem atRow))
  have bound := List.mem_range.mp mem
  exact ⟨symbol,by omega,by omega,destination⟩

noncomputable def decodeFor (idx : Nat) (b : ByteArray) (f : FileInfo)
    (sec : Section) (size : b.size ≤ Std.Usize.max) (pos : Nat) :
    Result (Option (Raw ⊕ Action)) := do
  let row ← decode idx b f size pos
  match row with
  | some (.inr x) =>
    if LinkLegacy.reversed b f sec then
      let off ← LegacyOffset.legacy.Array.impl.offset ⟨scalar sec.size,8#usize⟩ x.row.offset
      ok (some (.inr { x with row := { x.row with offset := off } }))
    else ok row
  | _ => ok row

private theorem host_limit : Std.Usize.max < 2^64 := by
  rcases Std.Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac

theorem decodedFor {a} (size : b.size ≤ Std.Usize.max) (file : readInfoAs 8 1 b = .ok f)
    (valid : Rela b f sec pos) (nonempty : 0 < f.symbols.size)
    (callbacks : CallbackRows b f sec)
    (entry : RecordAt (LinkLegacy.destination b f sec pos) idx b f id pos a) :
    ∃ x, decodeFor idx b f sec size pos = ok (some (.inr x)) ∧ x.denotes a ∧ x.indexed idx f := by
  cases rev : LinkLegacy.reversed b f sec with
  | false =>
    have raw : Record idx b f id pos a := by
      simpa only [LinkLegacy.destination,rev,Bool.and_false,Bool.false_eq_true,ite_false] using entry
    obtain ⟨x,run,same,read⟩ := decoded size file valid nonempty raw
    exact ⟨x,by simp only [decodeFor,run,bind_ok,rev,Bool.false_eq_true,ite_false],same,read⟩
  | true =>
    obtain ⟨whole,len,sites⟩ := callbacks rev
    obtain ⟨sym,lt,aligned,dest⟩ := sites pos valid
    rcases entry with zero | ⟨nz,y,slot,owner,offset,ty,key,add,weak⟩
    · exact (sym zero.1).elim
    let unadjusted := { a with offset := number b pos 8 }
    have raw : Record idx b f id pos unadjusted :=
      .inr ⟨nz,y,slot,owner,rfl,ty,key,add,weak⟩
    obtain ⟨x,run,den,read⟩ := decoded size file valid nonempty raw
    obtain ⟨kind,nl,code,off,addend,spelling,w⟩ := den
    have bytes : sec.size < 2^64 := by
      have below : Std.Usize.max < 2^64 := host_limit
      exact Nat.lt_of_le_of_lt (len.trans size) below
    have width : (scalar sec.size : Std.U64).val = sec.size :=
      (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt bytes)
    change x.row.offset.val = number b pos 8 at off
    obtain ⟨v,call,value,_⟩ := Callbacks.pointer (size := scalar sec.size) (off := x.row.offset)
      (by rw [width]; exact whole) (by rw [width,off]; exact lt) (by rw [off]; exact aligned)
    rw [width,off,← dest,← offset] at value
    exact ⟨{ x with row := { x.row with offset := v } },by simp only [decodeFor,run,bind_ok,rev,ite_true,call],
      ⟨kind,nl,code,value,addend,spelling,w⟩,read⟩

end LinkReference.Batch
