import PeRelocWhole
import FastRelocs
import GnuReach
import PeStore

/-! The two short ways to write a field leave the same as the writer for every type (`Fills`). -/
open Aeneas Aeneas.Std Result
open PeLink.Reloc PeField PeRelocRule PeRelocApply PeRelocWhole
namespace FieldOnce

abbrev Input := bald_pe_reloc_field.RelocInput
abbrev Moves := alloc.vec.Vec (Std.U64 × Std.U16)

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem word_same (l : List Std.U8) (k n : Nat) : FastStore.word l k n = PeField.word l k n := rfl

/-- A slice with other bytes in one place has a new field there. -/
theorem stored_split {a b : Slice Std.U8} {p n : Nat} {x : List Std.U8} (len : x.length = n) (room : p+n ≤ a.val.length)
    (h : b.val = a.val.take p ++ x ++ a.val.drop (p+n)) : Stored a b p n (Stub.unsigned x) where
  length := by rw [h]; simp; omega
  value := by
    have before : (a.val.take p).length = p := by simp; omega
    unfold PeField.word
    rw [h,List.append_assoc,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),List.nil_append,
      List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
  others := by
    intro i out
    have before : (a.val.take p).length = p := by simp; omega
    rw [h]
    rcases out with lt | ge
    · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1
      simp; omega

private theorem spelled_once : ∀ (n a b : Nat), PeLink.Tables.leBytes n a = PeLink.Tables.leBytes n b → a < 2^(8*n) → b < 2^(8*n) → a = b := by
  intro n
  induction n with
  | zero => intro a b _ ha hb; simp at ha hb; omega
  | succ n ih =>
    intro a b h ha hb
    rw [PeLink.Tables.leBytes,PeLink.Tables.leBytes] at h
    injection h with first rest
    have low_ : a % 256 = b % 256 := by
      have := congrArg UInt8.toNat first
      simpa using this
    rw [show 8*(n+1) = 8*n+8 by omega,Nat.pow_add] at ha hb
    have := ih _ _ rest (by omega) (by omega)
    omega

/-- What `store` makes of a slice is the slice with one new field. -/
theorem stored_of {file after : Slice Std.U8} {k n v : Nat} (room : k+n ≤ file.val.length)
    (h : PeBytes.raw after.val = PeStore.store (PeBytes.raw file.val) k (PeLink.Tables.leBytes n v)) (small : v < 2^(8*n)) : Stored file after k n v := by
  have wide : (PeLink.Tables.leBytes n v).length = n := by
    clear h small room
    induction n generalizing v with
    | zero => rfl
    | succ n ih => simp [PeLink.Tables.leBytes,ih]
  have room' : k+(PeLink.Tables.leBytes n v).length ≤ (PeBytes.raw file.val).length := by rw [wide,PeBytes.raw_length]; exact room
  have size : after.val.length = file.val.length := by
    have := congrArg List.length h
    rw [PeStore.store_length room',PeBytes.raw_length,PeBytes.raw_length] at this
    exact this
  refine ⟨size,?_,fun i out => ?_⟩
  · have field := PeStore.field_self room'
    rw [← h,wide] at field
    have cut : PeStore.part (PeBytes.raw after.val) k n = PeBytes.raw ((after.val.drop k).take n) := by
      simp [PeStore.part,PeBytes.raw,List.map_take,List.map_drop]
    have len : ((after.val.drop k).take n).length = n := by simp; omega
    rw [cut,PeBytes.raw_spells,len] at field
    refine spelled_once n _ _ field ?_ small
    have := unsigned_lt ((after.val.drop k).take n)
    rw [len,show 256 = 2^8 from rfl,← Nat.pow_mul] at this
    exact this
  · have := PeStore.store_get room' i
    rw [← h,ite_eq_right (by rw [wide]; omega)] at this
    simp only [PeBytes.raw,List.getElem?_map] at this
    revert this
    cases after.val[i]? <;> cases file.val[i]? <;> simp
    intro e
    exact UScalar.eq_of_val_eq (by have := congrArg (·.toNat) e; simpa using this)

/-- The short form of a loaded field. -/
theorem fast_fills {f : bald_pe_fast_reloc.Fast} {u : Rule} {i : Input} {file after : Slice Std.U8} {moves moved : Moves}
    (means : FastRelocs.Means (place i) (PeRelocApply.target i) f u) (loaded : ∀ a, f ≠ .Add64 a) (near : i.site_rva.val < 2^32)
    (room : i.field.val+u.field.width ≤ file.val.length) (space : moves.val.length < Std.Usize.max)
    (run : bald_pe_fast_reloc.apply_fast f file i.field i.site_rva moves = ok (true,after,moved)) : Fills (.rule u) i file after moves moved := by
  obtain ⟨⟨done,a,m⟩,did,good⟩ := FastRelocs.apply_refines means file i.field i.site_rva moves rfl near room space
  cases ok_inj (did.symm.trans run)
  rcases good with ⟨_,v,value,bytes,more⟩ | ⟨no,_⟩
  swap
  · cases no
  refine ⟨room,⟨v,value,stored_of room bytes ?_⟩,?_⟩
  · have wide : ∃ n fit, u.field = .bytes n fit := by
      cases f with
      | No => cases means
      | Add64 a => exact absurd rfl (loaded a)
      | Add32 => obtain ⟨rfl,_⟩ := means; exact ⟨_,_,rfl⟩
      | Rel32 => obtain ⟨_,_,rfl,_⟩ := means; exact ⟨_,_,rfl⟩
      | Rva32 => obtain ⟨rfl,_⟩ := means; exact ⟨_,_,rfl⟩
      | Address64 => obtain ⟨rfl,_⟩ := means; exact ⟨_,_,rfl⟩
    obtain ⟨n,fit,is⟩ := wide
    obtain ⟨x,_,reads,_⟩ := PeLink.Reloc.Rule.apply_value value (.inl (by rw [is]; simp))
    unfold Field.reads at reads
    rw [is] at reads ⊢
    obtain ⟨rfl,_⟩ := reads
    have pos : (0 : Int) < ((2^(8*n) : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos _
    have := Int.emod_lt_of_pos x pos
    have := Int.emod_nonneg x (Int.ne_of_gt pos)
    unfold PeLink.Reloc.low
    show _ < 2^(8*n)
    omega
  · rw [more]
    congr 1
    unfold movement
    cases f with
    | No => cases means
    | Add64 a => exact absurd rfl (loaded a)
    | Add32 => obtain ⟨rfl,_⟩ := means; simp [FastRelocs.moved,Rule.rebase]
    | Rel32 => obtain ⟨_,_,rfl,_⟩ := means; simp [FastRelocs.moved,Rule.rebase]
    | Rva32 => obtain ⟨rfl,_⟩ := means; simp [FastRelocs.moved,Rule.rebase]
    | Address64 => obtain ⟨rfl,_,moving⟩ := means; simp [FastRelocs.moved,Rule.rebase,moving]; rfl

/-- The short way for GNU ld's checked distances. -/
theorem relative_fills {r : SharedTypes.bald_coff_types.Reloc} {i : Input} {file after : Slice Std.U8} (kind : i.rtype = r.rtype)
    (at_ : i.field.val = r.virtual_address.val) (moving : i.target_absolute = false) (moves : Moves)
    (run : bald_pe_gnu_reach.apply_relative file r (i.target_rva,i.site_rva) = ok (true,after)) :
    (4 ≤ i.rtype.val ∧ i.rtype.val ≤ 9) ∧ Fills (.rule ⟨.relative i.rtype.val,.bytes 4 .signed⟩) i file after moves moves := by
  obtain ⟨⟨done,out⟩,did,is⟩ := Straight.result (Gnu.Reach.relative_exact file r i.target_rva i.site_rva)
  cases ok_inj (did.symm.trans run)
  split at is
  swap
  · cases is.1
  rename_i h
  obtain ⟨kinds,_,room,fits⟩ := h
  obtain ⟨_,w,bytes,value⟩ := is
  rw [← kind] at kinds value fits
  rw [← at_] at room bytes value fits
  refine ⟨kinds,room,⟨w.val,?_,?_⟩,by simp [movement,Rule.rebase]⟩
  · apply new_ok
    refine (relative_rule i moving i.rtype.val _).symm.trans ?_
    have same : ((i.target_rva.val : Int)-i.site_rva.val-i.rtype.val+extend 32 (word file.val i.field.val 4)) =
        Gnu.Reach.displacement file.val i.field.val i.rtype.val i.target_rva.val i.site_rva.val := by
      have read : Stub.unsigned (Stub.field file.val i.field.val 4) = word file.val i.field.val 4 := rfl
      unfold Gnu.Reach.displacement extend Stub.signed
      rw [read]
      split <;> split <;> omega
    rw [show (Field.bytes 4 .signed).width = 4 from rfl,same,← value]
    unfold Gnu.Reach.Fits at fits
    rw [← value] at fits
    unfold fitted
    rw [ite_eq_left (by simp only [Fit.holds,decide_eq_true_eq]; omega),low_int]
    rfl
  · have := stored_split (b := after) (x := (core.num.U32.to_le_bytes w).val) (by simp) room bytes
    exact this.is (by have := LeFields.value (w := 32) rfl w.bv; simpa [core.num.U32.to_le_bytes] using this)

#print axioms fast_fills
#print axioms relative_fills

end FieldOnce
