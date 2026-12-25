import CieAgrees
import SystemLinkFrameRecords

/-! `bald-eh-frame-read` reads every CIE that the Lean linker accepts (`Frames.readable`). -/
open Aeneas Aeneas.Std Result CieReader CieRead
open SystemLink.Frames (text leb past pastRegister lettersFit readable)
namespace CieAccepts

variable {l : List Std.U8} {p stop : Nat}

/-- The reader is in the record that starts at `p` in `l`, and all bytes up to `stop` are left. -/
structure Full (l : List Std.U8) (p stop : Nat) (s : At) : Prop where
  rest : s.rest = (l.drop (p+s.off)).take (stop-(p+s.off))
  inside : p+s.off ≤ stop
  room : stop ≤ l.length

theorem Full.length {s : At} (h : Full l p stop s) : s.rest.length = stop-(p+s.off) := by
  have := h.inside; have := h.room
  rw [h.rest,List.length_take,List.length_drop]; omega

theorem Full.sits {s : At} (h : Full l p stop s) : CieAgrees.Sits l p s := by
  unfold CieAgrees.Sits
  rw [h.rest]; exact List.take_prefix _ _

theorem Full.skip {s : At} (h : Full l p stop s) (n : Nat) (fits : p+s.off+n ≤ stop) : Full l p stop ⟨s.rest.drop n,s.off+n⟩ := by
  refine ⟨?_,by simp only; omega,h.room⟩
  simp only [h.rest,List.drop_take,List.drop_drop]
  rw [show stop-(p+s.off)-n = stop-(p+(s.off+n)) by omega,show p+s.off+n = p+(s.off+n) by omega]

theorem Full.byte_at {s : At} (h : Full l p stop s) (k : Nat) (lt : p+s.off+k < stop) :
    ∃ low : k < s.rest.length, Relr.Elf.bytes (LinkBytes.bytes l) (p+s.off+k) = s.rest[k].val := by
  have low : k < s.rest.length := by rw [h.length]; omega
  refine ⟨low,?_⟩
  have := (h.skip k (by omega)).sits
  simp only [CieAgrees.Sits,List.drop_eq_getElem_cons low] at this
  have := (CieAgrees.byte_there this).2.1
  rwa [← Nat.add_assoc] at this

theorem byte_ok {s : At} (h : Full l p stop s) (lt : p+s.off < stop) :
    ∃ v s', byte s = .ok (v,s') ∧ v.val = Relr.Elf.bytes (LinkBytes.bytes l) (p+s.off) ∧ s'.off = s.off+1 ∧ Full l p stop s' := by
  obtain ⟨low,is⟩ := h.byte_at 0 (by omega)
  have next := h.skip 1 (by omega)
  obtain ⟨rest,off⟩ := s
  cases rest with
  | nil => simp at low
  | cons b r => exact ⟨b,⟨r,off+1⟩,rfl,by simpa using is.symm,rfl,by simpa using next⟩

theorem take_ok {s : At} (n : Nat) (h : Full l p stop s) (fits : p+s.off+n ≤ stop) :
    ∃ x s', take n s = .ok (x,s') ∧ s'.off = s.off+n ∧ Full l p stop s' ∧ x = s.rest.take n := by
  have : n ≤ s.rest.length := by rw [h.length]; omega
  exact ⟨_,⟨s.rest.drop n,s.off+n⟩,by simp [take,this],rfl,h.skip n fits,rfl⟩

/-- Where a number ends. -/
theorem past_is {b : ByteArray} : ∀ (n i q : Nat), past b stop n i = some q → ∃ k, q = i+k+1 ∧ k < n ∧ i+k < stop ∧ Relr.Elf.bytes b (i+k) < 128 ∧
    ∀ j < k, 128 ≤ Relr.Elf.bytes b (i+j)
  | 0, _, _, h => by cases h
  | n+1, i, q, h => by
    unfold past at h
    split at h
    · split at h
      · cases h; exact ⟨0,rfl,by omega,by omega,by simpa,by simp⟩
      · obtain ⟨k,rfl,low,inside,small,more⟩ := past_is n (i+1) q h
        refine ⟨k+1,by omega,by omega,by omega,by rwa [show i+(k+1) = i+1+k by omega],fun j lt => ?_⟩
        cases j with
        | zero => simp only [Nat.add_zero]; omega
        | succ j => rw [show i+(j+1) = i+1+j by omega]; exact more j (by omega)
    · cases h

theorem number_ok {s : At} (signed : Bool) (h : Full l p stop s) {q : Nat} (ends : past (LinkBytes.bytes l) stop 9 (p+s.off) = some q) :
    ∃ v s', number signed s = .ok (v,s') ∧ p+s'.off = q ∧ Full l p stop s' := by
  obtain ⟨k,rfl,few,inside,small,more⟩ := past_is 9 _ _ ends
  obtain ⟨low,is⟩ := h.byte_at k inside
  have search : s.rest.findIdx (fun b => decide (b.val < 128)) = k := by
    refine (List.findIdx_eq low).mpr ⟨by simpa [← is] using small,fun j lt => ?_⟩
    obtain ⟨_,was⟩ := h.byte_at j (by omega)
    have := more j lt
    rw [was] at this
    simpa using this
  have last : (s.rest.take (k+1)).getLast? = some s.rest[k] := by
    rw [List.getLast?_eq_getElem?,List.length_take,Nat.min_eq_left (by omega),Nat.add_sub_cancel,List.getElem?_take_of_lt (by omega)]
    exact List.getElem?_eq_getElem _
  have value := bald_binary_read.value_lt (s.rest.take (k+1))
  have len : (s.rest.take (k+1)).length = k+1 := by rw [List.length_take]; omega
  rw [len] at value
  have top : 128^(k+1) ≤ 128^9 := Nat.pow_le_pow_right (by decide) (by omega)
  have fits : bald_binary_read.fits signed (bald_binary_read.number signed (s.rest.take (k+1))) := by
    unfold bald_binary_read.fits bald_binary_read.number
    rw [len]
    have cast : ((128 : Int)^(k+1)) = ((128^(k+1) : Nat) : Int) := by push_cast; rfl
    rw [cast]
    generalize 128^(k+1) = t at *
    norm_num at top
    cases signed <;> simp only [Bool.false_eq_true,false_and,ite_false,true_and,ite_true]
    · omega
    · split <;> omega
  have done_ : bald_binary_read.decoded signed s.rest = (.number (bald_binary_read.number signed (s.rest.take (k+1))),k+1) := by
    unfold bald_binary_read.decoded
    simp only [search,show min 10 (k+1) = k+1 by omega]
    rw [ite_eq_right (by omega),ite_eq_right (by simpa using fits),last,ite_eq_right (by simp only [Option.elim]; omega)]
  refine ⟨bald_binary_read.number signed (s.rest.take (k+1)),⟨s.rest.drop (k+1),s.off+(k+1)⟩,?_,by simp only; omega,h.skip (k+1) (by omega)⟩
  unfold CieReader.number
  rw [done_]

/-- The letters end at the first zero. -/
theorem text_is {b : ByteArray} : ∀ (n i : Nat), b.size-i = n → i+(text b i).length+1 ≤ b.size →
    Relr.Elf.bytes b (i+(text b i).length) = 0 ∧ ∀ j < (text b i).length, Relr.Elf.bytes b (i+j) ≠ 0 := by
  intro n
  induction n with
  | zero => intro i left room; omega
  | succ n ih =>
    intro i left room
    rw [text] at room ⊢
    split at room <;> rename_i c
    · rw [dite_eq_left c]
      simp only [List.length_cons] at room ⊢
      obtain ⟨zero,more⟩ := ih (i+1) (by omega) (by omega)
      refine ⟨by rwa [show i+((text b (i+1)).length+1) = i+1+(text b (i+1)).length by omega],fun j lt => ?_⟩
      cases j with
      | zero => simpa using c.2
      | succ j => rw [show i+(j+1) = i+1+j by omega]; exact more j (by omega)
    · rw [dite_eq_right c]
      simp only [List.length_nil] at room ⊢
      exact ⟨by simpa [show i < b.size by omega] using c,by simp⟩

theorem letters_ok {s : At} (h : Full l p stop s) (fits : p+s.off+(text (LinkBytes.bytes l) (p+s.off)).length+1 ≤ stop) :
    ∃ aug s', letters s = .ok (aug,s') ∧ text (LinkBytes.bytes l) (p+s.off) = aug.map (·.val) ∧ s'.off = s.off+aug.length+1 ∧ Full l p stop s' := by
  have room := h.room
  obtain ⟨zero,more⟩ := text_is (b := LinkBytes.bytes l) _ (p+s.off) rfl (by simp; omega)
  generalize size : (text (LinkBytes.bytes l) (p+s.off)).length = k at *
  obtain ⟨low,is⟩ := h.byte_at k (by omega)
  have search : s.rest.findIdx (fun b => decide (b = 0#u8)) = k := by
    refine (List.findIdx_eq low).mpr ⟨?_,fun j lt => ?_⟩
    · rw [zero] at is
      simpa using UScalar.eq_of_val_eq (by simpa using is.symm : (s.rest[k]).val = (0#u8 : Std.U8).val)
    · obtain ⟨_,was⟩ := h.byte_at j (by omega)
      have := more j lt
      rw [was] at this
      simpa using fun e : s.rest[j] = 0#u8 => this (by rw [e]; rfl)
  have ran : letters s = .ok (s.rest.take k,⟨s.rest.drop (k+1),s.off+(k+1)⟩) := by
    simp only [letters,search,low,ite_true]
  obtain ⟨told,_,_⟩ := CieAgrees.letters_sits h.sits ran
  exact ⟨_,_,ran,told,by simp only [List.length_take]; omega,h.skip (k+1) (by omega)⟩

theorem pointer_ok {s : At} (enc : Std.U8) {n : Nat} (h : Full l p stop s) (size : SystemLink.Frames.pointerSize .x86 enc.val = some n) (fits : p+s.off+n ≤ stop) :
    ∃ s', pointer false enc 8 s = .ok s' ∧ s'.off = s.off+n ∧ Full l p stop s' := by
  obtain ⟨x,s',run,off,full,_⟩ := take_ok n h fits
  refine ⟨s',?_,off,full⟩
  have low : enc.val%16 < 16 := Nat.mod_lt _ (by decide)
  unfold SystemLink.Frames.pointerSize at size
  unfold pointer
  generalize enc.val%16 = k at *
  interval_cases k <;> simp at size <;> subst size <;> simp only [run,Except.map] <;> simp [show (SystemLink.Machine.x86).word = 8 from rfl] at run ⊢; simp [run]

theorem fields_ok : ∀ (aug : Bytes) (c : Found) (s : At), Full l p stop s → lettersFit (LinkBytes.bytes l) .x86 stop (aug.map (·.val)) (p+s.off) = true →
    ∃ out, fields false 8 false aug c s = .ok out
  | [], c, s, _, _ => ⟨c,rfl⟩
  | a :: aug, c, s, full, fit => by
    have is (n : Nat) (b : Std.U8) (h : b.val = n) : a.val = n → a = b := fun h' => UScalar.eq_of_val_eq (h'.trans h.symm)
    have char (c : Char) (h : Char.ofNat a.val = c) : a.val = c.toNat := by
      rw [← h,Char.toNat_ofNat,ite_eq_left]
      have := a.hBounds
      exact .inl (by simp at this; omega)
    simp only [List.map_cons,lettersFit] at fit
    simp only [fields,Bool.false_eq_true,and_false,ite_false]
    split at fit
    · rename_i h
      obtain rfl := is 82 82#u8 rfl (char _ h)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
      obtain ⟨v,s',run,_,off,full'⟩ := byte_ok full fit.1
      obtain ⟨out,rest⟩ := fields_ok aug { c with fde := v } s' full' (by rw [off,← Nat.add_assoc]; exact fit.2)
      exact ⟨out,by simp [field,run,Except.map,rest]⟩
    · rename_i h
      obtain rfl := is 76 76#u8 rfl (char _ h)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
      obtain ⟨v,s',run,_,off,full'⟩ := byte_ok full fit.1
      obtain ⟨out,rest⟩ := fields_ok aug { c with lsda := some v } s' full' (by rw [off,← Nat.add_assoc]; exact fit.2)
      exact ⟨out,by simp [field,run,Except.map,rest]⟩
    · rename_i h
      obtain rfl := is 80 80#u8 rfl (char _ h)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
      obtain ⟨v,s',run,at_,off,full'⟩ := byte_ok full fit.1
      obtain ⟨_,fit⟩ := fit
      rw [← at_] at fit
      cases size : SystemLink.Frames.pointerSize .x86 v.val with
      | none => simp [size] at fit
      | some n =>
        simp only [size,Bool.and_eq_true,decide_eq_true_eq] at fit
        obtain ⟨s'',run',off',full''⟩ := pointer_ok v full' size (by omega)
        obtain ⟨out,rest⟩ := fields_ok aug c s'' full'' (by rw [off',off]; simpa [Nat.add_assoc] using fit.2)
        exact ⟨out,by simp [field,run,run',Except.map,rest]⟩
    · rename_i h
      obtain rfl := is 83 83#u8 rfl (char _ h)
      obtain ⟨out,rest⟩ := fields_ok aug c s full fit
      exact ⟨out,by simp [field,rest]⟩
    · rename_i h
      obtain rfl := is 66 66#u8 rfl (char _ h)
      obtain ⟨out,rest⟩ := fields_ok aug c s full fit
      exact ⟨out,by simp [field,rest]⟩
    · cases fit

/-- **Bald reads each CIE that the Lean linker accepts**: that at `p`, which ends at `stop`. -/
theorem accepts (order : p+8 ≤ stop) (room : stop ≤ l.length) (good : readable (LinkBytes.bytes l) .x86 p stop = true) :
    ∃ c, cie false 8 false ((l.drop p).take (stop-p)) = .ok c := by
  have start : Full l p stop ⟨((l.drop p).take (stop-p)).drop 8,8⟩ := by
    refine ⟨?_,order,room⟩
    simp only [List.drop_take,List.drop_drop]
    rw [show stop-p-8 = stop-(p+8) by omega]
  have size : ¬((l.drop p).take (stop-p)).length < 8 := by simp; omega
  unfold readable at good
  by_cases first : ((Relr.Elf.bytes (LinkBytes.bytes l) (p+8) == 1 || Relr.Elf.bytes (LinkBytes.bytes l) (p+8) == 3) &&
      decide (p+9+(text (LinkBytes.bytes l) (p+9)).length+1 ≤ stop)) = true
  swap
  · simp only [guard,first,ite_false,failure,Bind.bind,Option.bind,Option.getD_none,Bool.false_eq_true] at good
  simp only [first,guard,ite_true,pure,Bind.bind,Option.bind] at good
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at first
  obtain ⟨version,inside⟩ := first
  obtain ⟨v,s₁,run₁,ver,off₁,full₁⟩ := byte_ok start (by simp only; omega)
  simp only at ver off₁
  rw [← ver] at version good
  have at₁ : p+s₁.off = p+9 := by omega
  obtain ⟨aug,s₂,run₂,told,off₂,full₂⟩ := letters_ok full₁ (by rw [at₁]; exact inside)
  rw [at₁] at told
  rw [told] at good
  simp only [List.length_map] at good
  have at₂ : p+s₂.off = p+9+aug.length+1 := by omega
  rw [← at₂] at good
  have heads : head false 8 false ⟨((l.drop p).take (stop-p)).drop 8,8⟩ = .ok ((v,aug),s₂) := by
    have not4 : v ≠ 4#u8 := fun h => by rw [h] at version; simp at version
    have known : ¬(v ≠ 1#u8 ∧ v ≠ 3#u8 ∧ ¬(v = 4#u8 ∧ false = false)) := fun h => by
      rcases version with x | x
      · exact h.1 (UScalar.eq_of_val_eq x)
      · exact h.2.1 (UScalar.eq_of_val_eq x)
    simp only [head,run₁,run₂,true_and,not4,false_and,ite_false]
    rw [ite_eq_right (by simpa [not4] using known)]
  cases e₃ : past (LinkBytes.bytes l) stop 9 (p+s₂.off) with
  | none => simp [e₃] at good
  | some q₃ =>
  obtain ⟨n₃,s₃,run₃,at₃,full₃⟩ := number_ok false full₂ e₃
  simp only [e₃] at good
  rw [← at₃] at good
  cases e₄ : past (LinkBytes.bytes l) stop 9 (p+s₃.off) with
  | none => simp [e₄] at good
  | some q₄ =>
  obtain ⟨n₄,s₄,run₄,at₄,full₄⟩ := number_ok true full₃ e₄
  simp only [e₄] at good
  rw [← at₄] at good
  -- The register.
  cases e₅ : pastRegister (LinkBytes.bytes l) stop v.val (p+s₄.off) with
  | none => simp [e₅] at good
  | some q₅ =>
  obtain ⟨s₅,run₅,at₅,full₅⟩ : ∃ s₅, factors v s₂ = .ok s₅ ∧ p+s₅.off = q₅ ∧ Full l p stop s₅ := by
    simp only [factors,run₃,run₄]
    unfold pastRegister at e₅
    by_cases one : v = 1#u8
    · have is : (v.val == 1) = true := by rw [one]; rfl
      simp only [is,ite_true] at e₅
      split at e₅
      · rename_i lt
        obtain ⟨w,s',run,_,off,full⟩ := byte_ok full₄ lt
        cases e₅
        exact ⟨s',by simp [one,run,Except.map],by omega,full⟩
      · cases e₅
    · have is : (v.val == 1) = false := by simpa using fun h => one (UScalar.eq_of_val_eq h)
      simp only [is,Bool.false_eq_true,ite_false] at e₅
      obtain ⟨w,s',run,at_,full⟩ := number_ok false full₄ e₅
      exact ⟨s',by simp [one,run,Except.map],at_,full⟩
  simp only [e₅] at good
  rw [← at₅] at good
  unfold cie
  rw [ite_eq_right size,heads]
  simp only [run₅]
  cases aug with
  | nil => exact ⟨_,rfl⟩
  | cons a more =>
  simp only [List.map_cons] at good
  by_cases z : Char.ofNat a.val = 'z'
  swap
  · simp [z,failure,Alternative.failure] at good
  have a_ : a = 122#u8 := by
    refine UScalar.eq_of_val_eq ?_
    have := congrArg Char.toNat z
    rw [Char.toNat_ofNat,ite_eq_left (.inl (by have := a.hBounds; simp at this; omega))] at this
    exact this
  subst a_
  cases e₆ : past (LinkBytes.bytes l) stop 9 (p+s₅.off) with
  | none => simp [e₆] at good
  | some q₆ =>
  obtain ⟨n₆,s₆,run₆,at₆,full₆⟩ := number_ok false full₅ e₆
  obtain ⟨_,_,value⟩ := CieAgrees.number_sits full₅.sits run₆
  have value := value rfl
  simp only [e₆,z,beq_self_eq_true,ite_true,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at good
  rw [← at₆] at good
  obtain ⟨fits,letters_⟩ := good
  have count : n₆.toNat = (leb (LinkBytes.bytes l) (p+s₅.off)).1 := by rw [value]; rfl
  rw [← count] at fits letters_
  -- The data, as a record of its own.
  have own : Full l p (p+s₆.off+n₆.toNat) ⟨s₆.rest.take n₆.toNat,s₆.off⟩ := by
    refine ⟨?_,by simp only; omega,by have := full₆.room; omega⟩
    simp only [full₆.rest,List.take_take]
    congr 1; omega
  have long_ : n₆.toNat ≤ s₆.rest.length := by rw [full₆.length]; omega
  obtain ⟨out,rest⟩ := fields_ok more {} _ own letters_
  refine ⟨(out,true),?_⟩
  simp [data,run₆,take,long_,Except.map,rest]

/-- The usual CIE. The others end too early, or have a size of the letters' data that leads out of the record, or a number that never ends. -/
def usual : List Std.U8 := [20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,82#u8,0#u8,1#u8,120#u8,16#u8,1#u8,27#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8]
def damaged : List (List Std.U8) := [usual.take 16,usual.set 15 100#u8,usual.set 12 128#u8 |>.take 13,(usual.set 10 80#u8).set 16 0#u8]
#guard readable (LinkBytes.bytes usual) .x86 0 usual.length
#guard damaged.all fun l => !readable (LinkBytes.bytes l) .x86 0 l.length
#guard damaged.all fun l => (cie false 8 false l).toBool == false

#print axioms accepts
end CieAccepts
