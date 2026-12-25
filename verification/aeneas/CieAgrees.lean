import CieRead
import LinkBytes
import SystemLinkFrames

/-! If `bald-eh-frame-read` reads a CIE, it finds the encoding of code addresses that the Lean linker finds, for any letters. The
crate reads the bytes of the record, and the Lean linker those of the section. -/
open Aeneas Aeneas.Std CieReader CieRead
open SystemLink.Frames (leb text lettersEncoding encoding pointerSize)
namespace CieAgrees

variable {l : List Std.U8} {p : Nat}

/-- The reader's place, in a section with the bytes `l` where the record starts at `p`. -/
def Sits (l : List Std.U8) (p : Nat) (s : At) : Prop := s.rest <+: l.drop (p+s.off)

theorem byte_there {b : Std.U8} {r : List Std.U8} {i : Nat} (h : b :: r <+: l.drop i) :
    i < (LinkBytes.bytes l).size ∧ Relr.Elf.bytes (LinkBytes.bytes l) i = b.val ∧ r <+: l.drop (i+1) := by
  obtain ⟨t,h⟩ := h
  have low : i < l.length := by
    have := congrArg List.length h
    simp at this; omega
  have cut := List.drop_eq_getElem_cons low
  rw [← h,List.cons_append,List.cons.injEq] at cut
  refine ⟨by simpa using low,?_,⟨t,cut.2⟩⟩
  have : i < (LinkBytes.bytes l).size := by simpa using low
  simp only [Relr.Elf.bytes,this,↓reduceDIte,cut.1]
  change ((LinkBytes.bytes l).data[i]).toNat = _
  simp [LinkBytes.bytes,LinkBytes.raw]

theorem byte_sits {s s' : At} {v : Std.U8} (sits : Sits l p s) (run : byte s = .ok (v,s')) :
    Relr.Elf.bytes (LinkBytes.bytes l) (p+s.off) = v.val ∧ Sits l p s' ∧ s'.off = s.off+1 := by
  obtain ⟨rest,off⟩ := s
  cases rest with
  | nil => simp [byte] at run
  | cons b r =>
    simp only [byte,Except.ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨_,is,more⟩ := byte_there sits
    exact ⟨is,by simpa [Sits,Nat.add_assoc] using more,rfl⟩

theorem take_sits {n : Nat} {s s' : At} {x : Bytes} (sits : Sits l p s) (run : take n s = .ok (x,s')) : Sits l p s' ∧ s'.off = s.off+n := by
  unfold take at run
  split at run
  · simp only [Except.ok.injEq,Prod.mk.injEq] at run
    obtain ⟨-,rfl⟩ := run
    refine ⟨?_,rfl⟩
    obtain ⟨t,h⟩ := sits
    refine ⟨t,?_⟩
    rename_i le
    have := congrArg (List.drop n) h
    rw [List.drop_append_of_le_length le,List.drop_drop] at this
    simpa [Nat.add_assoc] using this
  · cases run

/-- The number that starts at `i`, up to its first byte below 128. -/
theorem leb_exact : ∀ (r : List Std.U8) (i : Nat), r <+: l.drop i → r.findIdx (·.val < 128) < r.length →
    leb (LinkBytes.bytes l) i = (bald_binary_read.value (r.take (r.findIdx (·.val < 128)+1)),i+r.findIdx (·.val < 128)+1)
  | [], _, _, h => by simp at h
  | b :: r, i, here, low => by
    obtain ⟨inside,is,more⟩ := byte_there here
    rw [leb]
    simp only [is]
    by_cases small : b.val < 128
    · have : (b :: r).findIdx (·.val < 128) = 0 := by simp [List.findIdx_cons,small]
      simp [small,this,bald_binary_read.value]
      omega
    · have at_ : (b :: r).findIdx (·.val < 128) = r.findIdx (·.val < 128)+1 := by simp [List.findIdx_cons,small]
      rw [at_] at low ⊢
      rw [dite_eq_right_of_eq_false (by simp at inside ⊢; omega),leb_exact r (i+1) more (by simpa using low)]
      simp only [List.take_succ_cons,bald_binary_read.value,Prod.mk.injEq,true_and]
      omega

theorem number_sits {signed : Bool} {s s' : At} {v : Int} (sits : Sits l p s) (run : number signed s = .ok (v,s')) :
    (leb (LinkBytes.bytes l) (p+s.off)).2 = p+s'.off ∧ Sits l p s' ∧ (signed = false → v = (leb (LinkBytes.bytes l) (p+s.off)).1) := by
  unfold number at run
  cases d : bald_binary_read.decoded signed s.rest with
  | mk out n =>
  rw [d] at run
  cases out with
  | failure e => cases e <;> cases run
  | number w =>
  simp only [Except.ok.injEq,Prod.mk.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  generalize idx : s.rest.findIdx (·.val < 128) = k at *
  have upto : k ≤ s.rest.length := by rw [← idx]; exact List.findIdx_le_length
  have shape : n = k+1 ∧ k < s.rest.length ∧ w = bald_binary_read.number signed (s.rest.take n) := by
    unfold bald_binary_read.decoded at d
    simp only [idx] at d
    split at d
    · cases d
    split at d
    · cases d
    split at d
    · cases d
    rename_i long_ _ last
    simp only [Prod.mk.injEq,bald_binary_read.Outcome.number.injEq] at d
    obtain ⟨rfl,rfl⟩ := d
    have pos : 0 < min 10 (k+1) := by omega
    have le : min 10 (k+1) ≤ s.rest.length := by omega
    have at_ : (s.rest.take (min 10 (k+1))).getLast? = some (s.rest[min 10 (k+1)-1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?,List.length_take,Nat.min_eq_left le,List.getElem?_take_of_lt (by omega)]
      exact List.getElem?_eq_getElem _
    rw [at_] at last
    simp only [Option.elim,not_le] at last
    have : ¬ min 10 (k+1)-1 < k := fun h => by
      have := List.not_of_lt_findIdx (p := fun b : Std.U8 => decide (b.val < 128)) (xs := s.rest) (i := min 10 (k+1)-1) (by rw [idx]; exact h)
      simp only [decide_eq_false_iff_not] at this
      exact this last
    exact ⟨by omega,by omega,rfl⟩
  obtain ⟨rfl,low,rfl⟩ := shape
  have := leb_exact (l := l) s.rest (p+s.off) sits (by rw [idx]; exact low)
  rw [idx] at this
  rw [this]
  refine ⟨by simp only; omega,?_,fun u => ?_⟩
  · obtain ⟨t,h⟩ := sits
    refine ⟨t,?_⟩
    have := congrArg (List.drop (k+1)) h
    rw [List.drop_append_of_le_length (by omega),List.drop_drop] at this
    simpa [Nat.add_assoc] using this
  · subst u; simp [bald_binary_read.number]

theorem text_exact : ∀ (r : List Std.U8) (i : Nat), r <+: l.drop i → r.findIdx (· = 0#u8) < r.length →
    text (LinkBytes.bytes l) i = (r.take (r.findIdx (· = 0#u8))).map (·.val)
  | [], _, _, h => by simp at h
  | b :: r, i, here, low => by
    obtain ⟨inside,is,more⟩ := byte_there here
    rw [text]
    simp only [is,inside,true_and]
    by_cases zero : b = 0#u8
    · subst zero; simp [List.findIdx_cons]
    · have at_ : (b :: r).findIdx (· = 0#u8) = r.findIdx (· = 0#u8)+1 := by simp [List.findIdx_cons,zero]
      have some_ : b.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (by simpa using h))
      rw [at_] at low ⊢
      rw [dite_eq_left_of_eq_true (by simp [some_]),text_exact r (i+1) more (by simpa using low)]
      simp

theorem letters_sits {s s' : At} {aug : Bytes} (sits : Sits l p s) (run : letters s = .ok (aug,s')) :
    text (LinkBytes.bytes l) (p+s.off) = aug.map (·.val) ∧ Sits l p s' ∧ s'.off = s.off+aug.length+1 := by
  unfold letters at run
  simp only at run
  split at run
  · rename_i low
    simp only [Except.ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨text_exact _ _ sits low,?_,by simp; omega⟩
    obtain ⟨t,h⟩ := sits
    refine ⟨t,?_⟩
    have := congrArg (List.drop (s.rest.findIdx (· = 0#u8)+1)) h
    rw [List.drop_append_of_le_length (by omega),List.drop_drop] at this
    simpa [Nat.add_assoc] using this
  · cases run

theorem pointer_sits {enc : Std.U8} {s s' : At} {n : Nat} (sits : Sits l p s) (run : pointer false enc 8 s = .ok s')
    (size : pointerSize .x86 enc.val = some n) : Sits l p s' ∧ s'.off = s.off+n := by
  have all (m : Nat) (h : (take m s).map (·.2) = .ok s') : Sits l p s' ∧ s'.off = s.off+m := by
    cases t : take m s with
    | error f => rw [t] at h; cases h
    | ok x => rw [t] at h; cases h; exact take_sits sits t
  have low : enc.val%16 < 16 := Nat.mod_lt _ (by decide)
  unfold pointerSize at size
  unfold pointer at run
  generalize enc.val%16 = k at *
  interval_cases k <;> simp at size run <;> subst size <;> exact all _ run

theorem fields_agree : ∀ (aug : Bytes) (c out : Found) (s : At) (e : Nat), Sits l p s → fields false 8 false aug c s = .ok out →
    lettersEncoding (LinkBytes.bytes l) .x86 (aug.map (·.val)) (p+s.off) c.fde.val = .ok e → out.fde.val = e
  | [], c, out, s, e, _, run, spec => by
    simp only [fields,Except.ok.injEq] at run
    simp only [List.map_nil,lettersEncoding,pure,Except.pure,Except.ok.injEq] at spec
    subst run; exact spec
  | a :: aug, c, out, s, e, sits, run, spec => by
    have is (n : Nat) (b : Std.U8) (h : b.val = n) : a.val = n → a = b := fun h' => UScalar.eq_of_val_eq (h'.trans h.symm)
    simp only [fields,Bool.false_eq_true,and_false,ite_false] at run
    simp only [List.map_cons,lettersEncoding] at spec
    have char (c : Char) (h : Char.ofNat a.val = c) : a.val = c.toNat := by
      rw [← h,Char.toNat_ofNat,ite_eq_left]
      have := a.hBounds
      exact .inl (by simp at this; omega)
    split at spec
    · rename_i h
      obtain rfl := is 82 82#u8 rfl (char _ h)
      simp only [field] at run
      cases b : byte s with
      | error f => simp [b,Except.map] at run
      | ok x =>
        obtain ⟨v,s'⟩ := x
        obtain ⟨there,sits',off⟩ := byte_sits sits b
        simp [b,Except.map] at run
        refine fields_agree aug _ out s' e sits' run ?_
        rw [off,← Nat.add_assoc]; rw [there] at spec; exact spec
    · rename_i h
      obtain rfl := is 76 76#u8 rfl (char _ h)
      simp only [field] at run
      cases b : byte s with
      | error f => simp [b,Except.map] at run
      | ok x =>
        obtain ⟨v,s'⟩ := x
        obtain ⟨there,sits',off⟩ := byte_sits sits b
        simp [b,Except.map] at run
        refine fields_agree aug _ out s' e sits' run ?_
        rw [off,← Nat.add_assoc]; exact spec
    · rename_i h
      obtain rfl := is 80 80#u8 rfl (char _ h)
      simp only [field] at run
      cases b : byte s with
      | error f => simp [b] at run
      | ok x =>
        obtain ⟨v,s'⟩ := x
        obtain ⟨there,sits',off⟩ := byte_sits sits b
        rw [there] at spec
        cases size : pointerSize .x86 v.val with
        | none => simp [size,throw,throwThe,MonadExceptOf.throw] at spec
        | some n =>
        simp only [size] at spec
        cases q : pointer false v 8 s' with
        | error f => simp [b,q,Except.map] at run
        | ok s'' =>
          obtain ⟨sits2,off2⟩ := pointer_sits sits' q size
          simp [b,q,Except.map] at run
          refine fields_agree aug _ out s'' e sits2 run ?_
          rw [off2,off]; simpa [Nat.add_assoc] using spec
    · rename_i h
      obtain rfl := is 83 83#u8 rfl (char _ h)
      simp [field] at run
      exact fields_agree aug _ out s e sits run spec
    · rename_i h
      obtain rfl := is 66 66#u8 rfl (char _ h)
      simp [field] at run
      exact fields_agree aug _ out s e sits run spec
    · cases spec

/-- **Both read the same encoding from a CIE.** `n` is the size of the record. -/
theorem agree {n e : Nat} {c : Found} {flag : Bool} (run : cie false 8 false ((l.drop p).take n) = .ok (c,flag))
    (spec : encoding (LinkBytes.bytes l) p = .ok e) : c.fde.val = e := by
  unfold cie at run
  split at run
  · cases run
  have start : Sits l p ⟨((l.drop p).take n).drop 8,8⟩ := by
    have : (l.drop p).take n <+: l.drop p := List.take_prefix _ _
    simpa [Sits] using this.drop 8
  simp only [encoding] at spec
  cases b : byte ⟨((l.drop p).take n).drop 8,8⟩ with
  | error f => simp [head,b] at run
  | ok x =>
  obtain ⟨v,s₁⟩ := x
  obtain ⟨ver,sits₁,off₁⟩ := byte_sits start b
  simp only at ver off₁
  rw [ver] at spec
  by_cases known : v.val = 1 ∨ v.val = 3
  case neg =>
    simp only [not_or] at known
    simp [known,CoreLink.require,Bind.bind,Except.bind] at spec
  have not4 : ¬v.val = 4 := by omega
  have good : ¬(¬v.val = 1 ∧ ¬v.val = 3 ∧ ¬v.val = 4) := by omega
  have open_ : CoreLink.require (v.val == 1 || v.val == 3) "unsupported CIE version" = .ok () := by
    simp [CoreLink.require_ok,known]
  cases t : letters s₁ with
  | error f => simp [head,b,t,good] at run
  | ok x =>
  obtain ⟨aug,s₂⟩ := x
  obtain ⟨told,sits₂,off₂⟩ := letters_sits sits₁ t
  have heads : head false 8 false ⟨((l.drop p).take n).drop 8,8⟩ = .ok ((v,aug),s₂) := by
    simp [head,b,t,not4]
    exact known.resolve_left
  rw [heads] at run
  simp only at run
  cases f₁ : number false s₂ with
  | error f => simp [factors,f₁] at run
  | ok x =>
  obtain ⟨n₁,s₃⟩ := x
  obtain ⟨to₃,sits₃,_⟩ := number_sits sits₂ f₁
  cases f₂ : number true s₃ with
  | error f => simp [factors,f₁,f₂] at run
  | ok x =>
  obtain ⟨n₂,s₄⟩ := x
  obtain ⟨to₄,sits₄,_⟩ := number_sits sits₃ f₂
  cases f₃ : factors v s₂ with
  | error f => simp [f₃] at run
  | ok s₅ =>
  obtain ⟨sits₅,to₅⟩ : Sits l p s₅ ∧ (if v.val == 1 then p+s₄.off+1 else (leb (LinkBytes.bytes l) (p+s₄.off)).2) = p+s₅.off := by
    simp only [factors,f₁,f₂] at f₃
    split at f₃
    · rename_i one
      subst one
      cases c : byte s₄ with
      | error f => simp [c,Except.map] at f₃
      | ok x =>
        obtain ⟨w,s'⟩ := x
        obtain ⟨_,sits',off'⟩ := byte_sits sits₄ c
        simp only [c,Except.map,Except.ok.injEq] at f₃
        subst f₃
        exact ⟨sits',by simp [off',Nat.add_assoc]⟩
    · rename_i three
      have : ¬v.val = 1 := fun h => three (UScalar.eq_of_val_eq h)
      cases c : number false s₄ with
      | error f => simp [c,Except.map] at f₃
      | ok x =>
        obtain ⟨w,s'⟩ := x
        obtain ⟨to',sits',_⟩ := number_sits sits₄ c
        simp only [c,Except.map,Except.ok.injEq] at f₃
        subst f₃
        exact ⟨sits',by simp [this,to']⟩
  simp only [f₃] at run
  rw [show p+s₁.off = p+9 by rw [off₁]] at told
  rw [open_,told] at spec
  cases aug with
  | nil =>
    simp [fields,Except.map] at run
    simp [Bind.bind,Except.bind,pure,Except.pure] at spec
    obtain ⟨rfl,_⟩ := run
    subst spec; rfl
  | cons a more =>
  simp only [List.map_cons,Bind.bind,Except.bind] at spec
  by_cases z : Char.ofNat a.val = 'z'
  case neg => simp [z,CoreLink.require] at spec
  have a_ : a = 122#u8 := by
    refine UScalar.eq_of_val_eq ?_
    have := congrArg Char.toNat z
    rw [Char.toNat_ofNat,ite_eq_left (.inl (by have := a.hBounds; simp at this; omega))] at this
    exact this
  subst a_
  simp only [List.head?_cons,ite_true,List.drop_succ_cons,List.drop_zero] at run
  cases d : data s₅ with
  | error f => simp [d] at run
  | ok s₆ =>
  simp only [d] at run
  obtain ⟨sits₆,to₆⟩ : Sits l p s₆ ∧ (leb (LinkBytes.bytes l) (p+s₅.off)).2 = p+s₆.off := by
    unfold data at d
    cases c : number false s₅ with
    | error f => simp [c] at d
    | ok x =>
      obtain ⟨w,s'⟩ := x
      obtain ⟨to',sits',_⟩ := number_sits sits₅ c
      simp only [c] at d
      unfold take at d
      split at d
      · simp only [Except.map,Except.ok.injEq] at d
        subst d
        exact ⟨(List.take_prefix _ _).trans sits',to'⟩
      · simp [Except.map] at d
  cases f₄ : fields false 8 false more {} s₆ with
  | error f => simp [f₄,Except.map] at run
  | ok out =>
  simp only [f₄,Except.map,Except.ok.injEq,Prod.mk.injEq] at run
  obtain ⟨rfl,_⟩ := run
  refine fields_agree more {} out s₆ e sits₆ f₄ ?_
  have at₂ : p+9+(more.map (·.val)).length+2 = p+s₂.off := by simp [off₂,off₁]; omega
  simp only [at₂,to₃,to₄,to₅,to₆] at spec
  simpa [z,CoreLink.require] using spec

#print axioms agree
end CieAgrees
