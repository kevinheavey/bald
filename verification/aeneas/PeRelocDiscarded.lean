import PeRelocApply

/-! Clear the fields whose target was discarded. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field
open PeLink PeLink.Reloc PeField PeRelocRule PeRelocApply
namespace PeRelocDiscarded
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The plain field of the reference's entry, if it has one. -/
def plain : Entry → Option Nat
  | .none => some 0
  | .rule ⟨_,.bytes n _⟩ => some n
  | _ => none

/-- `width` is the width of the field in the reference's entry. It leaves out
the types that Bald refuses to clear, such as TOKEN and SREL32. -/
theorem width_entry (i : RelocInput) (h : i.machine.val = 0x8664 ∨ i.machine.val = 0xaa64 ∨ i.machine.val = 0x14c) :
    ∃ w, discarded.width i.machine i.rtype = ok w ∧ ∀ n, w = some n →
      plain (PeLink.Reloc.entry .microsoft (machine i) i.rtype.val) = some n.val := by
  by_cases big : 20 < i.rtype.val
  · refine ⟨none,?_,nofun⟩
    have far : ∀ k : Std.U16, k.val ≤ 20 → ¬i.rtype = k := fun k hk e => by rw [e] at big; omega
    unfold discarded.width
    split
    all_goals try (rename_i t; exact absurd t (far _ (by decide)))
    split
    · split
      · split
        · rename_i t; have : i.rtype.val ≤ 9 := t; omega
        · split
          · rename_i t; exact absurd t (far _ (by decide))
          · rfl
      · split
        · rename_i t; exact absurd t (far _ (by decide))
        · rfl
    all_goals first | rfl | split
    all_goals first
      | rfl
      | (rename_i t; exact absurd t (far _ (by decide)))
  have go : ∀ (m : Std.U16) (k : Machine), machine i = k → i.machine = m →
      (∀ r : Fin 21, ∃ w, discarded.width m ⟨BitVec.ofNat 16 r⟩ = ok w ∧ ∀ n, w = some n →
        plain (PeLink.Reloc.entry .microsoft k r) = some n.val) →
      ∃ w, discarded.width i.machine i.rtype = ok w ∧ ∀ n, w = some n →
        plain (PeLink.Reloc.entry .microsoft (machine i) i.rtype.val) = some n.val := by
    intro m k hk hm all
    have := all ⟨i.rtype.val,by omega⟩
    rw [hk,hm]
    rw [← type_is i.rtype i.rtype.val rfl] at this
    exact this
  rcases h with h | h | h
  · refine go 34404#u16 .x64 (by simp [machine,h]) (type_is _ _ h) ?_
    intro r; fin_cases r <;> first
      | (refine ⟨_,rfl,?_⟩; intro n e; cases e; rfl)
      | exact ⟨_,rfl,nofun⟩
  · refine go 43620#u16 .arm64 (by simp [machine,h]) (type_is _ _ h) ?_
    intro r; fin_cases r <;> first
      | (refine ⟨_,rfl,?_⟩; intro n e; cases e; rfl)
      | exact ⟨_,rfl,nofun⟩
  · refine go 332#u16 .i386 (by simp [machine,h]) (type_is _ _ h) ?_
    intro r; fin_cases r <;> first
      | (refine ⟨_,rfl,?_⟩; intro n e; cases e; rfl)
      | exact ⟨_,rfl,nofun⟩

/-- The base relocations that GNU ld leaves for a cleared field. -/
def fixups (machine rtype : Std.U16) (unloaded : Bool) (site : Std.U64) : List (Std.U64 × Std.U16) :=
  if machine.val = 0x14c ∧ unloaded = false then
    if rtype.val = 10 then [(site,2#u16)] else if rtype.val = 6 ∨ rtype.val = 11 then [(site,3#u16)] else []
  else []

/-- What GNU ld leaves in a field of `n` bytes. A pair of zeros would end a
list of ranges, so there it writes ones. -/
def left (g : discarded.Erased) (n : Nat) : Nat := match g with
  | .Zero => 0
  | .Range => if 4 ≤ n then 1 else 0

/-- The field gets GNU ld's value, or stays for LLD. -/
def Cleared (w : Option Std.Usize) (gnu : Option discarded.Erased) (l : List (Std.U64 × Std.U16)) (file after : Slice Std.U8) (p : Nat)
    (moves moved : alloc.vec.Vec (Std.U64 × Std.U16)) (r : core.result.Result Unit Failure) : Prop :=
  match w with
  | none => (∃ e, r = .Err e) ∧ after = file ∧ moved = moves
  | some n =>
    if n.val = 0 then r = .Ok () ∧ after = file ∧ moved = moves
    else if ¬p + n.val ≤ file.val.length then (∃ e, r = .Err e) ∧ after = file ∧ moved = moves
    else match gnu with
      | some g => r = .Ok () ∧ Stored file after p n.val (left g n.val) ∧ moved.val = moves.val ++ l
      | none => r = .Ok () ∧ after = file ∧ moved = moves

theorem zeros (n : Nat) : Stub.unsigned (List.replicate n 0#u8) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,Stub.unsigned,ih]; rfl

theorem erase (file : Slice Std.U8) (p n : Std.Usize) (room : p.val + n.val ≤ file.val.length) :
    ∃ e s back s1, p + n = ok e ∧ Std.Usize.wrapping_add p n = e ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file
        {start := p, «end» := e} = ok (s,back) ∧
      core.slice.Slice.fill core.clone.CloneU8 s 0#u8 = ok s1 ∧ Stored file (back s1) p.val n.val 0 := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨e,add,ve⟩ := Straight.result (UScalar.add_spec (x := p) (y := n) (by
    scalar_tac))
  have wraps : Std.Usize.wrapping_add p n = e := by
    have := UScalar.add_equiv p n
    rw [add] at this
    exact ((UScalar.eq_equiv_bv_eq _ _).mpr this.2.2).symm
  have ve : e.val = p.val + n.val := ve
  obtain ⟨⟨s,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨p,e⟩ file (by scalar_tac) (by
      change e.val ≤ file.val.length; omega))
  obtain ⟨s1,fill,_,all⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp))
  have len : s.length = n.val := by
    change s.length = e.val - p.val at len; omega
  rw [len] at all
  refine ⟨e,s,back,s1,add,wraps,by rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]; exact cut,fill,?_⟩
  have np : (file.val.take p.val).length = p.val := by simp; omega
  have is : (back s1).val = file.val.take p.val ++ (List.replicate n.val 0#u8 ++ file.val.drop (p.val + n.val)) := by
    rw [put,Slice.setSlice!_val]
    change file.val.setSlice! p.val s1.val = _
    rw [all]
    have fits : min n.val (file.val.length - p.val) = n.val := by omega
    simp [List.setSlice!,fits]
  refine ⟨by rw [is]; simp; omega,?_,?_⟩
  · rw [word,is,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),List.nil_append,
      List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),zeros]
  · intro i out
    rw [is]
    rcases out with h | h
    · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt h]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

theorem one (file a : Slice Std.U8) (p n : Std.Usize) (pos : 4 ≤ n.val) (room : p.val + n.val ≤ file.val.length)
    (h : Stored file a p.val n.val 0) :
    ∃ b, Slice.update a p 1#u8 = ok b ∧ Stored file b p.val n.val 1 := by
  obtain ⟨len,zero,same⟩ := h
  have inside : p.val < a.val.length := by omega
  obtain ⟨b,run,is⟩ := Straight.result (Slice.update_spec a p 1#u8 (by simpa using inside))
  have is : b.val = a.val.set p.val 1#u8 := by rw [is]; simp
  obtain ⟨k,hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1,by omega⟩
  refine ⟨b,run,by rw [is]; simpa using len,?_,?_⟩
  · unfold word at zero ⊢
    rw [hk,List.drop_eq_getElem_cons inside,List.take_succ_cons,Stub.unsigned] at zero
    rw [hk,is,List.drop_eq_getElem_cons (by simpa using inside),List.take_succ_cons,Stub.unsigned,
      List.getElem_set_self,List.drop_set_of_lt (by omega)]
    have : (1#u8 : Std.U8).val = 1 := rfl
    omega
  · intro i out
    rw [is,List.getElem?_set_ne (by omega)]
    exact same i out

theorem fixed (machine rtype : Std.U16) (unloaded : Bool) (site : Std.U64) (last : Slice Std.U8)
    (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (space : moves.val.length < Std.Usize.max) :
    ∃ moved, (if machine = bald_coff_types.IMAGE_FILE_MACHINE_I386 then
        if unloaded then ok (core.result.Result.Ok (),last,moves) else
        match rtype with
        | 10#uscalar => do
          let m ← alloc.vec.Vec.push moves (site,BASED_LOW)
          ok (core.result.Result.Ok (),last,m)
        | 6#uscalar => do
          let m ← alloc.vec.Vec.push moves (site,BASED_HIGHLOW)
          ok (core.result.Result.Ok (),last,m)
        | 11#uscalar => do
          let m ← alloc.vec.Vec.push moves (site,BASED_HIGHLOW)
          ok (core.result.Result.Ok (),last,m)
        | _ => ok (core.result.Result.Ok (),last,moves)
      else ok (core.result.Result.Ok (),last,moves)) =
        (ok (.Ok (),last,moved) : Result (core.result.Result Unit Failure × _)) ∧
      moved.val = moves.val ++ fixups machine rtype unloaded site := by
  by_cases m : machine = 332#u16
  swap
  · have m' : ¬machine.val = 0x14c := fun h => m (type_is _ _ h)
    exact ⟨_,by rw [bald_coff_types.IMAGE_FILE_MACHINE_I386,ite_eq_right m],by simp [fixups,m']⟩
  subst m
  have m' : (332#u16).val = 0x14c := rfl
  rw [bald_coff_types.IMAGE_FILE_MACHINE_I386,ite_eq_left rfl]
  cases unloaded with
  | true => exact ⟨_,rfl,by simp [fixups]⟩
  | false =>
    obtain ⟨b2,push2,added2⟩ := pushed moves (site,2#u16) space
    obtain ⟨b3,push3,added3⟩ := pushed moves (site,3#u16) space
    have fix : fixups 332#u16 rtype false site = if rtype.val = 10 then [(site,2#u16)] else
        if rtype.val = 6 ∨ rtype.val = 11 then [(site,3#u16)] else [] := by
      rw [fixups,ite_eq_left ⟨m',rfl⟩]
    rw [fix]
    by_cases a : rtype = 10#u16
    · subst a; exact ⟨_,by follow [Bool.false_eq_true,BASED_LOW,push2],added2⟩
    by_cases b : rtype = 6#u16
    · subst b; exact ⟨_,by follow [Bool.false_eq_true,BASED_HIGHLOW,push3],added3⟩
    by_cases c : rtype = 11#u16
    · subst c; exact ⟨_,by follow [Bool.false_eq_true,BASED_HIGHLOW,push3],added3⟩
    have a' : ¬rtype.val = 10 := fun h => a (type_is _ _ h)
    have b' : ¬rtype.val = 6 := fun h => b (type_is _ _ h)
    have c' : ¬rtype.val = 11 := fun h => c (type_is _ _ h)
    refine ⟨moves,?_,by simp [a',b',c']⟩
    rw [ite_eq_right Bool.false_ne_true]
    split
    · exact absurd rfl a
    · exact absurd rfl b
    · exact absurd rfl c
    · rfl

theorem clear_follows (file : Slice Std.U8) (p : Std.Usize) (machine rtype : Std.U16) (gnu : Option discarded.Erased) (unloaded : Bool) (site : Std.U64)
    (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (space : moves.val.length < Std.Usize.max) (w : Option Std.Usize)
    (is : discarded.width machine rtype = ok w) :
    ∃ r after moved, discarded.clear file p machine rtype gnu unloaded site moves = ok (r,after,moved) ∧
      Cleared w gnu (fixups machine rtype unloaded site) file after p.val moves moved r := by
  cases w with
  | none => exact ⟨_,_,_,by follow [discarded.clear,is],⟨_,rfl⟩,rfl,rfl⟩
  | some n =>
    by_cases zero : n = 0#usize
    · subst zero; exact ⟨_,_,_,by follow [discarded.clear,is],rfl,rfl,rfl⟩
    have zero' : ¬n.val = 0 := fun h => zero (UScalar.eq_of_val_eq h)
    simp only [Cleared,zero',ite_false]
    have len : (Slice.len file).val = file.val.length := rfl
    by_cases start : p > Slice.len file
    · have : p.val > file.val.length := start
      simp only [show ¬p.val + n.val ≤ file.val.length by omega,not_false_eq_true,ite_true]
      exact ⟨_,_,_,by follow [discarded.clear,is,zero,start],⟨_,rfl⟩,rfl,rfl⟩
    have start' : ¬p.val > file.val.length := start
    obtain ⟨d,sub,vd,_⟩ := Straight.result (UScalar.sub_spec (x := Slice.len file) (y := p) (by omega))
    have wraps : Std.Usize.wrapping_sub (Slice.len file) p = d := by
      have := UScalar.sub_equiv (Slice.len file) p
      rw [sub] at this
      exact ((UScalar.eq_equiv_bv_eq _ _).mpr this.2.2).symm
    by_cases short : d < n
    · have : d.val < n.val := short
      simp only [show ¬p.val + n.val ≤ file.val.length by omega,not_false_eq_true,ite_true]
      exact ⟨_,_,_,by follow [discarded.clear,is,zero,start,sub,wraps,short],⟨_,rfl⟩,rfl,rfl⟩
    have short' : ¬d.val < n.val := short
    simp only [show p.val + n.val ≤ file.val.length by omega,not_true_eq_false,ite_false]
    cases gnu with
    | none => exact ⟨_,_,_,by follow [discarded.clear,is,zero,start,sub,wraps,short],rfl,rfl,rfl⟩
    | some g =>
      obtain ⟨e,s,back,s1,add,wadd,cut,fill,done⟩ := erase file p n (by omega)
      cases g with
      | Zero =>
        obtain ⟨moved,run,added⟩ := fixed machine rtype unloaded site (back s1) moves space
        exact ⟨_,_,_,by
          follow [discarded.clear,is,zero,start,sub,wraps,short,add,wadd,cut,fill,Bool.false_eq_true]
          exact run,rfl,done,added⟩
      | Range =>
        by_cases wide : n ≥ 4#usize
        · have wide' : 4 ≤ n.val := wide
          obtain ⟨last,update,done⟩ := one file (back s1) p n wide' (by omega) done
          obtain ⟨moved,run,added⟩ := fixed machine rtype unloaded site last moves space
          exact ⟨_,_,_,by
            follow [discarded.clear,is,zero,start,sub,wraps,short,add,wadd,cut,fill,wide,update]
            exact run,rfl,done.is (by simp [left,wide']),added⟩
        · have wide' : ¬4 ≤ n.val := wide
          obtain ⟨moved,run,added⟩ := fixed machine rtype unloaded site (back s1) moves space
          exact ⟨_,_,_,by
            follow [discarded.clear,is,zero,start,sub,wraps,short,add,wadd,cut,fill,wide]
            exact run,rfl,done.is (by simp [left,wide']),added⟩

#print axioms width_entry
#print axioms clear_follows

end PeRelocDiscarded
