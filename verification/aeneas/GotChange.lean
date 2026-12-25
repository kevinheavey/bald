import OwnLoads
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
set_option linter.unusedSimpArgs false
/-! Which instructions the linker can change so that they stop loading an address from the GOT: a call, a jump, a load, or an operation with an operand from memory. -/
namespace Got.Change
open bald_x86_got_relax

/-- A ModRM byte that addresses `[rip + disp32]`. -/
def Rip (m : Nat) : Prop := m / 64 = 0 ∧ m % 8 = 5

/-- An ALU operation with an operand from memory, or a test. -/
def Alu (op : Nat) : Prop := op < 0x40 ∧ op % 8 = 3 ∨ op = 0x85

private theorem step {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x,rfl,by simpa only [bind_tc_ok] using h⟩
  | vis i k => rw [bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [bind_tc_div] at h; exact absurd h div_not_ok

private theorem rip {m : Std.U8} (h : ¬(m &&& 199#u8 != 5#u8) = true) : Rip m.val := by
  obtain ⟨b⟩ := m
  have all : ∀ b : BitVec 8, (b &&& 199#8) = 5#8 → Rip b.toNat := by unfold Rip; decide +kernel
  simp only [bne_iff_ne,ne_eq,not_not,UScalar.eq_equiv_bv_eq] at h
  exact all b h

private theorem member {op : Std.U8} (h : alu op = ok true) : Alu op.val := by
  obtain ⟨b⟩ := op
  have all : ∀ b : BitVec 8, (b &&& 199#8) = 3#8 ∨ b = 133#8 → Alu b.toNat := by unfold Alu; decide +kernel
  unfold alu at h
  simp only [lift,bind_ok,bind_tc_ok] at h
  split at h
  · rename_i e; exact all b (.inl ((UScalar.eq_equiv_bv_eq _ _).mp e))
  · simp only [ok.injEq,decide_eq_true_eq] at h; exact all b (.inr ((UScalar.eq_equiv_bv_eq _ _).mp h))

theorem legacy {s : Slice Std.U8} {op m : Std.U8} {f : GotUse} (run : classify_legacy s op m = ok f) (used : f ≠ .Slot) :
    op.val = 0xff ∧ m.val = 0x15 ∨ op.val = 0x8b ∧ Rip m.val := by
  unfold classify_legacy at run
  simp only [lift,bind_ok,bind_tc_ok] at run
  split at run
  · rename_i a
    split at run
    · rename_i b; exact .inl ⟨by rw [a]; rfl,by rw [b]; rfl⟩
    · rw [a] at run; exact absurd (ok_injective run).symm used
  · split at run
    · exact absurd (ok_injective run).symm used
    · rename_i b
      split at run
      · exact absurd (ok_injective run).symm used
      · rename_i c; exact .inr ⟨by rw [show op = 139#u8 by simpa only [bne_iff_ne,ne_eq,not_not] using b]; rfl,rip c⟩

theorem prefixed {op m : Std.U8} {wide : Bool} {f : GotUse} (run : classify_prefixed op m wide = ok f) (used : f ≠ .Slot) :
    Rip m.val ∧ (op.val = 0x8b ∨ Alu op.val) := by
  unfold classify_prefixed at run
  simp only [lift,bind_ok,bind_tc_ok] at run
  split at run
  · exact absurd (ok_injective run).symm used
  rename_i c
  refine ⟨rip c,?_⟩
  split at run
  · rename_i b; exact .inl (by rw [b]; rfl)
  obtain ⟨b,is,run⟩ := step run
  cases b
  · exact absurd (ok_injective run).symm used
  · exact .inr (member is)

theorem plain {s : Slice Std.U8} {op m : Std.U8} {lld : Bool} {f : GotUse} (run : classify_plain s op m lld = ok f) (used : f ≠ .Slot) :
    op.val = 0xff ∧ (m.val = 0x15 ∨ m.val = 0x25) ∨ Rip m.val ∧ (op.val = 0x8b ∨ Alu op.val) := by
  unfold classify_plain at run
  simp only [lift,bind_ok,bind_tc_ok] at run
  split at run
  · exact absurd (ok_injective run).symm used
  rename_i c
  have r := rip c
  have rest {b : Std.U8} (is : b = op) (run : (do
      let b1 ← alu b
      if b1 then ok GotUse.RelaxAlu32ToImmediate else ok GotUse.Slot) = ok f) : Rip m.val ∧ (op.val = 0x8b ∨ Alu op.val) := by
    obtain ⟨b1,al,run⟩ := step run
    cases b1
    · exact absurd (ok_injective run).symm used
    · exact ⟨r,.inr (member (is ▸ al))⟩
  split at run
  · split at run
    · rename_i a b; exact .inl ⟨rfl,.inl (by rw [b]; rfl)⟩
    split at run
    · rename_i a b; exact .inl ⟨rfl,.inr (by rw [b]; rfl)⟩
    obtain ⟨b,_,run⟩ := step run
    cases b
    · simp only [Bool.false_eq_true,ite_false] at run
      cases lld
      · exact .inr (rest rfl run)
      · exact absurd (ok_injective run).symm used
    · exact absurd (ok_injective run).symm used
  · obtain ⟨b,_,run⟩ := step run
    cases b
    swap
    · exact absurd (ok_injective run).symm used
    simp only [Bool.false_eq_true,ite_false] at run
    split at run
    · exact .inr ⟨r,.inl rfl⟩
    · cases lld
      · exact .inr (rest rfl run)
      · exact absurd (ok_injective run).symm used

/-- What the bytes before a field say if the instruction can change: `op` its opcode and `m` its operands. -/
def Changes (t op m : Nat) : Prop :=
  op = 0xff ∧ (m = 0x15 ∨ m = 0x25) ∧ (t = 9 ∨ t = 41) ∨ Rip m ∧ (t = 9 ∧ op = 0x8b ∨ t ∈ [41,42,43] ∧ (op = 0x8b ∨ Alu op))

private theorem read {s : Slice Std.U8} {n : Std.Usize} {b : Std.U8} (h : Slice.index_usize s n = ok b) : s.val[n.val]? = some b := by
  unfold Slice.index_usize at h
  cases e : s[n]? with
  | none => rw [e] at h; exact absurd h (by simp)
  | some x => rw [e] at h; have := ok_injective h; subst this; simp

private theorem less {s : Slice Std.U8} {k i : Std.Usize} (room : k.val ≤ s.val.length) (h : Slice.len s - k = ok i) : i.val = s.val.length - k.val := by
  obtain ⟨n,r,_,is⟩ := Straight.minusSize (Slice.len s) k room
  have : n = i := ok_injective (r.symm.trans h)
  rw [← this]; exact is

private theorem long {s : Slice Std.U8} {n : Std.Usize} {p} (h : s.val.length < n.val) (run : core.slice.Slice.split_at_checked s n = ok (some p)) : False := by
  unfold core.slice.Slice.split_at_checked at run
  rw [ite_eq_right (show ¬n ≤ s.length from fun x => by have : n.val ≤ s.val.length := x; omega)] at run
  exact absurd (ok_injective run) (by simp)

private theorem other {t : Std.U32} {s : Slice Std.U8} {executable : Bool} {f : GotUse} (run : classify_prefixed_or_legacy t s executable = ok f) (used : f ≠ .Slot) :
    2 ≤ s.val.length ∧ ∃ op m : Std.U8, s.val[s.val.length-2]? = some op ∧ s.val[s.val.length-1]? = some m ∧ Changes t.val op.val m.val := by
  unfold classify_prefixed_or_legacy at run
  split at run
  swap
  · exact absurd (ok_injective run).symm used
  rename_i two
  have two : 2 ≤ s.val.length := two
  obtain ⟨i,ri,run⟩ := step run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨before,_,run⟩ := step run
  obtain ⟨j,rj,run⟩ := step run
  obtain ⟨m,rm,run⟩ := step run
  obtain ⟨op,ro,run⟩ := step run
  refine ⟨two,op,m,?_,?_,?_⟩
  · have := read ro; rwa [show i.val = s.val.length - 2 from less (k := 2#usize) two ri] at this
  · have := read rm; rwa [show j.val = s.val.length - 1 from less (k := 1#usize) (by change 1 ≤ _; omega) rj] at this
  split at run
  · split at run
    swap
    · exact absurd (ok_injective run).symm used
    obtain ⟨_,_,run⟩ := step run
    obtain ⟨_,_,run⟩ := step run
    split at run
    swap
    · exact absurd (ok_injective run).symm used
    obtain ⟨_,_,run⟩ := step run
    split at run
    swap
    · exact absurd (ok_injective run).symm used
    obtain ⟨_,_,run⟩ := step run
    obtain ⟨_,_,run⟩ := step run
    obtain ⟨a,b⟩ := prefixed run used
    exact .inr ⟨a,.inr ⟨by decide,b⟩⟩
  · split at run
    swap
    · exact absurd (ok_injective run).symm used
    obtain ⟨_,_,run⟩ := step run
    obtain ⟨_,_,run⟩ := step run
    split at run
    swap
    · exact absurd (ok_injective run).symm used
    obtain ⟨_,_,run⟩ := step run
    obtain ⟨_,_,run⟩ := step run
    obtain ⟨_,_,run⟩ := step run
    obtain ⟨a,b⟩ := prefixed run used
    exact .inr ⟨a,.inr ⟨by decide,b⟩⟩
  · split at run
    swap
    · exact absurd (ok_injective run).symm used
    rcases legacy run used with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨a,.inl b,.inl rfl⟩
    · exact .inr ⟨b,.inl ⟨rfl,a⟩⟩
  · exact absurd (ok_injective run).symm used

/-- The linker changes no other instruction: the field is complete, has addend -4 and follows such an opcode. -/
theorem changes {t : Std.U32} {sec : Slice Std.U8} {offset : Std.U64} {addend : Std.I64} {executable lld : Bool} {f : GotUse}
    (run : classify_gotpcrel_for t sec offset addend executable lld = ok f) (used : f ≠ .Slot) :
    addend = (-4)#i64 ∧ 2 ≤ offset.val ∧ ∃ op m : Std.U8, sec.val[offset.val-2]? = some op ∧ sec.val[offset.val-1]? = some m ∧ Changes t.val op.val m.val := by
  unfold classify_gotpcrel_for at run
  split at run
  · exact absurd (ok_injective run).symm used
  rename_i four
  have four : addend = (-4)#i64 := by simpa only [bne_iff_ne,ne_eq,not_not] using four
  obtain ⟨o,conv,run⟩ := step run
  obtain ⟨r,run',fine,wrong⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec offset)
  have : r = o := ok_injective (run'.symm.trans conv)
  subst this
  by_cases small : offset.val ≤ Std.Usize.max
  swap
  · rw [wrong (by omega)] at run
    exact absurd (ok_injective run).symm used
  obtain ⟨off,rfl,same⟩ := fine small
  simp only at run
  obtain ⟨cut,is,run⟩ := step run
  cases cut with
  | none => exact absurd (ok_injective run).symm used
  | some cut =>
  obtain ⟨pre,field⟩ := cut
  have first : pre.val = sec.val.take off.val := by
    unfold core.slice.Slice.split_at_checked at is
    split at is
    · rename_i room
      obtain ⟨⟨a,b⟩,cut,_,_,first,_⟩ := Straight.result (core.slice.Slice.split_at.spec sec off room)
      rw [cut] at is
      simp only [bind_tc_ok] at is
      have := ok_injective is
      simp only [Option.some.injEq,Prod.mk.injEq] at this
      rw [← this.1]; exact first
    · exact absurd (ok_injective is) (by simp)
  simp only [uncurry] at run
  split at run
  · exact absurd (ok_injective run).symm used
  have found : 2 ≤ off.val ∧ ∃ op m : Std.U8, pre.val[pre.val.length-2]? = some op ∧ pre.val[pre.val.length-1]? = some m ∧ Changes t.val op.val m.val ∧ pre.val.length ≤ off.val := by
    have short : pre.val.length ≤ off.val := by rw [first,List.length_take]; omega
    split at run
    · obtain ⟨two,op,m,a,b,c⟩ := other run used
      exact ⟨by omega,op,m,a,b,c,short⟩
    · rename_i type_
      have type_ : t.val = 41 := by
        have : t = bald_elf_types.R_X86_64_GOTPCRELX := by simpa only [bne_iff_ne,ne_eq,not_not] using type_
        rw [this,bald_elf_types.R_X86_64_GOTPCRELX]; rfl
      split at run
      swap
      · exact absurd (ok_injective run).symm used
      rename_i two
      have two : 2 ≤ pre.val.length := two
      obtain ⟨i,ri,run⟩ := step run
      obtain ⟨_,_,run⟩ := step run
      obtain ⟨before,_,run⟩ := step run
      obtain ⟨j,rj,run⟩ := step run
      obtain ⟨m,rm,run⟩ := step run
      obtain ⟨op,ro,run⟩ := step run
      refine ⟨by omega,op,m,?_,?_,?_,short⟩
      · have := read ro; rwa [show i.val = pre.val.length - 2 from less (k := 2#usize) two ri] at this
      · have := read rm; rwa [show j.val = pre.val.length - 1 from less (k := 1#usize) (by change 1 ≤ _; omega) rj] at this
      · rcases plain run used with ⟨a,b⟩ | ⟨a,b⟩
        · exact .inl ⟨a,b,.inr type_⟩
        · exact .inr ⟨a,.inr ⟨by rw [type_]; decide,b⟩⟩
  obtain ⟨two,op,m,a,b,c,short⟩ := found
  have full : pre.val.length = off.val := by
    have : (pre.val.length - 1) < pre.val.length := (List.getElem?_eq_some_iff.mp b).1
    by_contra no
    rw [first,List.length_take] at short no this a b
    have whole : sec.val.length < off.val := by omega
    exact long whole is
  refine ⟨four,by rw [← same]; exact two,op,m,?_,?_,c⟩
  · rw [← same]
    rw [full,first,List.getElem?_take_of_lt (by omega)] at a
    exact a
  · rw [← same]
    rw [full,first,List.getElem?_take_of_lt (by omega)] at b
    exact b

#print axioms legacy
#print axioms changes
end Got.Change
