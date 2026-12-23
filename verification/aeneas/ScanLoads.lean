import ScanForms

/-! The other thread-local accesses: loads of an offset from the GOT and TLS
descriptors, with and without an APX prefix. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Scan.Forms

/-- The rewrite of an initial-exec load. All of them end at the field. -/
def ie (rtype : Nat) (l : List Nat) (p : Nat) : Option Form :=
  if p + 4 ≤ l.length then (if rtype = 44 then apxForm 0x8b (before l p 4) else ieForm (before l p 3)) else none

/-- The new instruction by its opcode, which follows the prefixes. -/
def ieKind (f : Form) : GotTpRewrite :=
  match f.code[f.back - 2]? with
  | some 0xc7 => .MovImm
  | some 0x81 => .AddImm
  | _ => .LeaDisp

/-- TLS descriptors: the `lea` of the descriptor becomes a `mov`. -/
def desc (apx : Bool) (l : List Nat) (p : Nat) : Bool :=
  decide (p + 4 ≤ l.length) && (if apx then apxForm 0x8d (before l p 4) else descForm (before l p 3)).isSome

/-! Facts about one byte, checked for all values. -/

private theorem all_bytes (P : Nat → Bool) (h : ∀ i : Fin 256, P i.val = true) (n : Nat) (lt : n < 256) : P n = true :=
  h ⟨n,lt⟩

theorem byte_lt (s : Slice Std.U8) (p : Nat) : byte s p < 256 := by
  unfold byte
  rw [List.getElem?_map]
  cases s.val[p]? with
  | none => decide
  | some b => exact b.hBounds

private theorem middle (m : Nat) (lt : m < 256) (rip : m &&& 0xc7 = 5) : m >>> 3 < 8 ∧ m >>> 3 &&& 7 = m >>> 3 := by
  have := all_bytes (fun m => m &&& 0xc7 != 5 || (decide (m >>> 3 < 8) && m >>> 3 &&& 7 == m >>> 3)) (by decide +kernel) m lt
  simpa [rip] using this

private theorem ie_plain (rex op m : Nat) (ltm : m < 256) : (ieForm [rex,op,m]).map ieKind =
    if m &&& 0xc7 = 5 ∧ (rex = 0x48 ∨ rex = 0x4c) then
      (if op = 0x8b then some .MovImm else if op = 3 then
        some (if m >>> 3 &&& 7 = 4 then .AddImm else .LeaDisp) else none) else none := by
  unfold ieForm ripReg
  by_cases r : rex = 0x48 ∨ rex = 0x4c
  swap
  · have : ¬(rex == 0x48 || rex == 0x4c) = true := by simpa using r
    simp [guard,this,r]
  have yes : (rex == 0x48 || rex == 0x4c) = true := by simpa using r
  by_cases rip : m &&& 0xc7 = 5
  swap
  · simp [guard,yes,rip]
  have := (middle m ltm rip).2
  by_cases a : op = 0x8b
  · simp [guard,yes,rip,r,a,ieKind]
  by_cases b : op = 3
  · by_cases four : m >>> 3 = 4
    · simp [guard,yes,rip,r,b,this,four,ieKind]
    · simp [guard,yes,rip,r,b,this,four,ieKind]
  · simp [guard,yes,rip,r,a,b]

private theorem apx_plain (op a p o m : Nat) : (apxForm op [a,p,o,m]).isSome =
    decide (a = 0xd5 ∧ p &&& 0xbb = 8 ∧ o = op ∧ m &&& 0xc7 = 5) := by
  unfold apxForm ripReg
  split
  · rename_i h
    simp only [List.cons.injEq,and_true] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    by_cases x : o = op <;> by_cases y : p &&& 0xbb = 8 <;> by_cases z : m &&& 0xc7 = 5 <;> simp [guard,x,y,z]
  · rename_i h
    have : ¬a = 0xd5 := fun e => h p o m (by rw [e])
    simp [this]

private theorem desc_plain (rex op m : Nat) : (descForm [rex,op,m]).isSome =
    decide ((rex = 0x48 ∨ rex = 0x4c) ∧ op = 0x8d ∧ m &&& 0xc7 = 5) := by
  unfold descForm ripReg
  split
  · rename_i h
    simp only [List.cons.injEq,and_true] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    by_cases x : rex = 0x48 ∨ rex = 0x4c
    · have yes : (rex == 0x48 || rex == 0x4c) = true := by simpa using x
      by_cases z : m &&& 0xc7 = 5 <;> simp [guard,x,yes,z]
    · have : ¬(rex == 0x48 || rex == 0x4c) = true := by simpa using x
      simp [guard,this,x]
  · rename_i h
    have : ¬op = 0x8d := fun e => h rex m (by rw [e])
    simp [this]

/-- The four bytes before a field, which all of these forms read. -/
private theorem reads (s : Slice Std.U8) (off : Std.Usize) (k : Std.Usize) (n : Nat) (is : k.val = n) (pos : 0 < n)
    (le : n ≤ off.val) (fits : off.val ≤ s.val.length) : ∃ i : Std.Usize, off - k = ok i ∧ Std.Usize.wrapping_sub off k = i ∧
      ∃ b : Std.U8, Slice.index_usize s i = ok b ∧ b.val = byte s (off.val - n) := by
  obtain ⟨i,a,b,c⟩ := Straight.minusSize off k (by omega)
  obtain ⟨x,q,v⟩ := single s i (by omega)
  exact ⟨i,a,b,x,q,by rw [v,c,is]⟩

private theorem rex_short (b : Std.U8) : (do
      let r ← (match b with | 72#uscalar => ok true | 76#uscalar => ok true | _ => ok false : Result Bool)
      if r = true then ok true else ok false) = ok (decide (b.val = 0x48 ∨ b.val = 0x4c)) := by
  refine (rex_then b _).trans ?_
  by_cases h : b.val = 0x48 ∨ b.val = 0x4c <;> simp [h]

private theorem opcode (op m : Std.U8) :
    (match op with
      | 139#uscalar => ok (some GotTpRewrite.MovImm)
      | 3#uscalar => do
        let i8 ← m >>> 3#i32
        if i8 &&& 7#u8 = 4#u8 then ok (some GotTpRewrite.AddImm) else ok (some GotTpRewrite.LeaDisp)
      | _ => ok none : Result (Option GotTpRewrite)) =
    ok (if op.val = 0x8b then some .MovImm else if op.val = 3 then
      some (if m.val >>> 3 &&& 7 = 4 then .AddImm else .LeaDisp) else none) := by
  split
  · rfl
  · rw [Straight.shr m 3#i32 (by decide)]
    have : ((UScalar.mk (m.bv >>> (3#i32 : Std.I32).toNat) : Std.U8) &&& 7#u8 = 4#u8) ↔ m.val >>> 3 &&& 7 = 4 := by
      rw [UScalar.eq_equiv,UScalar.val_and]
      have : (UScalar.mk (m.bv >>> (3#i32 : Std.I32).toNat) : Std.U8).val = m.val >>> 3 := BitVec.toNat_ushiftRight ..
      rw [this]
      exact Iff.rfl
    simp only [bind_ok,bind_tc_ok,this]
    split <;> rfl
  · rename_i a b
    have a : ¬op.val = 0x8b := fun e => a ((UScalar.eq_equiv _ _).mpr e)
    have b : ¬op.val = 3 := fun e => b ((UScalar.eq_equiv _ _).mpr e)
    simp [a,b]

/-- The same without overflow checks. -/
private theorem opcode' (op m : Std.U8) :
    (match op with
      | 139#uscalar => ok (some GotTpRewrite.MovImm)
      | 3#uscalar => if Std.U8.wrapping_shr m (IScalar.hcast .U32 3#i32) &&& 7#u8 = 4#u8 then ok (some GotTpRewrite.AddImm)
        else ok (some GotTpRewrite.LeaDisp)
      | _ => ok none : Result (Option GotTpRewrite)) =
    ok (if op.val = 0x8b then some .MovImm else if op.val = 3 then
      some (if m.val >>> 3 &&& 7 = 4 then .AddImm else .LeaDisp) else none) := by
  rw [← opcode op m]
  split
  · rfl
  · rw [Straight.shr m 3#i32 (by decide),show Std.U8.wrapping_shr m (IScalar.hcast .U32 3#i32) = ⟨m.bv >>> (3#i32 : Std.I32).toNat⟩ from
      (UScalar.eq_equiv_bv_eq _ _).mpr rfl]
    simp only [bind_ok,bind_tc_ok]
  · rfl

/-- Bald recognizes exactly the initial-exec loads that the reference rewrites. -/
theorem gottpoff_exact (rtype : Std.U32) (s : Slice Std.U8) (r : Std.U64) (inside : r.val ≤ s.val.length)
    (room : s.val.length + 32 ≤ Std.Usize.max) :
    gottpoff_relaxable rtype s r = ok ((ie rtype.val (nats s) r.val).map ieKind) := by
  obtain ⟨off,cast,same⟩ := offset_exact s r inside
  rw [← same] at inside ⊢
  clear same
  obtain ⟨a4,r4,w4,v4⟩ := Straight.plusSize off 4#usize (by change off.val + 4 ≤ _; omega)
  replace v4 : a4.val = off.val + 4 := v4
  have low : off < 3#usize ↔ ¬3 ≤ off.val := by change off.val < 3 ↔ _; omega
  have high : a4 > Slice.len s ↔ ¬off.val + 4 ≤ s.val.length := by change s.val.length < a4.val ↔ _; omega
  have apx : rtype = bald_elf_types.R_X86_64_CODE_4_GOTTPOFF ↔ rtype.val = 44 := by
    rw [bald_elf_types.R_X86_64_CODE_4_GOTTPOFF]; exact UScalar.eq_equiv _ _
  unfold gottpoff_relaxable ie
  rw [before_three s _ inside,before_four s _ inside,size]
  simp only [cast,r4,w4,lift,bind_ok,bind_tc_ok,low,high,apx]
  by_cases three : 3 ≤ off.val
  swap
  · have four : ¬4 ≤ off.val := by omega
    simp only [three,four,not_false_eq_true,ite_true,ite_false]
    split
    · split <;> rfl
    · rfl
  by_cases fits : off.val + 4 ≤ s.val.length
  swap
  · simp only [three,fits,not_true_eq_false,not_false_eq_true,ite_true,ite_false]
    rfl
  obtain ⟨i1,s1,x1,m,q1,u1⟩ := reads s off 1#usize 1 rfl (by decide) (by omega) inside
  obtain ⟨i2,s2,x2,op,q2,u2⟩ := reads s off 2#usize 2 rfl (by decide) (by omega) inside
  obtain ⟨i3,s3,x3,rex,q3,u3⟩ := reads s off 3#usize 3 rfl (by decide) (by omega) inside
  have rip : (m &&& 199#u8) != 5#u8 ↔ ¬m.val &&& 0xc7 = 5 := by
    rw [bne_iff_ne,ne_eq,UScalar.eq_equiv,UScalar.val_and]; exact Iff.rfl
  simp only [three,fits,not_true_eq_false,ite_false,ite_true,s1,x1,q1,s2,x2,q2,s3,x3,q3,bind_ok,bind_tc_ok,lift,← u1,← u2,← u3,rip]
  by_cases rm : m.val &&& 0xc7 = 5
  swap
  · have plain := ie_plain rex.val op.val m.val m.hBounds
    simp only [rm,not_false_eq_true,ite_true]
    split
    · split
      · have := apx_plain 0x8b (byte s (off.val-4)) rex.val op.val m.val
        simp only [rm,and_false,decide_false,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at this
        rw [this]
        rfl
      · rfl
    · rw [plain]
      simp [rm]
  simp only [rm,not_true_eq_false,ite_false]
  by_cases typed : rtype.val = 44
  · simp only [typed,ite_true]
    by_cases four : 4 ≤ off.val
    swap
    · have ge : ¬off ≥ 4#usize := four
      simp only [ge,four,ite_false,bind_ok,bind_tc_ok]
      rfl
    have ge : off ≥ 4#usize := four
    obtain ⟨i4,s4,x4,a,q4,u4⟩ := reads s off 4#usize 4 rfl (by decide) four inside
    have pre : a = 213#u8 ↔ a.val = 0xd5 := lits a 213#u8
    have mask : (rex &&& 187#u8) = 8#u8 ↔ rex.val &&& 0xbb = 8 := by
      rw [UScalar.eq_equiv,UScalar.val_and]; exact Iff.rfl
    have code : op = 139#u8 ↔ op.val = 0x8b := lits op 139#u8
    simp only [ge,four,ite_true,s4,x4,q4,bind_ok,bind_tc_ok,← u4,pre,mask,code]
    have known := apx_plain 0x8b a.val rex.val op.val m.val
    simp only [rm,and_true] at known
    have kind (f) (h : apxForm 0x8b [a.val,rex.val,op.val,m.val] = some f) : ieKind f = .MovImm := by
      unfold apxForm at h
      split at h
      · simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,_,_,h⟩ := h
        cases h
        rfl
      · cases h
    cases form : apxForm 0x8b [a.val,rex.val,op.val,m.val] with
    | none =>
      rw [form] at known
      simp only [Option.isSome_none] at known
      have no := of_decide_eq_false known.symm
      by_cases x : a.val = 0xd5 <;> by_cases y : rex.val &&& 0xbb = 8 <;> by_cases z : op.val = 0x8b <;>
        simp_all [core.bool.Bool.then_some]
    | some f =>
      rw [form] at known
      simp only [Option.isSome_some] at known
      obtain ⟨x,y,z⟩ := of_decide_eq_true known.symm
      simp [x,y,z,core.bool.Bool.then_some,kind f form]
  · simp only [typed,ite_false]
    rw [ie_plain _ _ _ m.hBounds]
    have w : (rex != 72#u8) = true ↔ ¬rex.val = 0x48 := by rw [bne_iff_ne,ne_eq,UScalar.eq_equiv]; exact Iff.rfl
    have r' : (rex != 76#u8) = true ↔ ¬rex.val = 0x4c := by rw [bne_iff_ne,ne_eq,UScalar.eq_equiv]; exact Iff.rfl
    simp only [w,r',rm,true_and]
    by_cases x : rex.val = 0x48
    · simp only [x,not_true_eq_false,ite_false,true_or,ite_true]
      first | exact opcode op m | exact opcode' op m
    by_cases y : rex.val = 0x4c
    · simp only [x,y,not_true_eq_false,not_false_eq_true,ite_false,or_true,ite_true]
      first | exact opcode op m | exact opcode' op m
    · simp only [x,y,not_false_eq_true,ite_true,or_self,ite_false]

/-- Bald recognizes exactly the TLS descriptors that the reference rewrites. -/
theorem tlsdesc_exact (s : Slice Std.U8) (r : Std.U64) (apx : Bool) (inside : r.val ≤ s.val.length)
    (room : s.val.length + 32 ≤ Std.Usize.max) :
    tlsdesc_relaxable s r apx false = ok (desc apx (nats s) r.val) := by
  obtain ⟨off,cast,same⟩ := offset_exact s r inside
  rw [← same] at inside ⊢
  clear same
  obtain ⟨a4,r4,w4,v4⟩ := Straight.plusSize off 4#usize (by change off.val + 4 ≤ _; omega)
  replace v4 : a4.val = off.val + 4 := v4
  have high : a4 > Slice.len s ↔ ¬off.val + 4 ≤ s.val.length := by change s.val.length < a4.val ↔ _; omega
  obtain ⟨n,runs,is⟩ : ∃ n : Std.Usize, (3#usize + core.convert.num.FromUsizeBool.from apx = ok n ∧
      Std.Usize.wrapping_add 3#usize (core.convert.num.FromUsizeBool.from apx) = n) ∧ n.val = if apx then 4 else 3 := by
    obtain ⟨n,a,b,c⟩ := Straight.plusSize 3#usize (core.convert.num.FromUsizeBool.from apx) (by cases apx <;> simp [core.convert.num.FromUsizeBool.from] <;> omega)
    exact ⟨n,⟨a,b⟩,by rw [c]; cases apx <;> rfl⟩
  have low : off < n ↔ ¬(if apx then 4 else 3) ≤ off.val := by change off.val < n.val ↔ _; omega
  unfold tlsdesc_relaxable desc
  rw [before_three s _ inside,before_four s _ inside,size]
  rw [cast]
  simp only [r4,w4,runs.1,runs.2,bind_ok,bind_tc_ok,low,high,lift]
  by_cases enough : (if apx then 4 else 3) ≤ off.val
  swap
  · rw [ite_eq_left enough]
    cases apx
    · have enough : ¬3 ≤ off.val := enough
      simp [enough,descForm]
    · have enough : ¬4 ≤ off.val := enough
      simp [enough,apxForm]
  by_cases fits : off.val + 4 ≤ s.val.length
  swap
  · rw [ite_eq_right (not_not_intro enough),ite_eq_left fits]
    simp [fits]
  have three : 3 ≤ off.val := by split at enough <;> omega
  obtain ⟨i1,s1,x1,m,q1,u1⟩ := reads s off 1#usize 1 rfl (by decide) (by omega) inside
  obtain ⟨i2,s2,x2,op,q2,u2⟩ := reads s off 2#usize 2 rfl (by decide) (by omega) inside
  obtain ⟨i3,s3,x3,rex,q3,u3⟩ := reads s off 3#usize 3 rfl (by decide) (by omega) inside
  have rip : (m &&& 199#u8) = 5#u8 ↔ m.val &&& 0xc7 = 5 := by rw [UScalar.eq_equiv,UScalar.val_and]; exact Iff.rfl
  have lea : op = 141#u8 ↔ op.val = 0x8d := lits op 141#u8
  simp only [enough,fits,three,not_true_eq_false,ite_false,ite_true,s1,x1,q1,s2,x2,q2,s3,x3,q3,bind_ok,bind_tc_ok,
    ← u1,← u2,← u3,rip,lea,decide_true,Bool.true_and]
  cases apx
  · simp only [Bool.false_eq_true,ite_false]
    rw [desc_plain]
    refine (congrArg (· >>= _) (rex_short rex)).trans ?_
    by_cases x : rex.val = 0x48 ∨ rex.val = 0x4c <;> by_cases y : op.val = 0x8d <;> simp [x,y]
  · simp only [ite_true] at enough ⊢
    obtain ⟨i4,s4,x4,a,q4,u4⟩ := reads s off 4#usize 4 rfl (by decide) enough inside
    have pre : a = 213#u8 ↔ a.val = 0xd5 := lits a 213#u8
    simp only [enough,ite_true,s4,x4,q4,bind_ok,bind_tc_ok,← u4,pre]
    rw [apx_plain]
    have mask : (rex &&& 187#u8) = 8#u8 ↔ rex.val &&& 0xbb = 8 := by
      rw [UScalar.eq_equiv,UScalar.val_and]; exact Iff.rfl
    simp only [mask]
    by_cases x : a.val = 0xd5 <;> by_cases y : rex.val &&& 0xbb = 8 <;> by_cases z : op.val = 0x8d <;> simp [x,y,z]

#print axioms gottpoff_exact
#print axioms tlsdesc_exact
end Scan.Forms
