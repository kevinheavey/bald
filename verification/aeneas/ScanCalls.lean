import ScanStatic
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
/-! The calls that resolve a thread-local address in a static link. -/
namespace Scan.Static
open Scan.Forms
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The reference rewrites the access at this row together with the next row. -/
def Call (l : List Nat) (obj : bald_input_types.ObjectFile) (x y : LinkCrel.Record) : Prop := ∃ f c,
  (x.code = 19 ∧ gd l x.offset = some (f,c) ∨ x.code = 20 ∧ ld l x.offset = some (f,c)) ∧
    y.offset = x.offset + c.delta ∧ y.code ∈ c.codes ∧ y.addend = c.addend ∧ Resolver obj y.symbol

/-- What the general-dynamic forms say about the call. -/
theorem gd_callee {b a : List Nat} {f c} (h : gdForm b a = some (f,c)) :
    c = largeCallee ∨ c = ⟨8,[2,4],2^64-4⟩ ∧ a.take 4 = [0x66,0x66,0x48,0xe8] ∨
      c = ⟨8,[9,41],2^64-4⟩ ∧ a.take 4 = [0x66,0x48,0xff,0x15] := by
  unfold gdForm at h
  dsimp only at h
  split at h
  · rename_i k; cases h; exact .inr (.inl ⟨rfl,by simp only [Bool.and_eq_true,beq_iff_eq] at k; exact k.2⟩)
  · split at h
    · rename_i k; cases h; exact .inr (.inr ⟨rfl,by simp only [Bool.and_eq_true,beq_iff_eq] at k; exact k.2⟩)
    · split at h <;> cases h
      exact .inl rfl

theorem ld_callee {b a : List Nat} {f c} (h : ldForm b a = some (f,c)) :
    c = largeCallee ∨ c = ⟨5,[2,4],2^64-4⟩ ∨ c = ⟨6,[9,41],2^64-4⟩ := by
  unfold ldForm at h
  split at h
  · cases h
  · split at h
    · cases h; exact .inr (.inl rfl)
    · split at h
      · cases h; exact .inr (.inr rfl)
      · split at h <;> cases h
        exact .inl rfl

theorem seventh (s : Slice Std.U8) (p a b c d : Nat) (h : (after (nats s) p 15).take 4 = [a,b,c,d]) :
    p + 8 ≤ s.val.length ∧ byte s (p+7) = d := by
  have long : p + 8 ≤ s.val.length := by
    have := congrArg List.length h
    simp only [after,List.length_take,List.length_drop,size,List.length_cons,List.length_nil] at this
    omega
  rw [after_start s p long] at h
  simp only [List.cons.injEq] at h
  exact ⟨long,h.2.2.2.1⟩

/-- Bald accepts each call that the reference rewrites, consumes the next row and records no demand. -/
theorem call (cx : bald_reloc_scan_loop.FileCx) (program : Program cx) (x : bald_elf_abi.Rela) (home : Home cx (row x).symbol) (y : bald_elf_abi.Rela) (text : X86Section)
    (out : bald_reloc_scan_loop.demands.Demands) (site : bald_input_types.SectionRelocationId)
    (inside : (row x).offset ≤ text.bytes.val.length) (room : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (same : Call (nats text.bytes) cx.obj (row x) (row y)) :
    scan_tls_call cx x text (some y) out site = ok (.Ok 1#usize,out) := by
  obtain ⟨u,ru,vu⟩ := symbol x
  obtain ⟨g,rg,own⟩ := listed cx (UScalar.cast .Usize u)
  obtain ⟨t,rt,vt⟩ := code x
  obtain ⟨f,rf,even⟩ := flags cx program.known g own (home.even vu rg)
  obtain ⟨form,c,access,at_,code_,addend,named⟩ := same
  have gdn : bald_elf_types.R_X86_64_TLSGD = 19#u32 := by simp [bald_elf_types.R_X86_64_TLSGD]
  have ldn : bald_elf_types.R_X86_64_TLSLD = 20#u32 := by simp [bald_elf_types.R_X86_64_TLSLD]
  have own_ (s : Full) (h : s.flags = f) : Full.interposable s = ok none := interposable s (by rw [h]; exact even)
  unfold scan_tls_call
  simp only [ru,rg,rt,rf,bind_ok,bind_tc_ok,lift,own_,gdn,ldn]
  rcases access with ⟨kind,is⟩ | ⟨kind,is⟩
  · have : t = 19#u32 := UScalar.eq_of_val_eq (by rw [vt,kind]; rfl)
    subst this
    have form_ := tlsgd_exact text.bytes x.r_offset inside room
    rw [show x.r_offset.val = (row x).offset from rfl,is] at form_
    have valid (i : Std.U64) (large indirect : Bool) (di : c.delta = i.val) (cs : c.codes = callees large indirect)
        (ad : c.addend = if large then 0 else 2^64-4) :=
      resolved cx.obj x y i large indirect (by rw [← cs]; exact code_) (by rw [← di]; exact at_) (by rw [← ad]; exact addend) named
    have no : (decide (19#u32 = 19#u32) || decide (19#u32 = 20#u32)) = true := by decide
    simp only [ite_true,form_,bind_ok,bind_tc_ok,Option.map_some,program.wide,Full.shared,program.shared,own_,
      core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false]
    have picks : c = largeCallee ∨ c = ⟨8,[2,4],2^64-4⟩ ∧ (after (nats text.bytes) (row x).offset 15).take 4 = [0x66,0x66,0x48,0xe8] ∨
        c = ⟨8,[9,41],2^64-4⟩ ∧ (after (nats text.bytes) (row x).offset 15).take 4 = [0x66,0x48,0xff,0x15] := by
      rcases Option.or_eq_some_iff.mp (Option.filter_eq_some_iff.mp is).1 with h | h
      · exact gd_callee h
      · exact gd_callee h.2
    obtain ⟨off,cast,at'⟩ := offset_exact text.bytes x.r_offset inside
    obtain ⟨p7,r7,w7,v7⟩ := Straight.plusSize off 7#usize (by
      change off.val + 7 ≤ _
      have : off.val ≤ text.bytes.val.length := by rw [at']; exact inside
      omega)
    have place : p7.val = (row x).offset + 7 := by rw [v7,at']; rfl
    rcases picks with rfl | ⟨rfl,seq⟩ | ⟨rfl,seq⟩
    · have v := valid 6#u64 true false rfl rfl rfl
      simp only [gdKind,ite_true,bind_ok,bind_tc_ok,core.option.Option.is_some_and]
      first | refine (Straight.pass (Straight.holds _ (by decide)) _).trans ?_ | skip
      refine (Straight.pass v _).trans ?_
      exact ite_eq_left rfl
    · have v := valid 8#u64 false false rfl rfl rfl
      obtain ⟨long,last⟩ := seventh _ _ _ _ _ _ seq
      obtain ⟨b,rb,vb⟩ := Scan.Forms.single text.bytes p7 (by omega)
      rw [place,last] at vb
      have : b = 0xe8#u8 := UScalar.eq_of_val_eq vb
      subst this
      simp only [gdKind,largeCallee,Callee.mk.injEq,Nat.reduceEqDiff,false_and,ite_false,lift,bind_ok,bind_tc_ok,cast,r7,w7,rb]
      first | refine (Straight.pass (Straight.holds _ (by decide)) _).trans ?_ | skip
      have plain : (do
          let b : Bool ← (match (0xe8#u8 : Std.U8) with | 21#uscalar => ok true | _ => ok false)
          ok (8#u64,false,b) : Result (Std.U64 × Bool × Bool)) = ok (8#u64,false,false) := Straight.pass (x := false) rfl _
      refine (Straight.pass plain _).trans ?_
      refine (Straight.pass v _).trans ?_
      exact ite_eq_left rfl
    · have v := valid 8#u64 false true rfl rfl rfl
      obtain ⟨long,last⟩ := seventh _ _ _ _ _ _ seq
      obtain ⟨b,rb,vb⟩ := Scan.Forms.single text.bytes p7 (by omega)
      rw [place,last] at vb
      have : b = 0x15#u8 := UScalar.eq_of_val_eq vb
      subst this
      simp only [gdKind,largeCallee,Callee.mk.injEq,Nat.reduceEqDiff,false_and,ite_false,lift,bind_ok,bind_tc_ok,cast,r7,w7,rb]
      first | refine (Straight.pass (Straight.holds _ (by decide)) _).trans ?_ | skip
      have through : (do
          let b : Bool ← (match (0x15#u8 : Std.U8) with | 21#uscalar => ok true | _ => ok false)
          ok (8#u64,false,b) : Result (Std.U64 × Bool × Bool)) = ok (8#u64,false,true) := Straight.pass (x := true) rfl _
      refine (Straight.pass through _).trans ?_
      refine (Straight.pass v _).trans ?_
      exact ite_eq_left rfl
  · have : t = 20#u32 := UScalar.eq_of_val_eq (by rw [vt,kind]; rfl)
    subst this
    have form_ := tlsld_exact text.bytes x.r_offset inside room
    rw [show x.r_offset.val = (row x).offset from rfl,is] at form_
    have valid (i : Std.U64) (large indirect : Bool) (di : c.delta = i.val) (cs : c.codes = callees large indirect)
        (ad : c.addend = if large then 0 else 2^64-4) :=
      resolved cx.obj x y i large indirect (by rw [← cs]; exact code_) (by rw [← di]; exact at_) (by rw [← ad]; exact addend) named
    have no : (decide (20#u32 = 19#u32) || decide (20#u32 = 20#u32)) = true := by decide
    have ne : ¬(20#u32 : Std.U32) = 19#u32 := by decide
    simp only [ite_true,ne,ite_false,form_,bind_ok,bind_tc_ok,Option.map_some]
    have picks : c = largeCallee ∨ c = ⟨5,[2,4],2^64-4⟩ ∨ c = ⟨6,[9,41],2^64-4⟩ :=
      ld_callee (Option.filter_eq_some_iff.mp is).1
    rcases picks with rfl | rfl | rfl
    · have v := valid 6#u64 true false rfl rfl rfl
      simp only [ldKind,ite_true,bind_ok,bind_tc_ok]
      first | refine (Straight.pass (Straight.holds _ (by decide)) _).trans ?_ | skip
      refine (Straight.pass v _).trans ?_
      exact ite_eq_left rfl
    · have v := valid 5#u64 false false rfl rfl rfl
      simp only [ldKind,largeCallee,Callee.mk.injEq,Nat.reduceEqDiff,false_and,ite_false,ite_true,bind_ok,bind_tc_ok]
      first | refine (Straight.pass (Straight.holds _ (by decide)) _).trans ?_ | skip
      refine (Straight.pass v _).trans ?_
      exact ite_eq_left rfl
    · have v := valid 6#u64 false true rfl rfl rfl
      simp only [ldKind,largeCallee,Callee.mk.injEq,List.cons.injEq,Nat.reduceEqDiff,false_and,and_false,ite_false,bind_ok,bind_tc_ok]
      first | refine (Straight.pass (Straight.holds _ (by decide)) _).trans ?_ | skip
      refine (Straight.pass v _).trans ?_
      exact ite_eq_left rfl

#print axioms call
end Scan.Static
