import GotOperand

/-! **Whatever Bald does to an instruction so that it needs no word in the GOT is right** in the sense of the claim about whole links. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace GotWritten
open SystemLink SystemLink.Meaning SystemLink.Stages Got.Forms Got.Rewrite
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {s t : Slice Std.U8} {i : ApplyInput (σ := σ)}
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {fit : Fit}

/-- The file has the bytes that Bald left at the instruction, with the prefix that the relocation names. -/
def Filed (c : Case) (base : Nat) (t : Slice Std.U8) (off code : Nat) : Prop := if code = 42 ∨ code = 43 then There c base t off 3 7 else There c base t off 2 6

theorem Filed.short {off code : Nat} (three : code = 42 ∨ code = 43 → 3 ≤ off) (h : Filed c base t off code) : There c base t off 2 6 := by
  unfold Filed at h
  split at h
  · next k =>
    have := three k
    have := h.drop 1
    unfold There
    rw [show base+off-3+1 = base+off-2 by omega,← List.map_drop,List.drop_take,List.drop_drop,show off-3+1 = off-2 by omega] at this
    exact this
  · exact h

/-- What the symbol and the output have to be, by what the instruction does with the address. -/
structure Fine (i : ApplyInput (σ := σ)) (c : Case) (file S : Nat) (d : Contribution) (r : Reloc) : Prop where
  /-- Bald knows whether a loader can move the file, and relaxes no address that stays where it is if so. -/
  still : Apply.pic i = false → c.view.kind = 2
  moves : Apply.pic i = true → c.immobile (c.link.key file r.symbol) = false
  loads : old i 2 ≠ some 0xff → c.stands (c.link.key file r.symbol) S 0 true = true
  calls : old i 2 = some 0xff → c.reaches (c.link.key file r.symbol) S = true
  /-- `-z call-nop` has its usual value. -/
  nop : i.layout.x86_call_nop.byte = 103#u8 ∧ i.layout.x86_call_nop.suffix = false
  /-- A REX2 prefix selects the ordinary opcodes. -/
  map : ∀ b, i.rtype.val = 43 → old i 3 = some b → b < 128
  /-- The claim accepts a changed load for a relocation of the old kind if it has 64 bits and can't be part of a store. -/
  legacy : i.rtype.val = 9 → old i 2 = some 0x8b → (∃ b, old i 3 = some b ∧ b/8 = 9) ∧ ¬GotChanged.Store d r
  /-- A program at a fixed place is in the lowest 2 GiB. -/
  low : Apply.pic i = false → SystemLink.reduce .signed S < 2^31

theorem mobile {k : Key} (h : c.view.kind = 2) : c.immobile k = false := by simp [Case.immobile,h]

/-- **A load that became `lea`.** -/
theorem load (site : Site s i base S d r) (fresh : Apply.Fresh s i (reach i.rtype.val)) (fine : Fine i c file S d r) {flags : Option Std.U8} {kind : bald_x86_got_relax.GotUse}
    (chosen : got.got_use i flags (Apply.pic i) = ok kind) (mov : kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea)
    (fits : Apply.Small 32 (SystemLink.reduce .signed ((S : Int)+r.addend-(base+r.offset : Nat))))
    (is : t.val = (s.val.setSlice! (i.off.val-2) (Apply.codes [0x8d])).setSlice! i.off.val (Apply.little 4 (CoreLink.Patch.word 4 ((S : Int)+r.addend-(base+r.offset : Nat)))))
    (filed : Filed c base t i.off.val i.rtype.val) :
    c.field base file d r (RelaxMeans.rule fit) = some (r.offset-2,6) ∧ Same s t i.off.val 2 := by
  have some_ : kind ≠ .Slot := by rintro rfl; rcases mov with h | h <;> cases h
  obtain ⟨back_,start,after,e,shape⟩ := classified chosen some_
  have start' : 2 ≤ i.off.val := by rw [← site.same]; exact start
  have srcs : i.rela.r_offset.val ≤ i.src.val.length := by omega
  obtain ⟨op,atO,oldO⟩ := read_old (i := i) (k := 2) start (by decide) srcs
  obtain ⟨m,atM,oldM⟩ := read_old (i := i) (k := 1) (by omega) (by decide) srcs
  have named := prefixed_form (n := i.rtype.val) (by rw [shape]; exact some_)
  have three : i.rtype.val = 42 ∨ i.rtype.val = 43 → 3 ≤ i.off.val := by
    intro k
    rw [← site.same]
    by_contra small
    rcases k with k | k
    · exact named.1 k (by unfold old back; rw [ite_eq_right small])
    · exact named.2 k (by unfold old back; rw [ite_eq_right (by omega)])
  rw [oldO,oldM,Option.getD_some,Option.getD_some] at shape
  obtain ⟨which,eight,rip⟩ := load_form mov shape
  obtain ⟨bytes,rest⟩ := laid_lea start' (Apply.little_length ..) site.room (by rw [fresh 1 (reach_one _) (by omega)]; exact atM) is
  have there := filed.short three
  unfold There at there
  rw [bytes,List.map_append,four_codes,← word_near,← site.offset] at there
  have loads_ : RelaxMeans.Loads d r 0x8b m.val := {
    far := by rw [site.offset]; exact start'
    addend := by rw [site.addend,back_]
    was := ⟨site.data 2 (by decide) (by rw [site.offset]; exact start') _ (by rw [oldO,eight]),site.data 1 (by decide) (by rw [site.offset]; omega) _ oldM⟩
    form := mode rip m.hBounds }
  have moves : c.immobile (c.link.key file r.symbol) = false := by
    cases p : Apply.pic i with
    | true => exact fine.moves p
    | false => exact mobile (fine.still p)
  have stands := fine.loads (by rw [oldO,eight]; decide)
  refine ⟨?_,rest⟩
  rcases which with ⟨nine,_⟩ | k
  · obtain ⟨⟨b,three_,wide⟩,no⟩ := fine.legacy nine (by rw [oldO,eight])
    have le : 3 ≤ r.offset := by
      rw [site.offset,← site.same]
      by_contra small
      unfold old back at three_; rw [ite_eq_right small] at three_; cases three_
    exact GotChanged.lea_legacy (by rw [site.code]; exact nine) ⟨site.data 3 (by decide) le _ three_,wide⟩ no loads_ there site.small near fits.1 fits.2 moves stands
  · exact GotChanged.lea (by rw [site.code]; exact k) loads_ there site.small near fits.1 fits.2 moves stands

/-- What a successful write of a number leaves. -/
theorem wrote32 {y t : Slice Std.U8} {off : Std.Usize} {v : Std.U32} (h : bald_output_apply_util.write32_at_off y off v = ok t) (room : off.val+4 ≤ y.val.length) :
    t.val = y.val.setSlice! off.val (Apply.little 4 v.val) := by
  obtain ⟨u,run,is⟩ := Apply.write32 y off v room
  rw [← ParseRun.same (run.symm.trans h)]; exact is

/-- The rewrite to a number, read backwards. -/
theorem number_run {dst t : Slice Std.U8} {off : Std.Usize} {plan : bald_x86_got_relax.Immediate} {b : Bool} (h : (do
      let (value,dst1) ← bald_x86_got_relax.Immediate.rewrite plan dst off
      let dst2 ← bald_output_apply_util.write32_at_off dst1 off value
      ok (true,dst2) : Std.Result (Bool × Slice Std.U8)) = ok (b,t)) :
    ∃ y, bald_x86_got_relax.rewrite_immediate dst off plan.kind plan.relaxation = ok y ∧ (off.val+4 ≤ y.val.length → t.val = y.val.setSlice! off.val (Apply.little 4 plan.value.val)) := by
  obtain ⟨⟨value,y⟩,one,h⟩ := took h
  unfold bald_x86_got_relax.Immediate.rewrite at one
  obtain ⟨y',two,one⟩ := took one
  cases ParseRun.same one
  obtain ⟨u,three,h⟩ := took h
  cases ParseRun.same h
  exact ⟨_,two,wrote32 three⟩

/-- **How Bald changes a load:** to `lea` if the distance fits, or else to a number. -/
theorem load_run {off : Std.Usize} {n : Std.U32} {kind : bald_x86_got_relax.GotUse} {pic imm : Bool} {nop : Std.U8 × Bool} {v a p : Std.I64}
    (mov : kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea) (start : 2 ≤ off.val) (room : off.val+4 ≤ s.val.length) (near_ : Got.Range.distance v.val a.val p.val =
      (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p).val)
    (run : got.relax s off (n,kind) (pic,imm) nop (v,a,p) = ok (true,t)) :
    Apply.Small 32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p).val ∧ t.val = (s.val.setSlice! (off.val-2) (Apply.codes [0x8d])).setSlice! off.val
      (Apply.little 4 (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) : Std.U32).val) ∨
    ∃ q dst y, Got.Range.settle 0 kind n.val pic imm v.val (Got.Range.distance v.val a.val p.val) = .Immediate q ∧
      dst.val = s.val.setSlice! (off.val-2) (Apply.codes [0x8d]) ∧ bald_x86_got_relax.rewrite_immediate dst off kind q = ok y ∧
      (off.val+4 ≤ y.val.length → t.val = y.val.setSlice! off.val (Apply.little 4 (IScalar.hcast .U32 v : Std.U32).val)) := by
  obtain ⟨b,sub2,sub2_w,b_is⟩ := Straight.minusSize off 2#usize start
  have b_is : b.val = off.val-2 := b_is
  obtain ⟨o,back_,cut,_,put⟩ := Apply.index_mut s b (by omega)
  have put : (back_ 141#u8).val = s.val.setSlice! (off.val-2) (Apply.codes [0x8d]) := by rw [put,b_is]; rfl
  have long : (back_ 141#u8).val.length = s.val.length := by rw [put,Apply.edited_length]
  have some_ : kind ≠ .Slot := by rintro rfl; rcases mov with h | h <;> cases h
  have run : (if (!decide (Apply.Small 32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p).val) || imm && (Got.Range.promise n.val).isSome) = true then
        got.rewrite_out_of_reach (back_ 141#u8) off n kind (pic,imm) (v,a,p)
      else do
        let dst2 ← bald_output_apply_util.write32_at_off (back_ 141#u8) off (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p))
        ok (true,dst2)) = ok (true,t) := by
    rw [← run]
    rcases mov with rfl | rfl <;> simp only [got.relax,sub2,sub2_w,cut,Apply.sap,fallback,lift,bind_ok,bind_tc_ok,uncurry]
  split at run
  · unfold got.rewrite_out_of_reach at run
    simp only [decided _ _ _ _ _ _ _ some_,bind_ok,bind_tc_ok,uncurry] at run
    cases e : Got.Range.settle 0 kind n.val pic imm v.val (Got.Range.distance v.val a.val p.val) with
    | PcRelative =>
      simp only [e,Apply.sap,lift,bind_ok,bind_tc_ok] at run
      obtain ⟨u,w,run⟩ := took run
      cases ParseRun.same run
      refine .inl ⟨?_,by rw [wrote32 w (by omega),put]⟩
      rw [← near_]
      unfold Got.Range.settle at e
      split at e
      · cases e
      · split at e
        · next dir => have := dir.2; unfold Got.Range.Near at this; unfold Apply.Small; simp only [Nat.reduceSub]; omega
        · cases e
    | Immediate q =>
      simp only [e] at run
      obtain ⟨y,one,two⟩ := number_run run
      exact .inr ⟨q,_,y,rfl,put,one,two⟩
    | Slot =>
      simp only [e,sub2,lift,bind_ok,bind_tc_ok] at run
      obtain ⟨u,w,run⟩ := took run
      cases ParseRun.same run
  · next no =>
    obtain ⟨u,w,run⟩ := took run
    cases ParseRun.same run
    exact .inl ⟨by simpa using (by simpa using no : _ ∧ _).1,by rw [wrote32 w (by omega),put]⟩

theorem arithmetic_run {off : Std.Usize} {n : Std.U32} {kind : bald_x86_got_relax.GotUse} {pic imm : Bool} {nop : Std.U8 × Bool} {v a p : Std.I64}
    (alu : kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate) (run : got.relax s off (n,kind) (pic,imm) nop (v,a,p) = ok (true,t)) :
    ∃ q y, Got.Range.settle 0 kind n.val pic imm v.val (Got.Range.distance v.val a.val p.val) = .Immediate q ∧ bald_x86_got_relax.rewrite_immediate s off kind q = ok y ∧
      (off.val+4 ≤ y.val.length → t.val = y.val.setSlice! off.val (Apply.little 4 (IScalar.hcast .U32 v : Std.U32).val)) := by
  have some_ : kind ≠ .Slot := by rintro rfl; rcases alu with h | h <;> cases h
  rcases alu with rfl | rfl
  all_goals
    simp only [got.relax,decided _ _ _ _ _ _ _ some_,bind_ok,bind_tc_ok,uncurry] at run
    cases e : Got.Range.settle 0 _ n.val pic imm v.val (Got.Range.distance v.val a.val p.val) with
    | PcRelative => simp only [e] at run; cases ParseRun.same run
    | Immediate q =>
      simp only [e] at run
      obtain ⟨y,one,two⟩ := number_run run
      exact ⟨q,y,rfl,one,two⟩
    | Slot => simp only [e] at run; cases ParseRun.same run

/-- Arithmetic has none of the opcodes of calls. -/
theorem other_op {n m : Nat} {op : Std.U8} {p q : Option Nat} {x lld : Bool} {kind : bald_x86_got_relax.GotUse} (shape : form n p q ((old i 2).getD 0) m x lld = kind) (_ : old i 2 = some op.val)
    (alu : kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate) : old i 2 ≠ some 0xff := by
  intro ff
  rw [ff,Option.getD_some] at shape
  have no : ¬Alu 0xff := by decide
  unfold form Got.Forms.plain prefixed legacy at shape
  repeat' split at shape
  all_goals first
    | (subst shape; rcases alu with h | h <;> cases h; done)
    | (exfalso; simp_all)

/-- What the decision for a number says. -/
theorem settled {kind : bald_x86_got_relax.GotUse} {n : Nat} {pic imm : Bool} {v w : Int} {q : bald_x86_got_relax.Prefix} (h : Got.Range.settle 0 kind n pic imm v w = .Immediate q) :
    Got.Range.promise n = some q ∧ pic = false ∧ Got.Range.Constant 0 kind v := by
  unfold Got.Range.settle at h
  split at h
  · next e => cases h; split at e
              · next k => exact ⟨e,k.1,k.2.1⟩
              · cases e
  · split at h <;> cases h

/-- **Whatever Bald relaxes is right.** If it changes the instruction around a field that would use a word of the GOT, then the claim accepts the new code, and nothing else in
the section is different. -/
theorem right (site : Site s i base S d r) (fresh : Apply.Fresh s i (reach i.rtype.val)) (fine : Fine i c file S d r) (done : Apply.Relaxed s i true t)
    (filed : Filed c base t i.off.val i.rtype.val) :
    ∃ back, (back = 2 ∨ back = reach i.rtype.val) ∧ c.field base file d r (RelaxMeans.rule fit) = some (r.offset-back,back+4) ∧ Same s t i.off.val back := by
  obtain ⟨flags,kind,imm,_,chosen,prefers,run⟩ := done
  have some_ : kind ≠ .Slot := by
    rintro rfl
    simp only [got.relax,uncurry] at run
    cases ParseRun.same run
  obtain ⟨back_,start,after,e,shape⟩ := classified chosen some_
  have start' : 2 ≤ i.off.val := by rw [← site.same]; exact start
  have srcs : i.rela.r_offset.val ≤ i.src.val.length := by omega
  obtain ⟨op,atO,oldO⟩ := read_old (i := i) (k := 2) start (by decide) srcs
  have named := prefixed_form (n := i.rtype.val) (by rw [shape]; exact some_)
  have three : i.rtype.val = 42 ∨ i.rtype.val = 43 → 3 ≤ i.off.val := by
    intro k
    rw [← site.same]
    by_contra small
    rcases k with k | k
    · exact named.1 k (by unfold old back; rw [ite_eq_right small])
    · exact named.2 k (by unfold old back; rw [ite_eq_right (by omega)])
  have dist := site.distance
  -- An operand that becomes a number.
  have number : ∀ {q dst y}, Operand kind → (old i 2 ≠ some 0xff) → Got.Range.settle 0 kind i.rtype.val (Apply.pic i) imm i.symbol.val (Got.Range.distance i.symbol.val i.addend.val i.place.val) = .Immediate q →
      dst.val.length = s.val.length → (∀ k, k+2 ≠ i.off.val → dst.val[k]? = s.val[k]?) →
      (kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate → dst.val[i.off.val-2]? = s.val[i.off.val-2]?) → bald_x86_got_relax.rewrite_immediate dst i.off kind q = ok y →
      (i.off.val+4 ≤ y.val.length → t.val = y.val.setSlice! i.off.val (Apply.little 4 (IScalar.hcast .U32 i.symbol : Std.U32).val)) →
      ∃ back, (back = 2 ∨ back = reach i.rtype.val) ∧ c.field base file d r (RelaxMeans.rule fit) = some (r.offset-back,back+4) ∧ Same s t i.off.val back := by
    intro q dst y takes other choice long same opcode_ wrote is
    obtain ⟨typed,fixed,const⟩ := settled choice
    have kinds : i.rtype.val = 41 ∨ i.rtype.val = 42 ∨ i.rtype.val = 43 := by
      unfold Got.Range.promise at typed
      by_contra no
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)] at typed
      cases typed
    have low : -2^31 ≤ SystemLink.reduce .signed S := by
      rw [← site.symbol.val]
      unfold Got.Range.Constant Got.Range.Near at const
      split at const <;> first | omega | exact const.elim
    have there : if r.code = 41 then There c base t i.off.val 2 6 else There c base t i.off.val 3 7 := by
      unfold Filed at filed
      rw [site.code]
      split
      · next k => rwa [ite_eq_right (by omega)] at filed
      · next k => rwa [ite_eq_left (by omega)] at filed
    obtain ⟨one,two⟩ := operand (c := c) (base := base) (file := file) (fit := fit) site fresh chosen takes typed fine.map long same opcode_ wrote is there low (fine.low fixed)
      (.inl (fine.still fixed)) (fine.loads other)
    by_cases k : r.code = 41
    · rw [ite_eq_left k] at one two; exact ⟨2,.inl rfl,one,two⟩
    · rw [ite_eq_right k] at one two; exact ⟨3,.inr (ite_eq_left (by rw [site.code] at k; omega)).symm,one,two⟩
  have loads : kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea →
      ∃ back, (back = 2 ∨ back = reach i.rtype.val) ∧ c.field base file d r (RelaxMeans.rule fit) = some (r.offset-back,back+4) ∧ Same s t i.off.val back := by
    intro mov
    have eight : op.val = 0x8b := by rw [oldO,Option.getD_some] at shape; exact (load_form mov shape).2.1
    rcases load_run mov start' site.room (by rw [distance_is site,dist.val]) run with ⟨fits,is⟩ | ⟨q,dst,y,choice,dst_,wrote,is⟩
    · rw [dist.val] at fits
      rw [dist.word32] at is
      obtain ⟨one,two⟩ := load (c := c) (base := base) (file := file) (fit := fit) site fresh fine chosen mov fits is filed
      exact ⟨2,.inl rfl,one,two⟩
    · refine number (by rcases mov with h | h; exacts [.inl h,.inr (.inl h)]) (by rw [oldO,eight]; decide) choice (by rw [dst_,Apply.edited_length]) ?_ ?_ wrote is
      · intro k other
        rw [dst_,Apply.edited,ite_eq_right (by simp [Apply.codes]; omega)]
      · intro alu; rcases mov with rfl | rfl <;> rcases alu with h | h <;> cases h
  have immediate_ : got.immediate i flags (Apply.pic i) .RelaxCallToDirect = ok false ∧ got.immediate i flags (Apply.pic i) .RelaxJumpToDirect = ok false := ⟨rfl,rfl⟩
  cases kind with
  | Slot => exact absurd rfl some_
  | RelaxMovToLea => exact loads (.inl rfl)
  | RelaxMov32ToLea => exact loads (.inr rfl)
  | RelaxCallToDirect =>
    cases ParseRun.same (immediate_.1.symm.trans prefers)
    rw [fine.nop.1,fine.nop.2] at run
    rw [oldO,Option.getD_some] at shape
    have ff := (call_form shape).2.1
    obtain ⟨one,two⟩ := call (c := c) (base := base) (file := file) (fit := fit) site chosen run (filed.short three) (fine.calls (by rw [oldO,ff]))
    exact ⟨2,.inl rfl,one,two⟩
  | RelaxJumpToDirect =>
    cases ParseRun.same (immediate_.2.symm.trans prefers)
    rw [oldO,Option.getD_some] at shape
    have ff := (jump_form shape).2.1
    obtain ⟨one,two⟩ := jump (c := c) (base := base) (file := file) (fit := fit) site chosen run (filed.short three) (fine.calls (by rw [oldO,ff]))
    exact ⟨2,.inl rfl,one,two⟩
  | RelaxAluToImmediate =>
    obtain ⟨q,y,choice,wrote,is⟩ := arithmetic_run (.inl rfl) run
    exact number (.inr (.inr (.inl rfl))) (other_op shape oldO (.inl rfl)) choice rfl (fun _ _ => rfl) (fun _ => rfl) wrote is
  | RelaxAlu32ToImmediate =>
    obtain ⟨q,y,choice,wrote,is⟩ := arithmetic_run (.inr rfl) run
    exact number (.inr (.inr (.inr rfl))) (other_op shape oldO (.inr rfl)) choice rfl (fun _ _ => rfl) (fun _ => rfl) wrote is

/-- **So `apply` leaves a right instruction** for such a relocation, if it needs no word. -/
theorem relaxed_field (I : Bool) (kinds : i.rtype.val = 9 ∨ i.rtype.val = 41 ∨ i.rtype.val = 42 ∨ i.rtype.val = 43) (big : Apply.Roomy s) (known : ∃ target, Apply.Named i target)
    (done : Apply.Relaxed s i true t) (fresh : Apply.Fresh s i (reach i.rtype.val)) (room : i.off.val+4 ≤ s.val.length) :
    apply I s i = ok (.Ok false,t) ∧ ∀ (c : Case) (base file S : Nat) (d : Contribution) (r : Reloc) (fit : Fit), Site s i base S d r → Fine i c file S d r →
      Filed c base t i.off.val i.rtype.val → ∃ back, (back = 2 ∨ back = reach i.rtype.val) ∧ c.field base file d r (RelaxMeans.rule fit) = some (r.offset-back,back+4) ∧ Same s t i.off.val back := by
  obtain ⟨_,known⟩ := known
  refine ⟨?_,fun c base file S d r fit site fine filed => right site fresh fine done filed⟩
  have run := Apply.relaxed I s i known done
  rcases kinds with k | k | k | k
  all_goals
    have word := Apply.code k (by decide)
    have e : apply I s i = got.apply I s i .GotPcRelative := by enter word big room
    rw [e]; exact run

#print axioms load_run
#print axioms relaxed_field
end GotWritten
