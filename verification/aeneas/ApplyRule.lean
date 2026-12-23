import ApplyFields

/-! The dispatcher writes the reference's field for every relocation that
stays one field. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- The word names this address. -/
abbrev At (v : Std.I64) (n : Nat) : Prop := Is v n

/-- The GOT holds a slot for the symbol at the reference's address. -/
def Slotted (i : ApplyInput (σ := σ)) (n : Nat) : Prop :=
  ∃ target slot, Named i target ∧
    bald_output_apply_routing.got_addr_offset i.obj i.resolution i.layout target = ok (.Ok slot) ∧
    At (UScalar.hcast .I64 (core.num.U64.wrapping_add i.layout.got_addr slot)) n

/-- A TLS entry of the GOT is at the reference's address. -/
def Entry (i : ApplyInput (σ := σ)) (kind : tls.TlsSlot) (n : Nat) : Prop :=
  ∃ e, tls.tls_entry i kind = ok (.Ok e) ∧ At e n

/-- What the applier looks up for a relocation of this code is what the
reference knows about the symbol, and the instruction keeps its form. -/
def Finds (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (m : SystemLink.Meaning) : Nat → Prop
  | 1 => i.layout.applied_symbolic_word i.obj i.resolution i.job i.sym_idx = ok false ∧ At i.symbol m.symbol
  | 10 => i.layout.symbolic_rela_word i.obj i.resolution i.job i.sym_idx = ok false ∧ At i.symbol m.symbol
  | 11 | 12 | 13 | 14 | 15 => At i.symbol m.symbol
  | 24 => ∃ t, (if i.layout.lld then ok i.symbol else i.preemptible_ifunc_target i.symbol) = ok t ∧ At t m.symbol
  | 2 => ∃ t, basic.loader_fills i = ok false ∧ basic.branch_target i = ok t ∧ basic.threaded_jump i t = ok none ∧ At t m.symbol
  | 4 => ∃ t, basic.loader_fills i = ok false ∧ basic.branch_target i = ok t ∧ basic.threaded_jump i t = ok none ∧ At t m.branch
  | 32 => ∃ n : Std.U64, basic.size i = ok (some n) ∧ n.val = m.size ∧
      (i.layout.lld = true → SystemLink.reduce .signed (m.size + i.addend.val) < 2 ^ 31)
  | 33 => ∃ n : Std.U64, basic.size i = ok (some n) ∧ n.val = m.size
  | 26 | 29 => (∃ target, Named i target) ∧ i.layout.got_base.val = m.table
  | 25 => (∃ target, Named i target) ∧ i.layout.got_base.val = m.table ∧ At i.symbol m.symbol
  | 31 => (∃ target, Named i target) ∧ i.layout.got_base.val = m.table ∧
      ∃ t, (if (i.symbol != 0#i64) = true then i.preemptible_plt_target i.symbol else i.plt_target i.symbol) = ok t ∧ At t m.branch
  | 3 | 27 | 30 => Slotted i (m.slot .address) ∧ i.layout.got_base.val = m.table
  | 28 => Slotted i (m.slot .address)
  | 9 | 41 | 42 | 43 | 46 | 49 => Slotted i (m.slot .address) ∧ Relaxed s i false s
  | 23 | 18 => ∃ t, tls.tls_symbol i = ok t ∧ At t m.symbol ∧ At i.thread_pointer m.thread
  | 21 | 17 => ∃ b, tls.dtp_base i = ok b ∧ At b m.template ∧ At i.symbol m.symbol
  | 19 => i.layout.shared = true ∧ tls.shared_initial_exec i = ok false ∧ Entry i .Index (m.slot .general)
  | 20 => i.layout.shared = true ∧ ∃ o : Std.U64, bald_got_types.GotTable.offset_of i.layout.got .TlsLdIndex = ok (.Ok o) ∧
      i.layout.got_addr.val + o.val < 2 ^ 64 ∧ i.layout.got_addr.val + o.val = m.slot .module
  | 34 | 45 | 48 | 51 => i.layout.shared = true ∧ tls.shared_initial_exec i = ok false ∧ Entry i .Descriptor (m.slot .descriptor)
  | 22 | 44 | 47 | 50 => i.addend = (-4)#i64 ∧ Entry i .TpOff (m.slot .threadOffset) ∧
      (i.layout.shared = true ∨ i.layout.shared = false ∧ (tls.imported i = ok true ∨
        tls.imported i = ok false ∧ tls.rewrite_got_tp_offset s i = ok (false, s)))
  | _ => False

/-- Reducing a value first does not change the field. -/
theorem word_reduce (w : Nat) (small : 8 * w ≤ 64) (f : SystemLink.Fit) (x : Int) :
    CoreLink.Patch.word w (SystemLink.reduce f x) = CoreLink.Patch.word w x := by
  have same := SystemLink.reduce_exact f x
  have dvd : ((2 ^ (8 * w) : Nat) : Int) ∣ 2 ^ 64 := by exact_mod_cast Nat.pow_dvd_pow 2 small
  unfold CoreLink.Patch.word
  rw [← Int.emod_emod_of_dvd _ dvd, same, Int.emod_emod_of_dvd _ dvd]

theorem unsigned_signed {x : Int} (h : SystemLink.reduce .unsigned x < 2 ^ 63) :
    SystemLink.reduce .signed x = SystemLink.reduce .unsigned x := by
  simp only [SystemLink.reduce] at *; omega

theorem small_of {n : Nat} {x : Int} (pos : n = 8 ∨ n = 16 ∨ n = 32) (h : CoreLink.Patch.Fit.signed.within n (x + ((0 : Nat) : Int)) = true) : Small n x := by
  simp only [CoreLink.Patch.Fit.within, decide_eq_true_eq] at h
  unfold Small
  rcases pos with rfl | rfl | rfl <;> norm_num at * <;> omega

omit [ForeignCalls σ] in
theorem tp_offset (i : ApplyInput (σ := σ)) {t : Std.I64} (h : tls.tls_symbol i = ok t) :
    tls.tp_offset i = ok (core.num.I64.wrapping_sub (core.num.I64.wrapping_add t i.addend) i.thread_pointer) := by
  simp only [tls.tp_offset, h, lift, bind_ok, bind_tc_ok]

omit [ForeignCalls σ] in
theorem dtp_offset (i : ApplyInput (σ := σ)) {b : Std.I64} (h : tls.dtp_base i = ok b) :
    tls.dtp_offset i = ok (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) b) := by
  simp only [tls.dtp_offset, h, lift, bind_ok, bind_tc_ok]

/-- The bytes that the reference's rule stores at the field. -/
def stored (r : SystemLink.Rule) (m : SystemLink.Meaning) (addend : Int) (field old : Nat) : List Std.U8 :=
  little r.width (r.insert old (SystemLink.reduce r.fit (r.value.compute m addend field)))

theorem stored_whole (value : SystemLink.Value) (width : Nat) (le : 8 * width ≤ 64) (fit : SystemLink.Fit) (m : SystemLink.Meaning)
    (addend : Int) (field old : Nat) (small : old < 2 ^ (8 * width)) :
    stored (SystemLink.Rule.whole value width fit) m addend field old =
      little width (CoreLink.Patch.word width (value.compute m addend field)) := by
  unfold stored
  rw [insert_whole _ _ _ _ _ small]
  change little width (CoreLink.Patch.word width (SystemLink.reduce fit _)) = _
  rw [word_reduce _ le]; rfl

/-- The dispatcher reaches this case: the code decides, and the field fits. -/
macro "enter" word:ident big:ident room:ident : tactic => `(tactic|
  (unfold apply
   rw [fits _ _ _ _ $big (by rw [$word:ident]; rfl) (by decide) $room, $word:ident]
   simp only [bind_ok, bind_tc_ok, ite_true]))

/-- A relocation that keeps its instruction gets the reference's field, and
no other byte changes. -/
theorem written (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (m : SystemLink.Meaning) (field old : Nat) {r : SystemLink.Rule}
    (known : SystemLink.X86.rule i.rtype.val = some r) (finds : Finds s i m i.rtype.val) (place : At i.place field)
    (holds : r.holds (SystemLink.reduce r.fit (r.value.compute m i.addend.val field)) = true)
    (small : old < 2 ^ (8 * r.width)) (big : Roomy s) (room : i.off.val + r.width ≤ s.val.length) :
    Wrote (apply I s i) s i.off.val false (stored r m i.addend.val field old) := by
  have a := Is.self i.addend
  obtain ⟨n, is⟩ : ∃ n, i.rtype.val = n := ⟨_, rfl⟩
  have lt : n < 52 := by
    by_contra h
    rw [is] at finds
    unfold Finds at finds
    split at finds <;> first | exact finds | omega
  rw [is] at known finds
  have word := code is (by omega)
  have base (h : i.layout.got_base.val = m.table) : At (UScalar.hcast .I64 i.layout.got_base) m.table := by
    have := Is.unsigned i.layout.got_base; rwa [h] at this
  have sum (n : Std.U64) (h : n.val = m.size) : Is (sized (some n) i.addend) (m.size + i.addend.val) := by
    have := (Is.unsigned n).add a; rwa [h] at this
  interval_cases n <;> first
    | exact finds.elim
    | (obtain rfl := Option.some.inj known
       simp only [SystemLink.Rule.holds, SystemLink.Rule.whole, SystemLink.Value.compute, Bool.and_eq_true] at holds room small
       rw [stored_whole _ _ (by decide) _ _ _ _ _ small]
       replace holds := holds.1
       simp only [SystemLink.Value.compute])
  case «1» =>
    have e : apply I s i = basic.apply I s i .Absolute64 := by enter word big room
    rw [e]; exact abs64 I s i finds.1 (finds.2.add a) room
  case «2» =>
    have e : apply I s i = basic.apply I s i .PcRelative32 := by enter word big room
    obtain ⟨t, here, found, straight, at_⟩ := finds
    rw [e]; exact pc32 I s i here found straight ((at_.add a).sub place) (small_of (by decide) holds) room
  case «3» =>
    have e : apply I s i = got.apply I s i .Got32 := by enter word big room
    obtain ⟨⟨_, _, nm, has, at_⟩, tab⟩ := finds
    rw [e]; exact got32 I s i nm has (((at_.apart (base tab)).add a).eq (by omega)) (small_of (by decide) holds) room
  case «4» =>
    have e : apply I s i = basic.apply I s i .PcRelative32 := by enter word big room
    obtain ⟨t, here, found, straight, at_⟩ := finds
    rw [e]; exact pc32 I s i here found straight ((at_.add a).sub place) (small_of (by decide) holds) room
  case «10» =>
    have e : apply I s i = basic.apply I s i .Absolute32 := by enter word big room
    rw [e]; exact abs32 I s i finds.1 (finds.2.add a)
      (by simp only [CoreLink.Patch.Fit.within, SystemLink.reduce, decide_eq_true_eq] at holds; norm_num at holds; omega) room
  case «11» =>
    have e : apply I s i = basic.apply I s i .Signed32 := by enter word big room
    rw [e]; exact signed32 I s i (finds.add a) (small_of (by decide) holds) room
  case «12» =>
    have e : apply I s i = basic.apply I s i .Absolute16 := by enter word big room
    rw [e]; exact abs16 I s i (finds.add a)
      (by simp only [CoreLink.Patch.Fit.within, SystemLink.reduce, decide_eq_true_eq] at holds ⊢; norm_num at holds ⊢; omega) room
  case «13» =>
    have e : apply I s i = basic.apply I s i .PcRelative16 := by enter word big room
    rw [e]; exact pc16 I s i ((Is.add finds a).sub place) (small_of (by decide) holds) room
  case «14» =>
    have e : apply I s i = basic.apply I s i .Absolute8 := by enter word big room
    rw [e]; exact abs8 I s i (finds.add a)
      (by simp only [CoreLink.Patch.Fit.within, SystemLink.reduce, decide_eq_true_eq] at holds ⊢; norm_num at holds ⊢; omega) room
  case «15» =>
    have e : apply I s i = basic.apply I s i .PcRelative8 := by enter word big room
    rw [e]; exact pc8 I s i ((Is.add finds a).sub place) (small_of (by decide) holds) room
  case «17» =>
    have e : apply I s i = tls.apply I s i (.Offset .Dtp64) := by enter word big room
    obtain ⟨b, run, from_, at_⟩ := finds
    rw [e]; exact dtp64 I s i (dtp_offset i run) ((at_.add a).sub from_) room
  case «18» =>
    have e : apply I s i = tls.apply I s i (.Offset .Tp64) := by enter word big room
    obtain ⟨t, run, at_, thread⟩ := finds
    rw [e]; exact tp64 I s i (tp_offset i run) ((at_.add a).sub thread) room
  case «19» =>
    have e : apply I s i = tls.apply I s i .GeneralDynamic := by enter word big room
    obtain ⟨shared, exec, _, has, at_⟩ := finds
    rw [e]; exact tlsgd I s i shared exec has ((at_.add a).sub place) (small_of (by decide) holds) room
  case «20» =>
    have e : apply I s i = tls.apply I s i .LocalDynamic := by enter word big room
    obtain ⟨shared, o, has, below, at_⟩ := finds
    have at_ : (i.layout.got_addr.val : Int) + o.val = m.slot .module := by exact_mod_cast at_
    rw [e]; exact tlsld I s i place shared has below at_ (small_of (by decide) holds) room
  case «21» =>
    have e : apply I s i = tls.apply I s i (.Offset .Dtp32) := by enter word big room
    obtain ⟨b, run, from_, at_⟩ := finds
    rw [e]; exact dtp32 I s i (dtp_offset i run) ((at_.add a).sub from_) (small_of (by decide) holds) room
  case «23» =>
    have e : apply I s i = tls.apply I s i (.Offset .Tp32) := by enter word big room
    obtain ⟨t, run, at_, thread⟩ := finds
    rw [e]; exact tp32 I s i (tp_offset i run) ((at_.add a).sub thread) (small_of (by decide) holds) room
  case «24» =>
    have e : apply I s i = basic.apply I s i .PcRelative64 := by enter word big room
    obtain ⟨t, run, at_⟩ := finds
    rw [e]; exact pc64 I s i run ((at_.add a).sub place) room
  case «25» =>
    have e : apply I s i = got.apply I s i .GotOffset64 := by enter word big room
    obtain ⟨⟨_, nm⟩, tab, at_⟩ := finds
    rw [e]; exact gotoff64 I s i nm ((at_.add a).sub (base tab)) room
  case «26» =>
    have e : apply I s i = got.apply I s i .GotPc32 := by enter word big room
    obtain ⟨⟨_, nm⟩, tab⟩ := finds
    rw [e]; exact gotpc32 I s i nm (((base tab).add a).sub place) (small_of (by decide) holds) room
  case «29» =>
    have e : apply I s i = got.apply I s i .GotPc64 := by enter word big room
    obtain ⟨⟨_, nm⟩, tab⟩ := finds
    rw [e]; exact gotpc64 I s i nm (((base tab).add a).sub place) room
  case «28» =>
    have e : apply I s i = got.apply I s i .GotPcRelative64 := by enter word big room
    obtain ⟨_, _, nm, has, at_⟩ := finds
    rw [e]; exact gotpcrel64 I s i nm has ((at_.add a).sub place) room
  case «31» =>
    have e : apply I s i = got.apply I s i .PltOffset64 := by enter word big room
    obtain ⟨⟨_, nm⟩, tab, t, run, at_⟩ := finds
    rw [e]; exact pltoff64 I s i nm run ((at_.add a).sub (base tab)) room
  case «32» =>
    have e : apply I s i = basic.apply I s i .Size32 := by enter word big room
    obtain ⟨n, run, size, low⟩ := finds
    have top : SystemLink.reduce .unsigned ((m.size : Int) + i.addend.val) < 2 ^ 32 ∧ 0 ≤ SystemLink.reduce .unsigned ((m.size : Int) + i.addend.val) := by
      simp only [CoreLink.Patch.Fit.within, decide_eq_true_eq] at holds; norm_num at holds; omega
    have same := unsigned_signed (show SystemLink.reduce .unsigned ((m.size : Int) + i.addend.val) < 2 ^ 63 by omega)
    rw [e]; exact size32 I s i run (sum n size) low (by omega) room
  case «33» =>
    have e : apply I s i = basic.apply I s i .Size64 := by enter word big room
    obtain ⟨n, run, size⟩ := finds
    rw [e]; exact size64 I s i run (sum n size) room
  all_goals first
    | (have e : apply I s i = got.apply I s i .Got64 := by enter word big room
       obtain ⟨⟨_, _, nm, has, at_⟩, tab⟩ := finds
       rw [e]; exact got64 I s i nm has (((at_.apart (base tab)).add a).eq (by omega)) room)
    | (have e : apply I s i = got.apply I s i .GotPcRelative := by enter word big room
       obtain ⟨⟨_, _, nm, has, at_⟩, kept⟩ := finds
       rw [e]; exact gotpcrel I s i nm has kept ((at_.add a).sub place) (small_of (by decide) holds) room)
    | (have e : apply I s i = tls.apply I s i .GotTpOffset := by enter word big room
       obtain ⟨back, ⟨_, has, at_⟩, kept⟩ := finds
       rw [e]; exact gottpoff I s i back kept has ((at_.add a).sub place) (small_of (by decide) holds) room)
    | (have e : apply I s i = tls.apply I s i .Descriptor := by enter word big room
       obtain ⟨shared, exec, _, has, at_⟩ := finds
       rw [e]; exact tlsdesc I s i shared exec has ((at_.add a).sub place) (small_of (by decide) holds) room)

#print axioms written

end Apply
