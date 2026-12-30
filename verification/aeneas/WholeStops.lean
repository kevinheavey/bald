import LibraryKinds
import SectionRefuse

/-! Values that don't fit, for `Steps.program_section`: Bald refuses the record and stops the link. So a link that ends has a value that fits in each such field, and the claim accepts its
sections. Fields of 8 and 16 bits are an exception, except for `R_X86_64_PC8`: like GNU ld, Bald takes more values there than the claim. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning LinkReference.TlsLower
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8} {Ready : L → Prop}
variable {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {w : Std.U64} {rs : List bald_elf_abi.Rela} {j : Nat} {f : Form} {rule : Rule}

theorem too_far {value : Value} {x : Int} (over : (Rule.whole value 4 .signed).holds (SystemLink.reduce .signed x) = false) : ¬Apply.Small 32 (SystemLink.reduce .signed x) := by
  simp only [Rule.holds,Rule.whole,Nat.cast_one,Int.emod_one,beq_self_eq_true,Bool.and_true] at over
  exact Apply.small_not (by decide) over

/-- The codes with a shorter way in Bald's loop. -/
theorem usual (h : t.val ∉ [1,2,4,10]) : (t ≠ bald_elf_types.R_X86_64_64 ∧ t ≠ bald_elf_types.R_X86_64_PC32 ∧ t ≠ bald_elf_types.R_X86_64_PLT32) ∧ t ≠ bald_elf_types.R_X86_64_32 := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> rintro rfl <;> simp [bald_elf_types.R_X86_64_64,bald_elf_types.R_X86_64_PC32,bald_elf_types.R_X86_64_PLT32,bald_elf_types.R_X86_64_32] at h

/-! ## Ordinary fields -/

theorem Plainfield.stops (h : Plainfield look Ready S old.length r t n k w rule false) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize) (narrow : t.val ∉ [12,13,14])
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (k.val,rule.width) := by
  obtain ⟨codes,some_,_⟩ := plainly_code h.kind
  have told : Says r t n k := ⟨h.info,h.offset,some_⟩
  have static_ : t.val ∈ Apply.staticCodes := by
    have all : ∀ code, plainly code = true → code ∈ Apply.staticCodes := by
      intro code h
      unfold plainly at h
      simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact all _ h.kind
  exact field_stops (x := known S r t n k w rule) (table i is) settled.guard speaks h.is (h.symbol.goes ready settled.toWhole zero told)
    ⟨static_,⟨fun e => (narrow (by change t.val = 12 ∨ t.val = 13 ∨ t.val = 14 at e; simpa using e)).elim,fun e => by change t.val = 32 at e; rw [e] at codes; simp [Apply.plainCodes] at codes⟩⟩ (fun s _ _ => h.finds settled s) (place_of zero ..) h.fits h.room

theorem Called.stops {a : Std.U64} (h : Called look Ready S old.length r n k a false) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (k.val,4) := by
  have told : Says r 4#u32 n k := ⟨h.info,h.offset,by decide⟩
  exact field_stops (x := known S r 4#u32 n k a (.whole .branch 4 .signed)) (table i is) settled.guard speaks rfl (h.symbol.goes ready settled.toWhole zero told)
    ⟨show (4 : Nat) ∈ Apply.staticCodes by decide,⟨fun e => absurd e (show ¬((4 : Nat) = 12 ∨ (4 : Nat) = 13 ∨ (4 : Nat) = 14) by decide),fun e => absurd e (show (4 : Nat) ≠ 32 by decide)⟩⟩
    (fun s _ _ => h.finds settled s) (place_of zero ..) h.fits h.room

theorem Sent.stops {goal : Std.U64} (h : Sent look Ready S old.length r n k w goal false) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (k.val,4) := by
  have told : Says r 4#u32 n k := ⟨h.info,h.offset,by decide⟩
  exact field_stops (x := calling S r n k w goal) (table i is) settled.guard speaks rfl (h.symbol.goes ready settled zero told)
    ⟨show (4 : Nat) ∈ Apply.staticCodes by decide,⟨fun e => absurd e (show ¬((4 : Nat) = 12 ∨ (4 : Nat) = 13 ∨ (4 : Nat) = 14) by decide),fun e => absurd e (show (4 : Nat) ≠ 32 by decide)⟩⟩
    (fun s _ _ => h.finds settled s) (place_of zero ..) h.fits h.room

theorem Far.stops (h : Far look Ready S old.length r t n k w rule false) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (narrow : t.val ≠ 13)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (k.val,rule.width) := by
  have kind := h.kind
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  exact field_stops (x := known S r t n k w rule) (table i is) settled.guard speaks h.is (h.symbol.goes ready settled zero told)
    ⟨by change t.val ∈ _; rcases kind with e | e | e | e <;> rw [e] <;> decide,⟨fun e => by change t.val = 12 ∨ t.val = 13 ∨ t.val = 14 at e; omega,fun e => by change t.val = 32 at e; omega⟩⟩
    (fun s _ _ => h.finds settled s) (place_of zero ..) h.fits h.room

/-! ## Distances of words of the GOT -/

omit [ForeignCalls σ] in
/-- The distance as Bald has it, modulo 2^64. -/
theorem place_far {slot : Slot} {a : Nat} (zero : S.base = 0#usize) (over : (Rule.whole (.slotRelative slot) 4 .signed).holds (SystemLink.reduce .signed ((a : Int)+r.r_addend.val-(S.job.addr.val+k.val : Nat))) = false) :
    ¬Apply.Small 32 (SystemLink.reduce .signed ((a : Int)+(given S r t n k w).addend.val-(given S r t n k w).place.val)) := by
  have far := too_far over
  have same : (given S r t n k w).place.bv = BitVec.ofInt 64 (S.job.addr.val+k.val : Nat) := place_of zero r t n k (UScalar.hcast .I64 w) r.r_addend
  have bits : BitVec.ofInt 64 (given S r t n k w).place.val = BitVec.ofInt 64 (S.job.addr.val+k.val : Nat) := by rw [← same]; exact (Apply.Is.self _).symm
  have mod : (given S r t n k w).place.val % 2^64 = ((S.job.addr.val+k.val : Nat) : Int) % 2^64 := by
    have := congrArg BitVec.toNat bits
    simp only [BitVec.toNat_ofInt] at this
    omega
  intro small
  apply far
  have : SystemLink.reduce .signed ((a : Int)+(given S r t n k w).addend.val-(given S r t n k w).place.val) = SystemLink.reduce .signed ((a : Int)+r.r_addend.val-(S.job.addr.val+k.val : Nat)) := by
    change SystemLink.reduce .signed ((a : Int)+r.r_addend.val-(given S r t n k w).place.val) = _
    unfold SystemLink.reduce
    dsimp only
    omega
  rwa [this] at small

theorem Kept.stops {a : Nat} (h : Kept look Ready S old r t n k w a false) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (k.val-2,6) := by
  have kind := h.kind
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  have room := h.room
  obtain ⟨code,narrow⟩ := usual (t := t) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  refine apply_stops (table i is) (h.symbol.goes ready settled zero told) code narrow (by omega) fun s big size same => ?_
  obtain ⟨target,slot,named,found,at'⟩ := h.word
  have fits : (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).off.val+4 ≤ s.val.length := by rw [size]; exact room
  have same_ : apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = got.apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) .GotPcRelative := by
    rcases kind with e | e | e | e <;> have word := Apply.code (t := (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).rtype) e (by decide) <;> enter word big fits
  rw [same_]
  exact Apply.got_refused speaks named found (h.stays s size same) ((at'.add (Apply.Is.self r.r_addend)).sub (place_of zero ..)) (too_far h.fits)

/-! ## Accesses to thread-local variables -/

theorem Offset.stops (h : Offset look Ready S old r t n k w f false) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (piece k f) := by
  have told : Says r t n k := ⟨h.info,h.offset,by have := h.kind; omega⟩
  have room := h.room
  obtain ⟨code,narrow⟩ := usual (t := t) (by have := h.kind; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  refine apply_stops (table i is) (h.symbol.goes ready settled.toWhole zero told) code narrow (by omega) fun s big size same => ?_
  rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) .GotTpOffset from (thread_kind false (i := given S r t n k w) big (by rw [size]; exact room)).2.2.1 h.kind]
  obtain ⟨v,value,at'⟩ := ThreadWritten.distance (i := given S r t n k w) settled.gnu (Apply.Is.unsigned w) (Apply.Is.unsigned _)
  have far : ¬Apply.Small 32 (SystemLink.reduce .signed ((w.val : Int)-S.layout.tp_addr.val)) := fun small => Bool.false_ne_true (h.fits.mpr small)
  have start := h.start
  have form : Apply.formOf (given S r t n k w).rtype.val (given S r t n k w).src.val (given S r t n k w).rela.r_offset.val = some f := by
    rw [show (given S r t n k w).rela.r_offset.val = k.val from h.offset,show (given S r t n k w).src.val = old from src]; exact h.form
  have after : (given S r t n k w).rela.r_offset.val+4 ≤ (given S r t n k w).src.val.length := by
    rw [show (given S r t n k w).rela.r_offset.val = k.val from h.offset,show (given S r t n k w).src.val = old from src]; exact h.room
  obtain ⟨_,long⟩ := single_form (by have := h.kind; omega) h.form
  exact Apply.initial_refused speaks settled.shared h.bound value at' far h.addend h.kind form (h.fresh src (by omega) same) after (by rw [size]; exact room) start

theorem General.stops {callee : Callee} (h : General look Ready S old rs j r t n k w f callee false) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (piece k f) := by
  have told : Says r t n k := ⟨h.info,h.offset,by have := h.kind; omega⟩
  have room := h.room
  obtain ⟨code,narrow⟩ := usual (t := t) (by have := h.kind; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  refine apply_stops (table i is) (h.symbol.goes ready settled.toWhole zero told) code narrow (by omega) fun s big size same => ?_
  rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) .GeneralDynamic from (thread_kind false (i := given S r t n k w) big (by rw [size]; exact room)).1 h.kind]
  obtain ⟨v,value,at'⟩ := ThreadWritten.distance (i := given S r t n k w) settled.gnu (Apply.Is.unsigned w) (Apply.Is.unsigned _)
  have far : ¬Apply.Small 32 (SystemLink.reduce .signed ((w.val : Int)-S.layout.tp_addr.val)) := fun small => Bool.false_ne_true (h.fits.mpr small)
  have start := h.start
  obtain ⟨flat,same_⟩ := h.reads src
  have form := h.form
  rw [← same_,← flat] at form
  have inside : (given S r t n k w).rela.r_offset.val+12 ≤ (given S r t n k w).src.val.length := by rw [flat,same_]; exact h.inside
  have ends := h.ends
  exact Apply.general_refused speaks settled.shared h.bound h.wide value at' far h.exec form inside (by change k.val+f.code.length ≤ _; omega) start

theorem Descriptor.stops (h : Descriptor look Ready S old r t n k w f false) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (piece k f) := by
  have told : Says r t n k := ⟨h.info,h.offset,by have := h.kind; omega⟩
  have room := h.room
  obtain ⟨code,narrow⟩ := usual (t := t) (by have := h.kind; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  refine apply_stops (table i is) (h.symbol.goes ready settled.toWhole zero told) code narrow (by omega) fun s big size same => ?_
  rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) .Descriptor from (thread_kind false (i := given S r t n k w) big (by rw [size]; exact room)).2.2.2 h.kind]
  obtain ⟨v,value,at'⟩ := ThreadWritten.distance (i := given S r t n k w) settled.gnu (Apply.Is.unsigned w) (Apply.Is.unsigned _)
  have far : ¬Apply.Small 32 (SystemLink.reduce .signed ((w.val : Int)-S.layout.tp_addr.val)) := fun small => Bool.false_ne_true (h.fits.mpr small)
  have start := h.start
  have form : Apply.formOf (given S r t n k w).rtype.val (given S r t n k w).src.val (given S r t n k w).rela.r_offset.val = some f := by
    rw [show (given S r t n k w).rela.r_offset.val = k.val from h.offset,show (given S r t n k w).src.val = old from src]; exact h.form
  have after : (given S r t n k w).rela.r_offset.val+4 ≤ (given S r t n k w).src.val.length := by
    rw [show (given S r t n k w).rela.r_offset.val = k.val from h.offset,show (given S r t n k w).src.val = old from src]; exact h.room
  obtain ⟨_,long⟩ := single_form (by have := h.kind; omega) h.form
  exact Apply.descriptor_refused speaks settled.shared h.bound h.wide value at' far h.exec h.kind form (h.fresh src (by omega) same) after (by rw [size]; exact room) start

/-! ## Accesses that use the GOT -/

theorem GeneralLoaded.stops {callee : Callee} {a : Nat} (h : GeneralLoaded look Ready S old rs j r t n k w f callee a false) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (src : S.src.val = old)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (piece k f) := by
  have told : Says r t n k := ⟨h.info,h.offset,by have := h.kind; omega⟩
  have room := h.room
  obtain ⟨code,narrow⟩ := usual (t := t) (by have := h.kind; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  refine apply_stops (table i is) (h.symbol.goes ready settled zero told) code narrow (by omega) fun s big size same => ?_
  rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) .GeneralDynamic from (thread_kind false (i := given S r t n k w) big (by rw [size]; exact room)).1 h.kind]
  have start := h.start
  obtain ⟨flat,same_⟩ := h.reads src
  have form := h.form
  rw [← same_,← flat] at form
  have inside : (given S r t n k w).rela.r_offset.val+12 ≤ (given S r t n k w).src.val.length := by rw [flat,same_]; exact h.inside
  have ends := h.ends
  exact Apply.general_slot_refused speaks h.through h.word h.wide form inside (by change k.val+f.code.length ≤ _; omega) start fun small => Bool.false_ne_true (h.fits.mpr small)

theorem DescriptorLoaded.stops {a : Nat} (h : DescriptorLoaded look Ready S old r t n k w f a false) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (src : S.src.val = old)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (piece k f) := by
  have told : Says r t n k := ⟨h.info,h.offset,by have := h.kind; omega⟩
  have room := h.room
  obtain ⟨code,narrow⟩ := usual (t := t) (by have := h.kind; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  refine apply_stops (table i is) (h.symbol.goes ready settled zero told) code narrow (by omega) fun s big size same => ?_
  rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) .Descriptor from (thread_kind false (i := given S r t n k w) big (by rw [size]; exact room)).2.2.2 h.kind]
  have start := h.start
  have two := h.two
  exact Apply.descriptor_slot_refused speaks h.through h.word (h.scan src) (by change 2 ≤ k.val; omega) (by change k.val+4 ≤ _; omega) fun small => Bool.false_ne_true (h.fits.mpr small)

theorem Loaded.stops {a : Nat} (h : Loaded look Ready S old r t n k w a false) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (k.val-leading t.val,4+leading t.val) := by
  have kind : t.val = 22 ∨ t.val = 44 ∨ t.val = 50 := by have := h.lead; omega
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  have room := h.room
  obtain ⟨code,narrow⟩ := usual (t := t) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  refine apply_stops (table i is) (h.symbol.goes ready settled zero told) code narrow (by omega) fun s big size same => ?_
  rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) .GotTpOffset from (thread_kind false (i := given S r t n k w) big (by rw [size]; exact room)).2.2.1 kind]
  refine Apply.offset_refused speaks h.word (by
    cases shared : S.layout.shared with
    | true => exact .inl shared
    | false => exact .inr ⟨shared,h.far.resolve_right (by rw [shared]; decide)⟩) h.addend ?_
  exact place_far zero h.fits

theorem Within.stops (h : Within look Ready S old r t n k w rule false) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (k.val,rule.width) := by
  have told : Says r t n k := ⟨h.info,h.offset,by have := h.kind; omega⟩
  have rule_ := h.is
  have over := h.fits
  have kind : t.val = 21 := by
    rcases h.kind with e | e
    · rw [e] at rule_; cases rule_; simp [Rule.holds,known,Rule.whole,CoreLink.Patch.Fit.within] at over
    · exact e
  rw [kind] at rule_; cases rule_
  have room : k.val+4 ≤ old.length := h.room
  obtain ⟨code,narrow⟩ := usual (t := t) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  refine apply_stops (table i is) (h.symbol.goes ready settled zero told) code narrow (by omega) fun s big size same => ?_
  have fits : (given S r t n k w).off.val+4 ≤ s.val.length := by rw [size]; exact room
  have word := Apply.code (t := (given S r t n k w).rtype) kind (by decide)
  rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) (.Offset .Dtp32) by enter word big fits]
  obtain ⟨b,run,at'⟩ := h.base
  exact Apply.block_refused speaks (Apply.dtp_offset _ run) (((Apply.Is.unsigned w).add (Apply.Is.self r.r_addend)).sub at') (too_far over)

theorem Asks.stops {slot : Slot} {lead a : Nat} (h : Asks look Ready S old r t n k w slot lead a false) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (k.val-lead,4+lead) := by
  have kinds := h.kind
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at kinds
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  have room := h.room
  obtain ⟨code,narrow⟩ := usual (t := t) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  refine apply_stops (table i is) (h.symbol.goes ready settled zero told) code narrow (by omega) fun s big size same => ?_
  have finds := h.word s
  have ways := (thread_kind false (i := given S r t n k w) big (by rw [size]; exact room))
  rcases kinds with e | e | e | e <;> rw [e] at finds
  · rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) .GeneralDynamic from ways.1 e]
    obtain ⟨shared,exec,v,run,at'⟩ := finds
    exact Apply.index_refused speaks ⟨v,run,at'⟩ shared exec (place_far zero h.fits)
  · rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) .LocalDynamic from ways.2.1 e]
    obtain ⟨shared,o,run,small,sum⟩ := finds
    exact Apply.module_refused (g := (a : Int)) speaks shared run small (by exact_mod_cast sum) (place_far zero h.fits)
  all_goals
    rw [show apply false s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = tls.apply false s (given S r t n k w) .Descriptor from ways.2.2.2 (by first | exact .inl e | exact .inr e)]
    obtain ⟨shared,exec,v,run,at'⟩ := finds
    exact Apply.address_refused speaks ⟨v,run,at'⟩ shared exec (place_far zero h.fits)

/-! ## Both ways -/

/-- **The record has its turn, or it stops the link.** Its part of the section is the same either way. -/
def Decided (M D : Bool) (look : Lookups L) (S : Section (σ := σ)) (relas : bald_reloc_records.Relocations) (old : List Std.U8) (Ready : L → Prop) (rs : List bald_elf_abi.Rela) (j : Nat) (r : bald_elf_abi.Rela) (e : Effect) : Prop :=
  Handled M D false look S relas old Ready rs j r e ∨ loud r = true ∧ ∀ i : Std.Usize, i.val = j → ∀ l, Ready l → Stops M D false look S relas old l i e.part

variable {fitting : Bool}

theorem Plainfield.decided (h : Plainfield look Ready S old.length r t n k w rule fitting) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize) (narrow : t.val ∉ [12,13,14]) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Plainfield.effect S old (rank rs j) r t n k w rule) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,(plainly_code h.kind).2.1⟩ : Says r t n k).row.1,h.stops speaks settled zero narrow table⟩
theorem Called.decided {a : Std.U64} (h : Called look Ready S old.length r n k a fitting) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Plainfield.effect S old (rank rs j) r 4#u32 n k a (.whole .branch 4 .signed)) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by decide⟩ : Says r 4#u32 n k).row.1,h.stops speaks settled zero table⟩
theorem Kept.decided {a : Nat} (h : Kept look Ready S old r t n k w a fitting) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Kept.effect S old (rank rs j) r t n k w a) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have := h.kind; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero table⟩
theorem Offset.decided (h : Offset look Ready S old r t n k w f fitting) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Offset.effect false S old (rank rs j) r t n k w f) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero src at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have := h.kind; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero src table⟩
theorem General.decided {callee : Callee} (h : General look Ready S old rs j r t n k w f callee fitting) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (General.effect false S old (rank rs j) r t n k w f) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero src at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have := h.kind; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero src table⟩
theorem Descriptor.decided (h : Descriptor look Ready S old r t n k w f fitting) (speaks : Apply.Speaks σ) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Descriptor.effect false S old (rank rs j) r t n k w f) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero src at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have := h.kind; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero src table⟩
theorem Within.decided (h : Within look Ready S old r t n k w rule fitting) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Plainfield.effect S old (rank rs j) r t n k w rule) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have := h.kind; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero table⟩
theorem Loaded.decided {a : Nat} (h : Loaded look Ready S old r t n k w a fitting) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Loaded.effect S old (rank rs j) r t n k w a) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have := h.lead; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero table⟩
theorem GeneralLoaded.decided {callee : Callee} {a : Nat} (h : GeneralLoaded look Ready S old rs j r t n k w f callee a fitting) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (General.effect false S old (rank rs j) r t n k w f) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero src at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have := h.kind; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero src table⟩
theorem DescriptorLoaded.decided {a : Nat} (h : DescriptorLoaded look Ready S old r t n k w f a fitting) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Descriptor.effect false S old (rank rs j) r t n k w f) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero src at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have := h.kind; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero src table⟩
theorem Sent.decided {goal : Std.U64} (h : Sent look Ready S old.length r n k w goal fitting) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Sent.effect S old (rank rs j) r n k w goal) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by decide⟩ : Says r 4#u32 n k).row.1,h.stops speaks settled zero table⟩
theorem Far.decided (h : Far look Ready S old.length r t n k w rule fitting) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (narrow : t.val ≠ 13) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Plainfield.effect S old (rank rs j) r t n k w rule) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have := h.kind; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero narrow table⟩
theorem Asks.decided {slot : Slot} {lead a : Nat} (h : Asks look Ready S old r t n k w slot lead a fitting) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Asks.effect S old (rank rs j) r t n k w slot lead a) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,by have kinds := h.kind; simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at kinds; omega⟩ : Says r t n k).row.1,h.stops speaks settled zero table⟩

/-- **A whole section, whether the values fit or not**: the link stops with an error, or everything that `program_section` says is right. -/
theorem program_decided {rs : List bald_elf_abi.Rela} {effect : Nat → Effect} {first stop : Std.Usize} (start : first.val = 0) (count : stop.val = rs.length)
    (table : ∀ (i : Std.Usize) r, rs[i.val]? = some r → bald_reloc_records.Relocations.at relas i = ok r)
    (each : ∀ (j : Nat) r, rs[j]? = some r → behind rs effect j = false → Apply.Quiet S r old.length ∧ loud r = false ∨ Decided M D look S relas old Ready rs j r (effect j))
    (apart : ∀ j j' r r', rs[j]? = some r → rs[j']? = some r' → loud r = true → loud r' = true → behind rs effect j = false → behind rs effect j' = false → j ≠ j' → Apart (effect j).part (effect j').part)
    {l : L} (ready : Ready l) (s : Slice Std.U8) (big : Apply.Roomy s) (copied : s.val = old) :
    (∃ e l' u, bald_output_apply_x86_64_section.run M D false look S l s relas first stop = ok (.Err e,l',u)) ∨
    ∃ (l' : L) (u : Slice Std.U8), Ready l' ∧ bald_output_apply_x86_64_section.run M D false look S l s relas first stop = ok (.Ok false,l',u) ∧ u.val.length = old.length ∧
      (∀ j r, rs[j]? = some r → loud r = true → behind rs effect j = false → (effect j).holds u.val) ∧
      (∀ q, (∀ j r, rs[j]? = some r → loud r = true → behind rs effect j = false → Outside (effect j).part q) → u.val[q]? = old[q]?) ∧
      ∀ (c : Case) (keeps : Key → Bool) (i p : Nat), Held look Ready S rs old u.val c keeps i p → c.holds i S.job.addr.val = true := by
  have after {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (alone : behind rs effect j = false) : behind rs effect (j+1) = (loud r && (effect j).pair) := by
    unfold behind; rw [at_,alone]; simp
  rcases stops_or_turns (M := M) (D := D) (I := false) (look := look) (Ready := Ready) (old := old) (behind := behind rs effect) (span := fun j => (effect j).part) (Q := fun j r e => e = effect j ∧ Handled M D false look S relas old Ready rs j r e) count table
      (fun j r at_ alone => by
        rcases each j r at_ alone with ⟨quiet,no⟩ | h | h
        · exact .inl (.inl ⟨quiet,no,by rw [after at_ alone,no]; rfl⟩)
        · exact .inl (.inr ⟨effect j,{ loud := h.loud, record := h.record, pair := fun two => by obtain ⟨r',at',some_,_⟩ := h.next two; exact ⟨r',at',some_⟩, step := h.step, more := ⟨rfl,rfl,h⟩ },
            by rw [after at_ alone,h.loud]; rfl⟩)
        · exact .inr h) (fun j on_ => by unfold behind; rw [on_]; simp) apart first s l ready (by omega) (by rw [start]; rfl) big (by rw [copied]) (fun _ _ _ _ _ _ q _ _ => by rw [copied]) with failed | turns
  · exact .inl failed
  · refine .inr (program_section start count table (fun j r at_ alone => ?_) apart ready s big copied)
    rcases turns j r (by omega) at_ alone with ⟨quiet,no,_⟩ | ⟨e,turn,_⟩
    · exact .inl ⟨quiet,no⟩
    · obtain ⟨_,rfl,h⟩ := turn.more; exact .inr h

#print axioms Plainfield.decided
#print axioms Called.decided
#print axioms Kept.decided
#print axioms Offset.decided
#print axioms General.decided
#print axioms Descriptor.decided
#print axioms Within.decided
#print axioms Loaded.decided
#print axioms GeneralLoaded.decided
#print axioms DescriptorLoaded.decided
#print axioms Sent.decided
#print axioms Far.decided
#print axioms Asks.decided
#print axioms program_decided
end Steps
