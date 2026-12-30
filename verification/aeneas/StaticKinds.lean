import SectionStatic
import SectionRecords
import SectionSlots
import SectionThreads
import ApplyImage

/-! The relocations of a static program for `Steps.static_section`: plain fields, uses of the GOT that Bald makes direct, and loads of an offset from the thread pointer that become numbers. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8} {l : L}
variable {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {w : Std.U64} {rs : List bald_elf_abi.Rela} {j : Nat}

omit [ForeignCalls σ] in
theorem Valued.of_plain (h : Apply.Plainly look l S n w) : Valued look l S n w := by
  obtain ⟨f,flag,free⟩ := h.flag
  refine ⟨h.value,⟨f,flag,Apply.ordinary free ?_,Apply.ordinary free ?_⟩,h.own,h.nonzero⟩ <;>
    simp [SPECIAL,bald_input_types.symbol_flags.MERGE,bald_input_types.symbol_flags.DISCARDED,bald_input_types.symbol_flags.TLS,bald_input_types.symbol_flags.DEFERRED,
      bald_input_types.symbol_flags.UNBOUND_IMPORT,bald_input_types.symbol_flags.RECOVER_DISCARDED]

/-- What `r` told: a relocation of type `t` for the symbol `n` at offset `k`. -/
structure Says (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  some_ : t.val ≠ 0

theorem Says.row (h : Says r t n k) : loud r = true ∧ (row r).code = t.val ∧ (row r).symbol = n.val ∧ (row r).offset = k.val ∧ (row r).addend = r.r_addend.val := by
  have small : t.val < 2^32 := t.hBounds
  have type : r.r_info.val % 2^32 = t.val := by rw [h.info]; omega
  have symbol : r.r_info.val / 2^32 = n.val := by rw [h.info]; omega
  refine ⟨?_,type,symbol,h.offset,rfl⟩
  unfold loud
  rw [type]
  exact bne_iff_ne.mpr h.some_

/-- No relocation of these types sets where offsets in the block count from. -/
theorem Says.quiet (h : Says r t n k) (other : [20,34,45].contains t.val = false) (c : Case) (file : Nat) : SectionMeans.anchors c file (Steps.row r) = false := by
  unfold SectionMeans.anchors
  rw [h.row.2.1]
  simp only [List.contains_eq_mem,List.mem_cons,List.not_mem_nil,or_false,decide_eq_false_iff_not,not_or] at other
  simp [other.1,other.2.1,other.2.2]

/-- The operands that the loop has for such a record. -/
theorem Valued.goes (h : Valued look l S n w) (settled : Apply.Settled S) (zero : S.base = 0#usize) (told : Says r t n k) : Apply.Plain M look l S r t n k (UScalar.hcast .I64 w) r.r_addend := by
  obtain ⟨f,flag,merge,deferred⟩ := h.flag
  exact Apply.settled_plain M settled (record_of zero told.info told.offset) (by rintro rfl; exact told.some_ (by simp [bald_elf_types.R_X86_64_NONE])) h.value h.nonzero h.own flag merge deferred

/-! ## Plain fields -/

/-- The meaning of a symbol at `w` in a program without a dynamic section. -/
def static (S : Section (σ := σ)) (w : Nat) : SystemLink.Meaning := ⟨w,w,0,fun _ => 0,0,0,S.layout.tp_addr.val,0⟩

/-- What the loop knows about such a record: its operands, the address of its field, and its rule. -/
def known (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) : Apply.Known :=
  ⟨r,t,n,k,UScalar.hcast .I64 w,r.r_addend,static S w.val,S.job.addr.val+k.val,rule⟩

/-- The relocations for fields that need no slot: addresses, which no loader changes in such a program, and distances. -/
def plainly (code : Nat) : Bool := [1,2,4,10,11,12,13,14,15,23,24].contains code

theorem plainly_code {code : Nat} (h : plainly code = true) : code ∈ Apply.plainCodes ∧ code ≠ 0 ∧ [20,34,45].contains code = false ∧
    ∃ rule, X86.rule code = some rule ∧ 0 < rule.width ∧ (code = 23 ∧ rule = .whole .threadOffset 4 .signed ∨ Case.threadCode code = false ∧
      (FieldPlaces.direct rule true = true ∨ rule = .whole .address 8 .wrap) ∧ rule.value ≠ .slotRelative .address ∧ rule.value ≠ .fromTable ∧ rule.value ≠ .branchFromTable) := by
  unfold plainly at h
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide,by decide,by decide,_,rfl,by decide,by decide⟩

/-- Record `r` is a plain field for the symbol `n`, whose address `w` the table has, and the value fits. -/
structure Plainfield (look : Lookups L) (l : L) (S : Section (σ := σ)) (size : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  kind : plainly t.val = true
  is : X86.rule t.val = some rule
  room : k.val+rule.width ≤ size
  symbol : Valued look l S n w
  fits : rule.holds (known S r t n k w rule).field.value = true

/-- Its effect: the field has the value. -/
def Plainfield.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) : Effect :=
  ⟨m,false,(k.val,rule.width),Field (known S r t n k w rule) 0 old⟩

variable {rule : Rule}

/-- **Bald writes the field, and the claim accepts it.** -/
theorem Plainfield.handled (h : Plainfield look l S old.length r t n k w rule) (settled : Apply.Settled S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) :
    Handled M D I look S relas old l rs j r (Plainfield.effect S old (rank rs j) r t n k w rule) := by
  obtain ⟨codes,some_,other,rule',is,wide,cases_⟩ := plainly_code h.kind
  obtain rfl : rule' = rule := Option.some.inj (is.symm.trans h.is)
  have told : Says r t n k := ⟨h.info,h.offset,some_⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have place := place_of zero r t n k (UScalar.hcast .I64 w) r.r_addend
  refine { loud := loud_, record := rfl, pair := rfl, step := fun i i' is next => ?_, quiet := told.quiet other, right := ?_ }
  · have plain : Apply.Plain M look l S r t n k _ _ := h.symbol.goes settled zero told
    have fixed : Apply.Fixed (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) :=
      ⟨settled.shared,settled.pie,settled.gnu,settled.unapplied,settled.preempted,settled.routes,plain.nonzero,Apply.named_symbol r t n k _ _⟩
    exact word_step (x := known S r t n k w rule') 0 (table i is) settled.guard h.is (.plain plain)
      (fun s _ _ => Apply.fixed_finds s _ (static S w.val) fixed (Apply.Is.unsigned w) rfl (Apply.Is.unsigned _) codes) place h.fits (by omega) (Nat.zero_le _) h.room
  intro c i p u start keeps held (field : Field (known S r t n k w rule') 0 old u) row_
  have near := held.near
  have still := held.still h.room
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have here : FieldPlaces.Here c (c.link.key c.program.atoms[i]!.file (c.data i).relocs[rank rs j]!.symbol) w.val := by
    rw [show (c.data i).relocs[rank rs j]! = row r from row_,symbol]; exact held.here n w h.symbol ⟨r,mem,loud_,symbol⟩
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  rcases cases_ with ⟨e,rfl⟩ | ⟨plain,direct,no,table',table''⟩
  · obtain ⟨template,pointer,inside⟩ := held.thread r mem (by rw [code,e]; rfl)
    refine distance_right (x := known S r t n k w _) (lead := 0) ⟨field,h.is,Nat.zero_le _,h.room,by rw [there]; exact code,by rw [there]; exact addend,by rw [there]; exact offset,rfl,held.size,held.data,near,held.bytes,h.fits,still⟩
      w.hBounds (.inl ⟨e,held.alone,pointer⟩) (.inr ⟨by rw [there]; exact inside,template,here.stands _ _⟩) _
  refine word_right (x := known S r t n k w rule') (lead := 0) field h.is plain (Nat.zero_le _) h.room (by rw [there]; exact code) (by rw [there]; exact addend) (by rw [there]; exact offset)
    rfl h.fits held.data (fun e => absurd e no) (fun _ => ?_) near held.bytes (.inr still) _
  rcases direct with direct | rfl
  · refine FieldPlaces.meant (S := w.val) here (by rw [held.program]; exact direct) w.hBounds rfl rfl fun e => ?_
    rcases e with e | e
    · exact absurd e table'
    · exact absurd e table''
  · -- The word has the address, and nobody changes it.
    have number := field.number h.is near held.bytes h.room
    change c.points (S.job.addr.val+(c.data i).relocs[rank rs j]!.offset) _ (c.data i).relocs[rank rs j]!.addend = true
    have offset' : (c.data i).relocs[rank rs j]!.offset = k.val := by rw [there]; exact offset
    have addend' : (c.data i).relocs[rank rs j]!.addend = r.r_addend.val := by rw [there]; exact addend
    rw [addend',offset']
    refine FieldPlaces.points here w.hBounds (.inl ⟨GotWords.word_stays held.machine ⟨held.free h.room (by decide),number.trans (congrArg some ?_),still⟩,still,held.program⟩)
    change ((((w.val : Int)+r.r_addend.val) % 2^64).toNat) = _
    rfl

/-! ## Uses of the GOT that do without it -/

/-- Record `r` uses the word of the GOT for `n`, and Bald changes the instruction (`done`), as it is in the input. The rest is about rare instructions and options: see `GotWritten.Fine`. -/
structure Direct (look : Lookups L) (l : L) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  kind : t.val = 9 ∨ t.val = 41 ∨ t.val = 42 ∨ t.val = 43
  start : GotWritten.reach t.val ≤ k.val
  room : k.val+4 ≤ old.length
  symbol : Valued look l S n w
  /-- The instruction is one that Bald changes. -/
  done : ∃ t₀, Apply.Relaxed S.src (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) true t₀
  nop : S.layout.x86_call_nop.byte = 103#u8 ∧ S.layout.x86_call_nop.suffix = false
  map : ∀ b, t.val = 43 → (old[k.val-3]?).map (·.val) = some b → b < 128
  /-- A load for a relocation of the old kind has 64 bits and isn't the end of a store. -/
  legacy : t.val = 9 → (old[k.val-2]?).map (·.val) = some 0x8b → (∃ b, (old[k.val-3]?).map (·.val) = some b ∧ b/8 = 9) ∧ 3 ≤ k.val ∧
    ¬((old[k.val-6]?).map (·.val) = some 0x62 ∧ (old[k.val-5]?).map (·.val % 16) = some 2 ∧ (old[k.val-4]?).map (·.val % 128) = some 0x7d)
  /-- The program is in the lowest 2 GiB. -/
  low : SystemLink.reduce .signed w.val < 2^31

/-- Its effect: what Bald makes of the instruction. -/
def Direct.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : Effect :=
  ⟨m,false,got_part t k,Left (fun u => ∃ s : Slice Std.U8, s.val.length = old.length ∧ Same (got_part t k) s.val old ∧
    Apply.Relaxed s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) true u) old (got_part t k)⟩

/-- **Bald makes the use direct, and the claim accepts it.** -/
theorem Direct.handled (h : Direct look l S old r t n k w) (settled : Apply.Settled S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old l rs j r (Direct.effect S old (rank rs j) r t n k w) := by
  have told : Says r t n k := ⟨h.info,h.offset,by rcases h.kind with e | e | e | e <;> omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have two := GotWritten.reach_two t.val
  have start := h.start
  have room := h.room
  have was {q b : Nat} (le : q ≤ k.val) : GotWritten.old (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) q = some b ↔ (old[k.val-q]?).map (·.val) = some b := by
    unfold GotWritten.old Got.Forms.back
    rw [show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).rela.r_offset.val = k.val from h.offset,ite_eq_left le,show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).src.val = old from src]
  obtain ⟨t₀,done⟩ := h.done
  refine { loud := loud_, record := rfl, pair := rfl, step := fun i i' is next => ?_, quiet := told.quiet (by rcases h.kind with e | e | e | e <;> rw [e] <;> rfl), right := ?_ }
  · refine got_step (table i is) (h.symbol.goes settled zero told).goes h.kind (Apply.named_symbol ..) (by omega) h.offset start room (fun q _ => by rw [src]) (fun b e some_ => ?_) (by rw [src]; exact room) done
    have : 3 ≤ k.val := by unfold GotWritten.reach at start; rw [ite_eq_left (.inr e)] at start; exact start
    exact h.map b e ((was this).mp some_)
  intro c i p u start_ keeps held holds row_
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have here := held.here n w h.symbol ⟨r,mem,loud_,symbol⟩
  have pic : Apply.pic (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = false := by
    unfold Apply.pic
    rw [show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).layout = S.layout from rfl,settled.pie,settled.shared]; rfl
  refine got_right (Sym := w.val) h.kind h.offset start room (fun q _ => by rw [src]) holds (fun s size => ?_) ?_ held.near held.bytes
    (held.fixed (by unfold got_part; dsimp only; omega) (Nat.succ_pos _) ⟨r,mem,by rw [code]; rcases h.kind with e | e | e | e <;> rw [e] <;> rfl⟩) _
  · refine { code := by rw [there]; exact code, addend := by rw [there]; exact addend, offset := by rw [there]; exact offset, same := h.offset, small := w.hBounds, room := by rw [size]; exact room
             place := by rw [there,offset]; exact place_of zero .., symbol := Apply.Is.unsigned w, data := fun q _ le v is => ?_ }
    rw [there,offset] at le ⊢
    have := (was le).mp is
    rw [List.getElem?_eq_getElem (by omega),Option.map_some] at this
    rw [held.data _ (by omega)]
    exact Option.some.inj this
  · rw [there]
    refine { still := fun _ => held.program, moves := fun e => (Bool.false_ne_true (pic.symm.trans e)).elim, loads := fun _ => by rw [symbol]; exact here.stands _ _, calls := fun _ => by rw [symbol]; exact here.reached _
             nop := h.nop, map := fun b e some_ => ?_, legacy := fun e some_ => ?_, low := fun _ => h.low }
    · have : 3 ≤ k.val := by unfold GotWritten.reach at start; rw [ite_eq_left (.inr e)] at start; exact start
      exact h.map b e ((was this).mp some_)
    · obtain ⟨⟨b,is,nine⟩,far,no⟩ := h.legacy e ((was (by omega)).mp some_)
      refine ⟨⟨b,(was far).mpr is,nine⟩,fun store => no ?_⟩
      unfold GotChanged.Store at store
      rw [offset] at store
      obtain ⟨a,b,c'⟩ := store
      rw [held.data _ (by omega)] at a b c'
      refine ⟨?_,?_,?_⟩ <;> rw [List.getElem?_eq_getElem (by omega),Option.map_some] <;> exact congrArg some ‹_›

/-! ## Loads of an offset from the thread pointer -/

/-- Record `r` is for a load of the offset of `n`, which Bald replaces by the form `f` with the offset in it. -/
structure Offset (look : Lookups L) (l : L) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : LinkReference.TlsLower.Form) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  kind : t.val = 22 ∨ t.val = 44 ∨ t.val = 50
  addend : r.r_addend = (-4)#i64
  form : Apply.formOf t.val old k.val = some f
  start : f.back ≤ k.val
  /-- It isn't the last instruction of the section. -/
  more : k.val+4 < old.length
  symbol : Valued look l S n w
  wide : S.obj.elf32 = false
  /-- No library has the symbol. -/
  bound : tls.imported (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = ok false
  fits : Apply.Small 32 (SystemLink.reduce .signed ((w.val : Int)-S.layout.tp_addr.val))

/-- Its effect: the instruction is replaced. -/
def Offset.effect (I : Bool) (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : LinkReference.TlsLower.Form) : Effect :=
  ⟨m,false,(k.val-f.back,f.code.length),Left (Ran I (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) .GotTpOffset false old (k.val-f.back,f.code.length)) old (k.val-f.back,f.code.length)⟩

theorem offset_form {code q : Nat} {f : LinkReference.TlsLower.Form} (kind : code = 22 ∨ code = 44 ∨ code = 50) (form : Apply.formOf code old q = some f) : ThreadWritten.Sound f ∧ f.code.length = f.back+4 := by
  rcases kind with rfl | rfl | rfl
  · obtain ⟨v,w,one⟩ := ThreadWritten.initial_single form
    exact ⟨one.sound,by rw [one.long,one.back]⟩
  · have one := ThreadWritten.apx_single (by decide) form
    exact ⟨one.sound,by rw [one.long,one.back]⟩
  · obtain ⟨w,one⟩ := ThreadWritten.evex_single form
    exact ⟨one.sound,by rw [one.long,one.back]⟩

/-- **Bald puts the offset into the instruction, and the claim accepts it.** -/
theorem Offset.handled {f : LinkReference.TlsLower.Form} (h : Offset look l S old r t n k w f) (settled : Apply.Settled S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old l rs j r (Offset.effect I S old (rank rs j) r t n k w f) := by
  have told : Says r t n k := ⟨h.info,h.offset,by rcases h.kind with e | e | e <;> omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  obtain ⟨sound,long⟩ := offset_form h.kind h.form
  have start := h.start
  have room : k.val+4 ≤ old.length := Nat.le_of_lt h.more
  have fresh {s : Slice Std.U8} (same : Same (k.val-f.back,f.code.length) s.val old) : Apply.Fresh s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) f.back :=
    fresh_of (i := Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) same (by omega) fun q _ => by
      rw [show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).rela.r_offset.val = k.val from h.offset,show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).src.val = old from src]; rfl
  have local_ (s : Slice Std.U8) : Apply.Local s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) ((w.val : Int)-S.layout.tp_addr.val) :=
    ⟨settled.shared,h.bound,h.wide,ThreadWritten.distance settled.gnu (Apply.Is.unsigned w) (Apply.Is.unsigned _),h.fits⟩
  have form : Apply.formOf (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).rtype.val (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).src.val
      (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).rela.r_offset.val = some f := by
    rw [show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).rela.r_offset.val = k.val from h.offset,show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).src.val = old from src]; exact h.form
  have after : (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).rela.r_offset.val+4 ≤ (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).src.val.length := by
    rw [show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).rela.r_offset.val = k.val from h.offset,show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).src.val = old from src]; exact room
  refine { loud := loud_, record := rfl, pair := rfl, step := fun i i' is next => ?_, quiet := told.quiet (by rcases h.kind with e | e | e <;> rw [e] <;> rfl), right := ?_ }
  · refine thread_step (table i is) (h.symbol.goes settled zero told).goes (by rcases h.kind with e | e | e <;> simp [e]) (by simpa [is] using next) (by dsimp only; omega) (by omega)
      (fun s big size => (thread_kind I (i := Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) big (by rw [size]; exact room)).2.2.1 h.kind) fun s _ size same => ?_
    obtain ⟨u,run,is⟩ := Apply.initial_exec I s _ (local_ s) h.addend h.kind form (fresh same) after (by change k.val+4 ≤ s.val.length; omega) start
    exact ⟨u,run,by rw [is,replaced_length],fun q out => by rw [is]; exact replaced_rest (off := k.val) sound out⟩
  intro c i p u start_ keeps held holds row_
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  obtain ⟨template,pointer,inside⟩ := held.thread r mem (by rw [code]; rcases h.kind with e | e | e <;> rw [e] <;> rfl)
  have here := held.here n w h.symbol ⟨r,mem,loud_,symbol⟩
  refine thread_changed holds (by dsimp only; omega) held.near held.bytes
    (held.fixed (by dsimp only; omega) (by dsimp only; omega) ⟨r,mem,by rw [code]; rcases h.kind with e | e | e <;> rw [e] <;> rfl⟩)
    (by rw [there,code]; rcases h.kind with e | e | e <;> rw [e] <;> rfl) (by rw [there,offset]; exact Nat.sub_le _ _) (fun s v _ size same run filed => ?_) _
  rw [there]
  have filed : SystemLink.Stages.Code c (S.job.addr.val+k.val-f.back) (((v.val.drop (k.val-f.back)).take f.code.length).map (·.val)) := by rw [Nat.add_sub_assoc start]; exact filed
  have site : ThreadWritten.Site s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) S.job.addr.val (c.data i) (row r) :=
    { code := code, addend := addend, offset := offset, same := h.offset, size := by rw [held.size]; exact congrArg List.length src.symm
      data := fun q lt => by
        have lt' : q < old.length := by rw [← src]; exact lt
        rw [held.data q lt']
        congr 1
        exact (List.getElem_of_eq src lt).symm
      place := by rw [offset]; exact place_of zero .., room := by rw [size]; exact room }
  obtain ⟨t',run',_,good⟩ := ThreadWritten.initial_right (I := I) site (local_ s) h.addend h.kind form (fresh same) after start
  cases ParseRun.same (run.symm.trans run')
  have next := h.more
  have more : (c.near (S.job.addr.val+k.val-f.back+f.code.length) 0).isSome = true := by
    have := Relr.Mapping.mapRange_subrange c.file.read.layout held.near (k.val-f.back+f.code.length) 0 (by have := held.same; omega) (by have := held.same; omega)
    rw [show S.job.addr.val+k.val-f.back+f.code.length = S.job.addr.val+(k.val-f.back+f.code.length) by omega]
    unfold Case.near View.offset
    exact (congrArg Option.isSome this).trans rfl
  have owns : c.owns (c.link.key c.program.atoms[i]!.file (row r).symbol) ((c.block.2 : Int)+SystemLink.reduce .signed ((w.val : Int)-S.layout.tp_addr.val)) 0 = true := by
    rw [symbol] at inside ⊢
    refine owned (S := w.val) (.inr ⟨inside,template,here.stands _ _⟩) w.hBounds ?_
    rw [← pointer]
    unfold SystemLink.reduce
    push_cast
    omega
  obtain ⟨a,access,ok_,change,joined,plain⟩ := good c c.program.atoms[i]!.file _ start_ ⟨filed,more⟩ held.alone owns
  exact ⟨a,access,ok_,by rw [change,offset],joined,.inl plain⟩

#print axioms Plainfield.handled
#print axioms Direct.handled
#print axioms Offset.handled
end Steps
