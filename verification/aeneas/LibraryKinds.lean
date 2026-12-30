import WholeThreads

/-! The relocations that a shared library adds for `Steps.program_section`: calls and distances where the loader can put another symbol, and accesses to thread-local variables that ask the
loader for the variable's place. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8} {Ready : L → Prop}
variable {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {w : Std.U64} {rs : List bald_elf_abi.Rela} {j : Nat}

/-- Only branches on other machines and jumps that skip another go elsewhere. -/
theorem straight {i : ApplyInput (σ := σ)} (routes : i.branch_routes = none) (a : Std.I64) : basic.threaded_jump i a = ok none := by
  simp only [basic.threaded_jump,routes,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok,ite_self]

/-! ## Symbols that nobody replaces -/

/-- No other file can replace the symbol: the output has no such symbols, it is a local one, or it isn't among those that others can replace. -/
def Stays (i : ApplyInput (σ := σ)) : Prop :=
  i.shared_dyn = none ∨ i.global = ok none ∨ ∃ d g, i.shared_dyn = some d ∧ i.global = ok (some g) ∧ bald_layout_types.GlobalSet.contains d.preemptible g = ok false

theorem Stays.call {i : ApplyInput (σ := σ)} (h : Stays i) (v : Std.I64) : i.preemptible_plt_target v = ok v := by
  unfold ApplyInput.preemptible_plt_target
  rcases h with e | e | ⟨d,g,e,e',no⟩
  · rw [e]
  · cases i.shared_dyn <;> simp only [e,bind_ok,bind_tc_ok]
  · simp only [e,e',no,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

theorem Stays.address {i : ApplyInput (σ := σ)} (h : Stays i) (v : Std.I64) : i.preemptible_ifunc_target v = ok v := by
  unfold ApplyInput.preemptible_ifunc_target
  rcases h with e | e | ⟨d,g,e,e',no⟩
  · rw [e]
  · cases i.shared_dyn <;> simp only [e,bind_ok,bind_tc_ok]
  · simp only [e,e',no,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

/-- Symbol `n` is the file's own, and the loader fills no distance to it. -/
structure Own (S : Section (σ := σ)) (n : Std.U32) : Prop where
  stays : ∀ r t k v b, Stays (Apply.input S r t n k v b)
  unfilled : ∀ r k v b, basic.loader_fills (Apply.input S r 2#u32 n k v b) = ok false

/-- `nameless` says that Bald leaves no word for the symbol to the loader by its name, as `symbolic_none` of `WordKinds` proves for a local one. -/
theorem own_symbol (stays : ∀ r t k v b, Stays (Apply.input S r t n k v b)) (header : S.job.section.section.val < S.obj.sections.val.length)
    (nameless : ∀ d, S.layout.dynamic = some d → bald_reloc.symbolic_word_gidx S.obj S.resolution (d.preemptible,S.layout.global_flags) (UScalar.cast .Usize S.job.section.section) ⟨S.job.section.file,n⟩ true = ok none) : Own S n where
  stays := stays
  unfilled r k v b := by
    have small : (UScalar.cast .Usize n : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX := by
      have := n.hBounds
      rw [UScalar.le_equiv,Apply.number,Apply.number]
      simp [core.num.U32.MAX,U32.max,U32.rMax] at this ⊢; omega
    have back : (UScalar.cast .U32 (UScalar.cast .Usize n : Std.Usize) : Std.U32) = n := by
      apply (UScalar.eq_equiv _ _).mpr
      rw [UScalar.cast_val_eq,Apply.number]; exact Nat.mod_eq_of_lt n.hBounds
    have symbol : bald_input_types.SymbolId.from_usize_unchecked (UScalar.cast .Usize n) = ok n := by
      simp only [bald_input_types.SymbolId.from_usize_unchecked,lift,massert,small,back,bind_ok,bind_tc_ok,ite_true]
    have read : Slice.index_usize S.obj.sections (UScalar.cast .Usize S.job.section.section) = ok (S.obj.sections.val[S.job.section.section.val]'header) := by
      simp [Slice.index_usize,Apply.number,List.getElem?_eq_getElem header]
    have alloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rfl
    have word : S.layout.symbolic_rela_word S.obj S.resolution S.job (UScalar.cast .Usize n) = ok false := by
      simp only [bald_output_apply_types.RelocationLayout.symbolic_rela_word,bald_input_types.InputSectionId.impl.section,bald_input_types.InputSectionId.impl.file,bald_input_types.SectionId.index,
        bald_input_types.InputSymbolId.new,symbol,read,alloc,lift,bind_ok,bind_tc_ok]
      have asked : (do
          let o ← core.option.Option.as_ref S.layout.dynamic
          core.option.Option.is_some_and bald_output_apply_types.RelocationLayout.symbolic_rela_word.closure.Insts.CoreOpsFunctionFnOnceTupleShared6DynamicLayoutBool
            o (S.obj,S.resolution,S.layout.global_flags,(UScalar.cast .Usize S.job.section.section : Std.Usize),(⟨S.job.section.file,n⟩ : bald_input_types.InputSymbolId))) = ok false := by
        cases loader : S.layout.dynamic with
        | none => simp [core.option.Option.as_ref,core.option.Option.is_some_and]
        | some d =>
          simp only [core.option.Option.as_ref,core.option.Option.is_some_and,bind_ok,bind_tc_ok]
          change (do
            let o ← bald_reloc.symbolic_word_gidx S.obj S.resolution (d.preemptible,S.layout.global_flags) (UScalar.cast .Usize S.job.section.section) ⟨S.job.section.file,n⟩ true
            ok (core.option.Option.is_some o)) = ok false
          rw [nameless d loader]; simp [core.option.Option.is_some]
      rw [asked]; simp only [ite_self]
    simp only [basic.loader_fills,Apply.input,word,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_self]

theorem value_some {w : Std.U64} (some_ : w ≠ 0#u64) : (UScalar.hcast .I64 w : Std.I64) ≠ 0#i64 := by
  intro e
  apply some_
  have e : w.bv.setWidth 64 = 0#64 := congrArg IScalar.bv e
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using e)

/-- A field for such a symbol has its address, and no entry of the PLT. -/
theorem Own.target (h : Own S n) (some_ : w ≠ 0#u64 ∨ t = 2#u32) {b : Std.I64} : basic.branch_target (Apply.input S r t n k (UScalar.hcast .I64 w) b) = ok (UScalar.hcast .I64 w) := by
  have call := (h.stays r t k (UScalar.hcast .I64 w) b).call (UScalar.hcast .I64 w)
  rcases some_ with some_ | rfl
  · have nonzero : ((Apply.input S r t n k (UScalar.hcast .I64 w) b).symbol != 0#i64) = true := by simpa [Apply.input] using value_some some_
    simp only [basic.branch_target,nonzero,ite_true]
    exact call
  · have other : ((Apply.input S r 2#u32 n k (UScalar.hcast .I64 w) b).rtype != bald_elf_types.R_X86_64_PLT32) = true := by simp [Apply.input,bald_elf_types.R_X86_64_PLT32]
    simp only [basic.branch_target,other,ite_true,ite_self]
    exact call

/-- **A local symbol is the file's own.** -/
theorem own_local (inside : n.val < S.obj.first_global.val) (header : S.job.section.section.val < S.obj.sections.val.length)
    (nameless : ∀ d, S.layout.dynamic = some d → bald_reloc.symbolic_word_gidx S.obj S.resolution (d.preemptible,S.layout.global_flags) (UScalar.cast .Usize S.job.section.section) ⟨S.job.section.file,n⟩ true = ok none) : Own S n := by
  refine own_symbol (fun r t k v b => ?_) header nameless
  refine .inr (.inl ?_)
  have below : Usize.checked_sub (UScalar.cast .Usize n) S.obj.first_global = none := by
    have same := Apply.number n
    have := core.num.checked_sub_UScalar_bv_spec (UScalar.cast .Usize n : Std.Usize) S.obj.first_global
    cases e : Usize.checked_sub (UScalar.cast .Usize n) S.obj.first_global with
    | none => rfl
    | some x => unfold Usize.checked_sub at e; rw [e] at this; omega
  simp only [ApplyInput.global,Apply.input,below,lift,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]

/-- What `apply` finds for a distance to such a symbol, also in a library. -/
theorem Own.finds (h : Own S n) (settled : Apply.Whole S) (kind : t.val = 2 ∨ t.val = 13 ∨ t.val = 15 ∨ t.val = 24) {b : Std.I64} (s : Slice Std.U8) :
    Apply.Finds s (Apply.input S r t n k (UScalar.hcast .I64 w) b) (static S w.val) t.val := by
  have at' : Apply.At (UScalar.hcast .I64 w) (static S w.val).symbol := Apply.Is.unsigned w
  rcases kind with e | e | e | e
  · obtain rfl : t = 2#u32 := UScalar.eq_of_val_eq e
    exact ⟨_,h.unfilled ..,h.target (.inr rfl),straight settled.routes _,at'⟩
  all_goals rw [e]
  · exact at'
  · exact at'
  · exact ⟨_,by rw [show (Apply.input S r t n k (UScalar.hcast .I64 w) b).layout.lld = false from settled.gnu]; exact (h.stays ..).address _,at'⟩

/-! ## Calls -/

/-- What the loop knows about a call that goes to `goal`. -/
def calling (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (n : Std.U32) (k : Std.Usize) (w goal : Std.U64) : Apply.Known :=
  {known S r 4#u32 n k w (.whole .branch 4 .signed) with meaning := {static S w.val with branch := goal.val}}

/-- A call in a library goes to `goal`: the function itself, or its entry of the PLT if another file can take its place. -/
structure Sent (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (size : Nat) (r : bald_elf_abi.Rela) (n : Std.U32) (k : Std.Usize) (w goal : Std.U64) (fitting : Bool) : Prop where
  info : r.r_info.val = 2^32*n.val+4
  offset : r.r_offset.val = k.val
  room : k.val+4 ≤ size
  library : S.layout.shared = true
  symbol : Operand look Ready S n 4#u32 w
  target : basic.branch_target (given S r 4#u32 n k w) = ok (UScalar.hcast .I64 goal)
  fits : (calling S r n k w goal).rule.holds (calling S r n k w goal).field.value = fitting

def Sent.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (n : Std.U32) (k : Std.Usize) (w goal : Std.U64) : Effect :=
  ⟨m,false,(k.val,4),Field (calling S r n k w goal) 0 old⟩

/-- What `apply` finds for the record. -/
theorem Sent.finds {fitting : Bool} {size : Nat} {goal : Std.U64} (h : Sent look Ready S size r n k w goal fitting) (settled : Apply.Whole S) (s : Slice Std.U8) :
    Apply.Finds s (given S r 4#u32 n k w) (calling S r n k w goal).meaning 4 := by
  refine ⟨_,?_,h.target,straight settled.routes _,Apply.Is.unsigned goal⟩
  simp only [basic.loader_fills]
  simp [Apply.input,calling,known,bald_elf_types.R_X86_64_PC32]

/-- **Bald writes the distance of that place, and the claim accepts it.** -/
theorem Sent.handled {goal : Std.U64} (h : Sent look Ready S old.length r n k w goal true) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Sent.effect S old (rank rs j) r n k w goal) := by
  have told : Says r 4#u32 n k := ⟨h.info,h.offset,by decide⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have code : (row r).code = 4 := code
  refine { loud := loud_, record := rfl, next := nofun, some_ := Nat.succ_pos _, word := fun one => (by rw [code] at one; cases one), step := fun i i' is next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · refine goes_step (x := calling S r n k w goal) 0 (table i is) settled.guard rfl (h.symbol.goes ready settled zero told) (fun s _ _ => h.finds settled s) (place_of zero ..) h.fits (by rw [next,is]; rfl) (Nat.zero_le _) h.room
  intro c keeps i p u start held (field : Field (calling S r n k w goal) 0 old u) row_ _ _ clear
  refine ⟨?_,fun mark => absurd ((told.quiet (by decide) ..).symm.trans mark) (by decide)⟩
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have still : c.file.still (S.job.addr.val+k.val) 4 = true := (clear fun filled => by have := filled.1; rw [code] at this; cases this).still (Nat.le_refl _) (Nat.le_refl _)
  have sent := held.sent h.library r (List.mem_of_getElem? at_) code goal ⟨4#u32,n,k,w,_,symbol,code,h.symbol,h.target⟩
  exact word_right (x := calling S r n k w goal) (lead := 0) field rfl (show Case.threadCode 4 = false by decide) (Nat.zero_le _) h.room (by rw [there]; exact code) (by rw [there]; exact addend) (by rw [there]; exact offset)
    rfl h.fits held.data nofun (fun _ => ⟨goal.hBounds,by rw [there]; exact sent⟩) held.near held.bytes (.inr still) _

/-! ## Distances -/

/-- A distance in a library to a symbol that stays where this file has it. -/
structure Far (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (size : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) (fitting : Bool) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  kind : t.val = 2 ∨ t.val = 13 ∨ t.val = 15 ∨ t.val = 24
  is : X86.rule t.val = some rule
  room : k.val+rule.width ≤ size
  library : S.layout.shared = true
  symbol : Valued look Ready S n w
  own : Own S n
  fits : rule.holds (known S r t n k w rule).field.value = fitting

variable {rule : Rule}

/-- What `apply` finds for the record. -/
theorem Far.finds {fitting : Bool} {size : Nat} (h : Far look Ready S size r t n k w rule fitting) (settled : Apply.Whole S) (s : Slice Std.U8) :
    Apply.Finds s (given S r t n k w) (static S w.val) t.val := h.own.finds settled h.kind s

/-- **Bald writes the distance, and the claim accepts it.** -/
theorem Far.handled (h : Far look Ready S old.length r t n k w rule true) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Plainfield.effect S old (rank rs j) r t n k w rule) := by
  have kind := h.kind
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have all : [20,34,45].contains t.val = false ∧ [20,34,35,45].contains t.val = false ∧ [2,13,15,17,21,24].contains t.val = true ∧ [2,13,15,24].contains t.val = true ∧ Case.threadCode t.val = false := by
    rcases kind with e | e | e | e <;> rw [e] <;> decide
  obtain ⟨quiet,other,wanted,far,plain⟩ := all
  have shape : rule.value = .relative ∧ 0 < rule.width ∧ ∀ b, FieldPlaces.direct rule b = true := by
    have is := h.is
    rcases kind with e | e | e | e <;> rw [e] at is <;> cases is <;> exact ⟨rfl,Nat.succ_pos _,fun _ => rfl⟩
  obtain ⟨value,wide,direct⟩ := shape
  refine { loud := loud_, record := rfl, next := nofun, some_ := wide, word := fun one => (by rw [code] at one; omega), step := fun i i' is next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · refine goes_step (x := known S r t n k w rule) 0 (table i is) settled.guard h.is (h.symbol.goes ready settled zero told) (fun s _ _ => h.finds settled s) (place_of zero ..) h.fits (by rw [next,is]; rfl) (Nat.zero_le _) h.room
  intro c keeps i p u start held (field : Field (known S r t n k w rule) 0 old u) row_ _ _ clear
  refine ⟨?_,fun mark => absurd ((told.quiet quiet ..).symm.trans mark) (by decide)⟩
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have here := (held.layout_has h.symbol mem loud_ symbol (by rw [code]; exact other) (.inr (by rw [h.library,code]; exact wanted))).2
  have still : c.file.still (S.job.addr.val+k.val) rule.width = true := (clear fun filled => by have := filled.1; rw [code] at this; omega).still (Nat.le_refl _) (Nat.le_refl _)
  refine word_right (x := known S r t n k w rule) (lead := 0) field h.is plain (Nat.zero_le _) h.room (by rw [there]; exact code) (by rw [there]; exact addend) (by rw [there]; exact offset)
    rfl h.fits held.data (fun e => by change rule.value = _ at e; rw [value] at e; cases e) (fun _ => ?_) held.near held.bytes (.inr still) _
  exact FieldPlaces.meant (S := w.val) (by rw [there,symbol]; exact here) (direct _) w.hBounds rfl rfl (fun _ => .inl (by rw [there]; exact held.moves r mem (.inl (by rw [code]; exact far))))
    (fun _ _ _ _ => ⟨fun e => (by change rule.value = _ at e; rw [value] at e; cases e),fun e => (by change rule.value = _ at e; rw [value] at e; cases e)⟩) fun e => (by change rule.value = _ ∨ rule.value = _ at e; rw [value] at e; rcases e with e | e <;> cases e)

/-! ## Accesses to thread-local variables that stay -/

/-- What the loop knows about an access that uses the word at `a`. -/
def asking (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (slot : Slot) (a : Nat) : Apply.Known :=
  {known S r t n k w (.whole (.slotRelative slot) 4 .signed) with meaning := {static S w.val with slot := fun _ => a}}

/-- The access asks the loader for the place of the variable or the block, by the words of the GOT at `a`. -/
structure Asks (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (slot : Slot) (lead a : Nat) (fitting : Bool) : Prop
    extends Access look Ready S old r t n k w where
  library : S.layout.shared = true
  kind : [19,20,34,45].contains t.val = true
  uses : slot_of t.val = some (slot,lead)
  start : lead ≤ k.val
  addend : r.r_addend = (-4)#i64
  small : a < 2^64
  word : ∀ s, Apply.Finds s (given S r t n k w) (asking S r t n k w slot a).meaning t.val
  fits : (asking S r t n k w slot a).rule.holds (asking S r t n k w slot a).field.value = fitting

def Asks.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (slot : Slot) (lead a : Nat) : Effect :=
  ⟨m,false,(k.val-lead,4+lead),Field (asking S r t n k w slot a) lead old⟩

/-- **Bald writes the distance of the words, and the claim accepts it.** -/
theorem Asks.handled {slot : Slot} {lead a : Nat} (h : Asks look Ready S old r t n k w slot lead a true) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Asks.effect S old (rank rs j) r t n k w slot lead a) := by
  have kinds := h.kind
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at kinds
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have is : X86.rule t.val = some (.whole (.slotRelative slot) 4 .signed) := by
    have s := h.uses
    rcases kinds with e | e | e | e <;> rw [e] at s ⊢ <;> cases s <;> rfl
  have some_ : 0 < lead := by
    have s := h.uses
    rcases kinds with e | e | e | e <;> rw [e] at s <;> cases s <;> decide
  have fits := h.fits
  refine { loud := loud_, record := rfl, next := nofun, some_ := Nat.lt_add_right _ (by decide), word := fun one => (by rw [code] at one; omega), step := fun i i' is' next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · exact goes_step (x := asking S r t n k w slot a) lead (table i is') settled.guard is (h.symbol.goes ready settled zero told) (fun s _ _ => h.word s) (place_of zero ..) fits (by rw [next,is']; rfl) h.start h.room
  intro c keeps i p u from_ held (field : Field (asking S r t n k w slot a) lead old u) row_ _ _ clear
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have start := h.start
  have still : c.file.still (S.job.addr.val+k.val) 4 = true := (clear fun filled => by have := filled.1; rw [code] at this; omega).still (by change _+(k.val-_) ≤ _; omega) (by change _ ≤ _+(k.val-_)+(4+_); omega)
  obtain ⟨holds,whole⟩ := held.filled r mem slot a ⟨h.small,h.library,t,n,k,_,_,_,lead,symbol,code,h.uses,rfl,h.word⟩ (by rw [code]; exact h.kind)
  have four : (asking S r t n k w slot a).addend.val = -4 := by change r.r_addend.val = -4; rw [h.addend]; rfl
  have placed : Placed c S.job.addr.val p (c.data i) (asking S r t n k w slot a) lead old u (rank rs j) :=
    ⟨field,is,start,h.room,by rw [there]; exact code,by rw [there]; exact addend,by rw [there]; exact offset,rfl,held.size,held.data,held.near,held.bytes,fits,still⟩
  have keep : slot = .descriptor → keeps (c.link.key c.program.atoms[i]!.file (row r).symbol) = true := by
    rintro rfl
    have s := h.uses
    have word := h.word S.src
    rcases kinds with e | e | e | e <;> rw [e] at s word <;> cases s <;> exact held.stays h.library word.2.1 told mem (by rw [code,e]; rfl)
  refine ⟨slot_right placed h.uses four h.small (by rw [there]; exact holds) (fun e => by rw [there]; exact keep e) (fun e named x listed => (whole e (by rw [there] at named; exact named) x listed).1) _,fun mark => ?_⟩
  obtain ⟨kept,still',leads,_,_⟩ := placed.leads h.uses four h.small
  rw [there] at kept still' leads
  change c.leads _ = some a at leads
  have first : counting c = c.block.1 := by unfold counting; rw [held.shared,h.library]; rfl
  rw [first]
  have s := h.uses
  unfold SectionMeans.anchors at mark
  rcases kinds with e | e | e | e <;> rw [e] at s <;> cases s <;> rw [code,e] at mark
  · cases mark
  · have code : (row r).code = 20 := code.trans e
    simp only [Stages.Spots.holds,Bool.and_eq_true,beq_iff_eq] at holds
    obtain ⟨x,access,_,_,_,_,from'⟩ := ThreadMeans.module (next := (c.data i).relocs[rank rs j+1]?) (from_ := none) (file := c.program.atoms[i]!.file) code kept still' leads holds.1 holds.2
    exact ⟨x,access,from'⟩
  all_goals
    have named : c.label (c.link.key c.program.atoms[i]!.file (row r).symbol) = Case.moduleBase := by simpa using mark
    obtain ⟨x,listed⟩ : ∃ x, c.view.sites[a]? = some x := by
      cases q : c.view.sites[a]? with
      | none => simp only [Stages.Spots.holds] at holds; rw [q] at holds; cases holds
      | some x => exact ⟨x,rfl⟩
    have request : c.view.machine.request x.code = some .descriptor := by
      simp only [Stages.Spots.holds] at holds
      rw [listed] at holds
      have holds := (Bool.and_eq_true_iff.mp holds).1
      exact beq_iff_eq.mp holds
    obtain ⟨own,none_⟩ := whole rfl named x listed
    obtain ⟨y,access,_,_,_,_,from'⟩ := ThreadMeans.descriptor_base (next := (c.data i).relocs[rank rs j+1]?) (from_ := none) (file := c.program.atoms[i]!.file) (by first | exact .inl ⟨code.trans e,kept⟩ | exact .inr ⟨code.trans e,kept⟩) still' leads
      listed request own named
    exact ⟨y,access,by rw [from',none_,Nat.add_zero]⟩

/-- The call through such a descriptor. -/
structure Asked (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : Prop
    extends Access look Ready S old r t n k w where
  kind : t.val = 35
  library : S.layout.shared = true
  exec : tls.shared_initial_exec (given S r t n k w) = ok false
  call : (old[k.val]?).map (·.val) = some 0xff ∧ (old[k.val+1]?).map (·.val) = some 0x10

def Asked.effect (m : Nat) (old : List Std.U8) (k : Std.Usize) : Effect := ⟨m,false,(k.val,2),fun u => Same (k.val,2) u old⟩

/-- **The call stays, and the claim accepts it.** -/
theorem Asked.handled (h : Asked look Ready S old r t n k w) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Asked.effect (rank rs j) old k) := by
  have kind := h.kind
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have room := h.room
  have code : (row r).code = 35 := code.trans kind
  refine { loud := loud_, record := rfl, next := nofun, some_ := Nat.succ_pos _, word := fun one => (by rw [code] at one; cases one), step := fun i i' is next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · have one := thread_step (M := M) (D := D) (I := I) (relas := relas) (old := old) (m := rank rs j) (part := (k.val,2)) (kind := .DescriptorCall) (pair := false) (j := i') (table i is) (h.symbol.goes ready settled zero told) (by omega) (by rw [next,is]; rfl)
      (by dsimp only; omega) (by omega) (fun s big size => call_kind I (i := given S r t n k w) big (by rw [size]; change k.val+2 ≤ _; omega) kind)
      (fun s _ _ _ => ⟨s,Apply.descriptor_call_kept I s _ h.library h.exec,rfl,fun _ _ => rfl⟩)
    refine { one with local_ := fun _ _ same holds => ?_, run := fun s big size same => ?_ }
    · exact fun q low high => (same q low high).symm.trans (holds q low high)
    · obtain ⟨r,u,a,b,c,⟨v,_,_,same',s',_,_,fresh,run⟩,e⟩ := one.run s big size same
      cases ParseRun.same (run.symm.trans (Apply.descriptor_call_kept I s' _ h.library h.exec))
      exact ⟨r,u,a,b,c,fun q low high => (same' q low high).symm.trans (fresh q low high),e⟩
  intro c keeps i p u start held same row_ _ _ _
  refine ⟨?_,fun mark => absurd ((told.quiet (by rw [kind]; decide) ..).symm.trans mark) (by decide)⟩
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  refine call_right (by rw [there]; exact code) (by rw [there]; exact offset) (by rw [there]; exact held.stays h.library h.exec told (List.mem_of_getElem? at_) (by rw [code]; rfl)) held.near held.bytes (by rw [held.same]; omega) ?_ same _
  obtain ⟨one,two⟩ := h.call
  have long := held.same
  rw [List.getElem?_eq_getElem (by omega),Option.map_some] at one two
  have a := same k.val (Nat.le_refl _) (by dsimp only; omega)
  have b := same (k.val+1) (by dsimp only; omega) (by dsimp only; omega)
  rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at a b
  have a : u[k.val] = Apply.byte 0xff := (Option.some.inj a).trans (UScalar.eq_of_val_eq (by rw [Option.some.inj one,GotWritten.byte_is]))
  have b : u[k.val+1] = Apply.byte 0x10 := (Option.some.inj b).trans (UScalar.eq_of_val_eq (by rw [Option.some.inj two,GotWritten.byte_is]))
  rw [List.drop_eq_getElem_cons (by omega),List.drop_eq_getElem_cons (by omega),a,b]
  rfl

#print axioms own_local
#print axioms Sent.handled
#print axioms Far.handled
#print axioms Asks.handled
#print axioms Asked.handled
end Steps
