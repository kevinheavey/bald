import WholeSection
import SectionRecords
import SectionSlots
import ApplyImage
import ApplyGoes

/-! The relocations of any output for `Steps.program_section`: plain fields, and uses of the GOT that Bald makes direct. `Plainfield` and `Called` are for programs only: `LibraryKinds` has the same for
libraries. `WholeThreads` has the accesses to thread-local variables. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8} {Ready : L → Prop}
variable {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {w : Std.U64} {rs : List bald_elf_abi.Rela} {j : Nat}

/-- The number of a symbol survives the way through `usize`. -/
theorem symbol_back {n : Std.U32} {m : bald_input_types.SymbolId} (h : bald_input_types.SymbolId.from_usize_unchecked (UScalar.cast .Usize n) = ok m) : m = n := by
  have small : (UScalar.cast .Usize n : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX := by
    have := n.hBounds
    rw [UScalar.le_equiv,Apply.number,Apply.number]
    simp [core.num.U32.MAX,U32.max,U32.rMax] at this ⊢; omega
  simp only [bald_input_types.SymbolId.from_usize_unchecked,lift,massert,small,bind_ok,bind_tc_ok,ite_true] at h
  cases ParseRun.same h
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,Apply.number]; exact Nat.mod_eq_of_lt n.hBounds

/-- What `r` says: a relocation of type `t` for the symbol `n` at offset `k`. -/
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
theorem Valued.goes (h : Valued look Ready S n w) {l : L} (ready : Ready l) (settled : Apply.Whole S) (zero : S.base = 0#usize) (told : Says r t n k) : Apply.Goes M look l S r t n k (UScalar.hcast .I64 w) r.r_addend := by
  obtain ⟨f,flag,merge,deferred⟩ := h.flag
  have kind : t ≠ bald_elf_types.R_X86_64_NONE := by rintro rfl; exact told.some_ (by simp [bald_elf_types.R_X86_64_NONE])
  have record := record_of (S := S) zero told.info told.offset
  by_cases some_ : w = 0#u64
  case neg => exact (Apply.whole_plain M settled record kind h.value some_ (h.own l ready) flag merge deferred).goes
  subst some_
  obtain ⟨⟨f',flag',kept⟩,forced,weak,_⟩ := h.empty rfl
  have a : Slice.index_usize S.values (UScalar.cast .Usize n) = ok 0#u64 := by simp [Slice.index_usize,Apply.number,h.value]
  have b : Slice.index_usize S.symbol_flags (UScalar.cast .Usize n) = ok f := Apply.fetch _ _ _ (by rw [Apply.number]; exact flag)
  have c : (f &&& bald_input_types.symbol_flags.MERGE != 0#u8) = false := by simp [merge]
  have e : (f &&& bald_input_types.symbol_flags.DEFERRED != 0#u8) = false := by simp [deferred]
  rw [show (UScalar.hcast .I64 0#u64 : Std.I64) = 0#i64 from rfl]
  refine Apply.Imported.taken (w := 0#i64) { record with
    kind := kind, count := (List.getElem?_eq_some_iff.mp h.value).1, live := .inl settled.live, own := h.own l ready, flag := ⟨f',flag',kept⟩, forced := forced t
    value := by
      cases M <;> simp only [bald_output_apply_merge.symbol_value,bald_input_types.SymbolId.index,a,b,c,e,lift,uncurry,bald_input_types.SymbolValue.get,bald_input_types.SymbolValue.ZERO,
        bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
    tls := by simp only [row.Section.tls_offset,settled.tls,ite_false,Bool.false_eq_true]
    calls := weak t
    addend := by simp only [row.Section.moved_addend,settled.whole,bind_ok,bind_tc_ok,ite_true,ite_self]
    unedited := .inr ⟨.inl settled.kept,.inl settled.flip⟩ } fun _ => rfl

/-- The operands for a symbol of a library. -/
theorem Library.goes {a : Std.U64} (h : Library look Ready S n a) {l : L} (ready : Ready l) (settled : Apply.Whole S) (zero : S.base = 0#usize) (told : Says r t n k) :
    Apply.Goes M look l S r t n k (UScalar.hcast .I64 (if t = 4#u32 then a else 0#u64)) r.r_addend := by
  obtain ⟨f,flag,merge,deferred,kept⟩ := h.flag
  have kind : t ≠ bald_elf_types.R_X86_64_NONE := by rintro rfl; exact told.some_ (by simp [bald_elf_types.R_X86_64_NONE])
  have record := record_of (S := S) zero told.info told.offset
  have a : Slice.index_usize S.values (UScalar.cast .Usize n) = ok 0#u64 := by simp [Slice.index_usize,Apply.number,h.value]
  have b : Slice.index_usize S.symbol_flags (UScalar.cast .Usize n) = ok f := Apply.fetch _ _ _ (by rw [Apply.number]; exact flag)
  have c : (f &&& bald_input_types.symbol_flags.MERGE != 0#u8) = false := by simp [merge]
  have e : (f &&& bald_input_types.symbol_flags.DEFERRED != 0#u8) = false := by simp [deferred]
  refine Apply.Imported.taken { record with
    kind := kind, count := (List.getElem?_eq_some_iff.mp h.value).1, live := .inl settled.live, own := h.own l ready, flag := ⟨f,flag,kept⟩, forced := h.forced t
    value := by
      cases M <;> simp only [bald_output_apply_merge.symbol_value,bald_input_types.SymbolId.index,a,b,c,e,lift,uncurry,bald_input_types.SymbolValue.get,bald_input_types.SymbolValue.ZERO,
        bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
    tls := by simp only [row.Section.tls_offset,settled.tls,ite_false,Bool.false_eq_true]
    calls := h.call t
    addend := by simp only [row.Section.moved_addend,settled.whole,bind_ok,bind_tc_ok,ite_true,ite_self]
    unedited := .inr ⟨.inl settled.kept,.inl settled.flip⟩ } fun e => ?_
  have other : t ≠ 4#u32 := by rintro rfl; simp [bald_elf_types.R_X86_64_64,bald_elf_types.R_X86_64_32] at e
  rw [ite_eq_right other]; rfl

theorem Operand.goes (h : Operand look Ready S n t w) {l : L} (ready : Ready l) (settled : Apply.Whole S) (zero : S.base = 0#usize) (told : Says r t n k) : Apply.Goes M look l S r t n k (UScalar.hcast .I64 w) r.r_addend := by
  cases h with
  | own h => exact h.goes ready settled zero told
  | library h => exact h.goes ready settled zero told

/-- What the applier finds for a missing symbol. -/
theorem empty_finds {i : ApplyInput (σ := σ)} {s : Slice Std.U8} {m : SystemLink.Meaning} (shared : i.layout.shared = false) (gnu : i.layout.lld = false) (fixed : t.val ∈ [1,10] → i.layout.pie = false ∧ i.layout.unapplied = none)
    (preempted : i.shared_dyn = none) (routes : i.branch_routes = none) (named : ∃ target, Apply.Named i target) (value : i.symbol = 0#i64) (symbol : m.symbol = 0) (branch : m.branch = 0)
    (call : bald_output_apply_routing.plt_address i.obj i.resolution i.layout i.job i.sym_idx = ok none) (code : t.val ∈ [1,2,4,10,11,12,13,14,15,24]) : Apply.Finds s i m t.val := by
  have here : Apply.At i.symbol m.symbol := by rw [value,symbol]; exact Apply.Is.unsigned 0#u64
  have fills : basic.loader_fills i = ok false := by simp only [basic.loader_fills,shared,Bool.false_eq_true,ite_false]
  have target : basic.branch_target i = ok 0#i64 := by
    simp only [basic.branch_target,value,ApplyInput.preemptible_plt_target,preempted,call,core.option.Option.unwrap_or,lift,bne_self_eq_false,bind_ok,bind_tc_ok,ite_false,Bool.false_eq_true,ite_self]
  have straight : basic.threaded_jump i 0#i64 = ok none := by
    simp only [basic.threaded_jump,routes,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok,ite_self]
  have at0 : Apply.At 0#i64 m.symbol := by rw [← value]; exact here
  generalize e : t.val = q at code
  simp only [List.mem_cons,List.not_mem_nil,or_false] at code
  rcases code with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_,unapplied⟩ := fixed (by rw [e]; decide)
    refine ⟨?_,here⟩
    simp only [bald_output_apply_types.RelocationLayout.applied_symbolic_word,unapplied,core.option.Option.is_some_and,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  · exact ⟨_,fills,target,straight,at0⟩
  · exact ⟨_,fills,target,straight,by rw [branch,← symbol]; exact at0⟩
  · obtain ⟨pie,_⟩ := fixed (by rw [e]; decide)
    refine ⟨?_,here⟩
    obtain ⟨_,_,_,file,sym,new⟩ := named
    simp only [bald_output_apply_types.RelocationLayout.symbolic_rela_word,file,sym,new,pie,bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  iterate 5 exact here
  · exact ⟨i.symbol,by simp only [gnu,ApplyInput.preemptible_ifunc_target,preempted,Bool.false_eq_true,ite_false],here⟩

/-- Only addresses need a program at a fixed place. -/
theorem direct_any {rule : Rule} (h : FieldPlaces.direct rule true = true) (other : rule.value ≠ .address) (b : Bool) : FieldPlaces.direct rule b = true := by
  unfold FieldPlaces.direct at h ⊢
  cases e : rule.value <;> simp_all

/-- What the applier finds for a symbol with an address. -/
theorem steady_finds (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (m : SystemLink.Meaning) (shared : i.layout.shared = false) (gnu : i.layout.lld = false) {q : Nat}
    (fixed : q ∈ [1,10] → i.layout.pie = false ∧ i.layout.unapplied = none) (preempted : i.shared_dyn = none) (routes : i.branch_routes = none) (defined : i.symbol ≠ 0#i64) (named : ∃ target, Apply.Named i target)
    (symbol : Apply.At i.symbol m.symbol) (branch : m.branch = m.symbol) (thread : Apply.At i.thread_pointer m.thread) (code : q ∈ Apply.plainCodes) : Apply.Finds s i m q := by
  have tls : tls.tls_symbol i = ok i.symbol := by
    obtain ⟨r,run⟩ := Apply.symbol_number i.rela
    simp only [tls.tls_symbol,run,bald_input_types.InputSectionId.impl.file,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,bald_output_apply_types.RelocationLayout.tls_symbol,defined,bind_ok,bind_tc_ok,ite_false]
  have fills : basic.loader_fills i = ok false := by simp only [basic.loader_fills,shared,Bool.false_eq_true,ite_false]
  have nonzero : (i.symbol != 0#i64) = true := by simpa using defined
  have target : basic.branch_target i = ok i.symbol := by simp only [basic.branch_target,nonzero,ApplyInput.preemptible_plt_target,preempted,ite_true]
  have straight : basic.threaded_jump i i.symbol = ok none := by
    simp only [basic.threaded_jump,routes,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok,ite_self]
  simp only [Apply.plainCodes,List.mem_cons,List.not_mem_nil,or_false] at code
  rcases code with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_,unapplied⟩ := fixed (by decide)
    exact ⟨by simp only [bald_output_apply_types.RelocationLayout.applied_symbolic_word,unapplied,core.option.Option.is_some_and,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false],symbol⟩
  · exact ⟨_,fills,target,straight,symbol⟩
  · exact ⟨_,fills,target,straight,by rw [branch]; exact symbol⟩
  · obtain ⟨pie,_⟩ := fixed (by decide)
    obtain ⟨_,_,_,file,sym,new⟩ := named
    exact ⟨by simp only [bald_output_apply_types.RelocationLayout.symbolic_rela_word,file,sym,new,pie,bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false],symbol⟩
  iterate 5 exact symbol
  · exact ⟨_,tls,symbol,thread⟩
  · exact ⟨_,tls,symbol,thread⟩
  · exact ⟨i.symbol,by simp only [gnu,ApplyInput.preemptible_ifunc_target,preempted,Bool.false_eq_true,ite_false],symbol⟩

/-! ## Plain fields -/

/-- The meaning of a symbol at `w` in a program, if the record needs no word of the GOT, as in one without a dynamic section. Offsets in the block count from its start in a library, and otherwise from the thread pointer. -/
def static (S : Section (σ := σ)) (w : Nat) : SystemLink.Meaning := ⟨w,w,0,fun _ => 0,0,if S.layout.shared then S.layout.tls_vaddr.val else S.layout.tp_addr.val,S.layout.tp_addr.val,0⟩

/-- What the loop knows about such a record: its operands, the address of its field, and its rule. -/
def known (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) : Apply.Known :=
  ⟨r,t,n,k,UScalar.hcast .I64 w,r.r_addend,static S w.val,S.job.addr.val+k.val,rule⟩

/-- The relocations for fields that need no slot: addresses, which no loader changes in a program at a fixed place, and distances. -/
def plainly (code : Nat) : Bool := [1,2,4,10,11,12,13,14,15,23,24].contains code

theorem plainly_code {code : Nat} (h : plainly code = true) : code ∈ Apply.plainCodes ∧ code ≠ 0 ∧ [20,34,45].contains code = false ∧
    [20,34,35,45].contains code = false ∧ pairs code = false ∧ ∃ rule, X86.rule code = some rule ∧ 0 < rule.width ∧ (code = 23 ∧ rule = .whole .threadOffset 4 .signed ∨ Case.threadCode code = false ∧
      (FieldPlaces.direct rule true = true ∨ rule = .whole .address 8 .wrap) ∧ rule.value ≠ .slotRelative .address ∧ rule.value ≠ .fromTable ∧ rule.value ≠ .branchFromTable ∧
        (rule.value ≠ .address → [2,13,15,24].contains code = true ∨ code = 4 ∧ rule.value = .branch) ∧ (code ≠ 4 → rule.value ≠ .branch) ∧ (rule.value = .address → code ∈ [1,10,11,12,14]) ∧ (code = 1 → rule.width = 8)) := by
  unfold plainly at h
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide,by decide,by decide,by decide,by decide,_,rfl,by decide,by decide⟩

/-- Record `r` is a plain field for the symbol `n`, whose address `w` the table has. `fitting` says whether the value fits, here and for the other kinds: `WholeStops` is about
those that don't. -/
structure Plainfield (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (size : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) (fitting : Bool) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  kind : plainly t.val = true
  is : X86.rule t.val = some rule
  room : k.val+rule.width ≤ size
  symbol : Valued look Ready S n w
  /-- An address in the field needs a program at a fixed place. `Pointer` is for the others. -/
  fixed : t.val ∈ [1,10,11,12,14] → S.layout.pie = false ∧ S.layout.unapplied = none
  /-- `Pointer` is also for words of 8 bytes for a missing symbol. A thread-local variable isn't missing. -/
  some_ : t.val = 1 ∨ t.val = 23 → w ≠ 0#u64
  fits : rule.holds (known S r t n k w rule).field.value = fitting

/-- Its effect: the field has the value. -/
def Plainfield.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) : Effect :=
  ⟨m,false,(k.val,rule.width),Field (known S r t n k w rule) 0 old⟩

variable {rule : Rule}

/-- What `apply` finds for the record. -/
theorem Plainfield.finds {fitting : Bool} {size : Nat} (h : Plainfield look Ready S size r t n k w rule fitting) (settled : Apply.Steady S) (s : Slice Std.U8) :
    Apply.Finds s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) (static S w.val) t.val := by
  obtain ⟨codes,_⟩ := plainly_code h.kind
  by_cases some_ : w = 0#u64
  · refine empty_finds (t := t) (i := Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) settled.shared settled.gnu (fun e => h.fixed (List.mem_cons.mpr ((List.mem_cons.mp e).imp_right fun e => List.mem_cons.mpr (.inl (List.mem_singleton.mp e))))) settled.preempted
      settled.routes (Apply.named_symbol r t n k _ _) (by rw [some_]; rfl) (congrArg UScalar.val some_) (congrArg UScalar.val some_) (h.symbol.empty some_).call ?_
    have not_ : t.val ≠ 23 := fun e => h.some_ (.inr e) some_
    have all : ∀ code, plainly code = true → code ≠ 23 → code ∈ [1,2,4,10,11,12,13,14,15,24] := by
      intro code kind other
      unfold plainly at kind
      simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at kind ⊢
      omega
    exact all _ h.kind not_
  · have plain : (UScalar.hcast .I64 w : Std.I64) ≠ 0#i64 := by
      intro e
      apply some_
      have e : w.bv.setWidth 64 = 0#64 := congrArg IScalar.bv e
      exact (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using e)
    exact steady_finds s _ (static S w.val) settled.shared settled.gnu (fun e => h.fixed (List.mem_cons.mpr ((List.mem_cons.mp e).imp_right fun e => List.mem_cons.mpr (.inl (List.mem_singleton.mp e))))) settled.preempted settled.routes plain (Apply.named_symbol r t n k _ _)
      (Apply.Is.unsigned w) rfl (Apply.Is.unsigned _) codes

/-- **Bald writes the field, and the claim accepts it.** -/
theorem Plainfield.handled (h : Plainfield look Ready S old.length r t n k w rule true) (settled : Apply.Steady S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) :
    Handled M D I look S relas old Ready rs j r (Plainfield.effect S old (rank rs j) r t n k w rule) := by
  obtain ⟨codes,some_,other,no_block,alone,rule',is,wide,cases_⟩ := plainly_code h.kind
  obtain rfl : rule' = rule := Option.some.inj (is.symm.trans h.is)
  have told : Says r t n k := ⟨h.info,h.offset,some_⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have needed : Wanted S r w := .program settled.shared <| by
    rw [code]
    have all : ∀ code, plainly code = true → (code = 1 ∨ code = 23) ∨ needs code = true := by
      intro code h
      unfold plainly at h
      simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (all _ h.kind).imp h.some_ id
  have place := place_of zero r t n k (UScalar.hcast .I64 w) r.r_addend
  refine { loud := loud_, record := rfl, next := nofun, some_ := wide, word := ?word, step := fun i i' is next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · refine goes_step (x := known S r t n k w rule') 0 (table i is) settled.guard h.is (h.symbol.goes ready settled.toWhole zero told) (fun s _ _ => h.finds settled s) place h.fits (by rw [next,is]; rfl) (Nat.zero_le _) h.room
  case word =>
    intro one
    have one : t.val = 1 := by rw [← code]; exact one
    have : rule' = .whole .address 8 .wrap := by rw [one] at is; exact (Option.some.inj is).symm
    rw [offset,this]; rfl
  intro c keeps i p u start held (field : Field (known S r t n k w rule') 0 old u) row_ _ _ clear
  refine ⟨?_,fun mark => absurd ((told.quiet other ..).symm.trans mark) (by decide)⟩
  have near := held.near
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have here : FieldPlaces.Here c (c.link.key c.program.atoms[i]!.file (c.data i).relocs[rank rs j]!.symbol) w.val := by
    rw [show (c.data i).relocs[rank rs j]! = row r from row_,symbol]; exact (held.layout_has h.symbol mem loud_ symbol (by rw [code]; exact no_block) needed).2
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have clear : Clear c (S.job.addr.val+k.val) rule'.width := clear fun filled => by
    have one : t.val = 1 := by rw [← code]; exact filled.1
    exact filled.2 ⟨held.fixed.mpr ⟨(h.fixed (by rw [one]; decide)).1,settled.shared⟩,w.val,by rw [there] at here; exact here⟩
  have still : c.file.still (S.job.addr.val+k.val) rule'.width = true := clear.still (Nat.le_refl _) (Nat.le_refl _)
  rcases cases_ with ⟨e,rfl⟩ | ⟨plain,direct,no,table',table'',far,branches,addresses,_⟩
  · obtain ⟨template,pointer,_⟩ := held.thread ⟨n,w,h.symbol,h.some_ (.inr e),r,mem,by rw [code,e]; rfl,symbol⟩
    have inside := held.inside n w h.symbol (h.some_ (.inr e)) ⟨r,mem,by rw [code,e]; rfl,by rw [code,e]; decide,by rw [code,e]; decide,fun is => absurd (is.symm.trans settled.shared) (by decide),symbol⟩ (held.layout_has h.symbol mem loud_ symbol (by rw [code]; exact no_block) needed).1
    refine distance_right (x := known S r t n k w _) (lead := 0) ⟨field,h.is,Nat.zero_le _,h.room,by rw [there]; exact code,by rw [there]; exact addend,by rw [there]; exact offset,rfl,held.size,held.data,near,held.bytes,h.fits,still⟩
      w.hBounds (.inl ⟨e,(held.shared.trans settled.shared),pointer⟩) (.inr ⟨by rw [there,symbol]; exact inside,template,here.stands _ _⟩) _
  refine word_right (x := known S r t n k w rule') (lead := 0) field h.is plain (Nat.zero_le _) h.room (by rw [there]; exact code) (by rw [there]; exact addend) (by rw [there]; exact offset)
    rfl h.fits held.data (fun e => absurd e no) (fun _ => ?_) near held.bytes (.inr still) _
  rcases direct with direct | rfl
  · refine FieldPlaces.meant (S := w.val) here ?_ w.hBounds rfl rfl (fun other => ?_) (fun l i' at' var => ⟨fun e => ?_,fun e => absurd e table''⟩) fun e => ?_
    · by_cases address : rule'.value = .address
      · rw [held.fixed.mpr ⟨(h.fixed (addresses address)).1,settled.shared⟩]; exact direct
      · exact direct_any direct address _
    · rw [there]
      rcases far other with e | ⟨e,e'⟩
      · exact .inl (held.moves r mem (.inl (by rw [code]; exact e)))
      · exact ((held.calls r mem (by rw [code]; exact e)).1).imp_right fun gone => ⟨.inl e',gone⟩
    · rw [there] at at' var ⊢
      have four : t.val = 4 := by_contra fun other => branches other e
      exact (held.calls r mem (by rw [code]; exact four)).2 l i' at' var
    · rcases e with e | e
      · exact absurd e table'
      · exact absurd e table''
  · -- The word has the address, and nobody changes it.
    have number := field.number h.is near held.bytes h.room
    change c.points (S.job.addr.val+(c.data i).relocs[rank rs j]!.offset) _ (c.data i).relocs[rank rs j]!.addend = true
    have offset' : (c.data i).relocs[rank rs j]!.offset = k.val := by rw [there]; exact offset
    have addend' : (c.data i).relocs[rank rs j]!.addend = r.r_addend.val := by rw [there]; exact addend
    rw [addend',offset']
    refine FieldPlaces.points here w.hBounds (.inl ⟨GotWords.word_stays held.machine ⟨clear.free (by decide),number.trans (congrArg some ?_),still⟩,still,held.fixed.mpr ⟨(h.fixed (addresses rfl)).1,settled.shared⟩⟩)
    change ((((w.val : Int)+r.r_addend.val) % 2^64).toNat) = _
    rfl

/-! ## Calls of a function in a library -/

/-- The function `n` is in a library, and its entry of the PLT is at `a`. -/
structure Called (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (size : Nat) (r : bald_elf_abi.Rela) (n : Std.U32) (k : Std.Usize) (a : Std.U64) (fitting : Bool) : Prop where
  info : r.r_info.val = 2^32*n.val+4
  offset : r.r_offset.val = k.val
  room : k.val+4 ≤ size
  symbol : Library look Ready S n a
  some_ : a ≠ 0#u64
  fits : (Rule.whole .branch 4 .signed).holds (known S r 4#u32 n k a (.whole .branch 4 .signed)).field.value = fitting

/-- What `apply` finds for the record. -/
theorem Called.finds {fitting : Bool} {size : Nat} {a : Std.U64} (h : Called look Ready S size r n k a fitting) (settled : Apply.Steady S) (s : Slice Std.U8) :
    Apply.Finds s (Apply.input S r 4#u32 n k (UScalar.hcast .I64 a) r.r_addend) (static S a.val) 4 := by
  have plain : (UScalar.hcast .I64 a : Std.I64) ≠ 0#i64 := by
    intro e
    apply h.some_
    have e : a.bv.setWidth 64 = 0#64 := congrArg IScalar.bv e
    exact (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using e)
  exact steady_finds s _ (static S a.val) settled.shared settled.gnu (fun e => absurd e (show ¬(4 : Nat) ∈ [1,10] by decide)) settled.preempted settled.routes plain (Apply.named_symbol r 4#u32 n k _ _) (Apply.Is.unsigned a) rfl
    (Apply.Is.unsigned _) (show (4 : Nat) ∈ Apply.plainCodes by decide)

/-- **Bald writes the distance of the entry, and the claim accepts it.** -/
theorem Called.handled {a : Std.U64} (h : Called look Ready S old.length r n k a true) (settled : Apply.Steady S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) :
    Handled M D I look S relas old Ready rs j r (Plainfield.effect S old (rank rs j) r 4#u32 n k a (.whole .branch 4 .signed)) := by
  have told : Says r 4#u32 n k := ⟨h.info,h.offset,by decide⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have code : (row r).code = 4 := code
  refine { loud := loud_, record := rfl, next := nofun, some_ := Nat.succ_pos _, word := fun one => (by rw [code] at one; cases one), step := fun i i' is next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · have goes : Apply.Goes M look l S r 4#u32 n k (UScalar.hcast .I64 a) r.r_addend := h.symbol.goes ready settled.toWhole zero told
    refine goes_step (x := known S r 4#u32 n k a (.whole .branch 4 .signed)) 0 (table i is) settled.guard rfl goes (fun s _ _ => h.finds settled s) (place_of zero ..) h.fits (by rw [next,is]; rfl) (Nat.zero_le _) h.room
  intro c keeps i p u start held (field : Field (known S r 4#u32 n k a (.whole .branch 4 .signed)) 0 old u) row_ _ _ clear
  refine ⟨?_,fun mark => absurd ((told.quiet (by decide) ..).symm.trans mark) (by decide)⟩
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have still : c.file.still (S.job.addr.val+k.val) 4 = true := (clear fun filled => by have := filled.1; rw [code] at this; cases this).still (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨loaded,calls⟩ := held.entry n a h.symbol h.some_ ⟨r,List.mem_of_getElem? at_,code,symbol⟩
  refine word_right (x := known S r 4#u32 n k a (.whole .branch 4 .signed)) (lead := 0) field rfl (show Case.threadCode 4 = false by decide) (Nat.zero_le _) h.room (by rw [there]; exact code) (by rw [there]; exact addend) (by rw [there]; exact offset)
    rfl h.fits held.data nofun (fun _ => ⟨a.hBounds,?_⟩) held.near held.bytes (.inr still) _
  rw [there,symbol]
  unfold Case.reaches
  rw [ite_eq_left loaded]
  exact Bool.or_eq_true_iff.mpr (.inl calls)

/-! ## Uses of the GOT that do without it -/

/-- Record `r` uses the word of the GOT for `n`, and Bald changes the instruction (`done`), as it is in the input. The rest is about rare instructions and options: see `GotWritten.Fine`. -/
structure Direct (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  kind : t.val = 9 ∨ t.val = 41 ∨ t.val = 42 ∨ t.val = 43
  start : GotWritten.reach t.val ≤ k.val
  room : k.val+4 ≤ old.length
  symbol : Valued look Ready S n w
  /-- The instruction is one that Bald changes. -/
  done : ∃ t₀, Apply.Relaxed S.src (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) true t₀
  nop : S.layout.x86_call_nop.byte = 103#u8 ∧ S.layout.x86_call_nop.suffix = false
  map : ∀ b, t.val = 43 → (old[k.val-3]?).map (·.val) = some b → b < 128
  /-- A load for a relocation of the old kind has 64 bits and isn't the end of a store. -/
  legacy : t.val = 9 → (old[k.val-2]?).map (·.val) = some 0x8b → (∃ b, (old[k.val-3]?).map (·.val) = some b ∧ b/8 = 9) ∧ 3 ≤ k.val ∧
    ¬((old[k.val-6]?).map (·.val) = some 0x62 ∧ (old[k.val-5]?).map (·.val % 16) = some 2 ∧ (old[k.val-4]?).map (·.val % 128) = some 0x7d)
  /-- A program at a fixed place is in the lowest 2 GiB. -/
  low : S.layout.pie = false → S.layout.shared = false → SystemLink.reduce .signed w.val < 2^31

/-- Its effect: what Bald makes of the instruction. -/
def Direct.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : Effect :=
  ⟨m,false,got_part t k,Left (fun u => ∃ s : Slice Std.U8, s.val.length = old.length ∧ Same (got_part t k) s.val old ∧
    Apply.Relaxed s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) true u) old (got_part t k)⟩

/-- **Bald makes the use direct, and the claim accepts it.** -/
theorem Direct.handled (h : Direct look Ready S old r t n k w) (settled : Apply.Whole S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Direct.effect S old (rank rs j) r t n k w) := by
  have told : Says r t n k := ⟨h.info,h.offset,by rcases h.kind with e | e | e | e <;> omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have two := GotWritten.reach_two t.val
  have start := h.start
  have room := h.room
  have was {q b : Nat} (le : q ≤ k.val) : GotWritten.old (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) q = some b ↔ (old[k.val-q]?).map (·.val) = some b := by
    unfold GotWritten.old Got.Forms.back
    rw [show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).rela.r_offset.val = k.val from h.offset,ite_eq_left le,show (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend).src.val = old from src]
  obtain ⟨t₀,done⟩ := h.done
  refine { loud := loud_, record := rfl, next := nofun, some_ := Nat.succ_pos _, word := fun one => (by rw [code] at one; have := h.kind; omega), step := fun i i' is next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · refine got_step (table i is) (h.symbol.goes ready settled zero told) h.kind (Apply.named_symbol ..) (by rw [next,is]; rfl) h.offset start room (fun q _ => by rw [src]) (fun b e some_ => ?_) (by rw [src]; exact room) done
    have : 3 ≤ k.val := by unfold GotWritten.reach at start; rw [ite_eq_left (.inr e)] at start; exact start
    exact h.map b e ((was this).mp some_)
  intro c keeps i p u start_ held holds row_ _ _ _
  refine ⟨?_,fun mark => absurd ((told.quiet (by rcases h.kind with e | e | e | e <;> rw [e] <;> rfl) ..).symm.trans mark) (by decide)⟩
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have here := (held.layout_has h.symbol mem loud_ symbol (by rw [code]; rcases h.kind with e | e | e | e <;> rw [e] <;> rfl) (.inl (⟨by rw [code]; rcases h.kind with e | e | e | e <;> rw [e] <;> rfl,t,n,k,_,_,_,_,symbol,done⟩))).2
  have pic : Apply.pic (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) = false → S.layout.pie = false ∧ S.layout.shared = false := fun e => by
    have e : (S.layout.pie || S.layout.shared) = false := e
    simpa using e
  have moves : c.immobile (c.link.key c.program.atoms[i]!.file n.val) = false := by
    have := held.moves r mem (.inr ⟨by rw [code]; rcases h.kind with e | e | e | e <;> rw [e] <;> rfl,t,n,k,_,_,_,_,symbol,done⟩)
    rwa [symbol] at this
  refine got_right (Sym := w.val) h.kind h.offset start room (fun q _ => by rw [src]) holds (fun s size => ?_) ?_ held.near held.bytes
    (held.code_stays (by unfold got_part; dsimp only; omega) (Nat.succ_pos _) ⟨r,mem,by rw [code]; rcases h.kind with e | e | e | e <;> rw [e] <;> rfl⟩) _
  · refine { code := by rw [there]; exact code, addend := by rw [there]; exact addend, offset := by rw [there]; exact offset, same := h.offset, small := w.hBounds, room := by rw [size]; exact room
             place := by rw [there,offset]; exact place_of zero .., symbol := Apply.Is.unsigned w, data := fun q _ le v is => ?_ }
    rw [there,offset] at le ⊢
    have := (was le).mp is
    rw [List.getElem?_eq_getElem (by omega),Option.map_some] at this
    rw [held.data _ (by omega)]
    exact Option.some.inj this
  · rw [there]
    refine { still := fun e => held.fixed.mpr (pic e), moves := fun _ => by rw [symbol]; exact moves, loads := fun _ => by rw [symbol]; exact here.stands _ _, calls := fun _ => by rw [symbol]; exact here.reached (.inl moves) fun _ _ _ _ => rfl
             nop := h.nop, map := fun b e some_ => ?_, legacy := fun e some_ => ?_, low := fun e => h.low (pic e).1 (pic e).2 }
    · have : 3 ≤ k.val := by unfold GotWritten.reach at start; rw [ite_eq_left (.inr e)] at start; exact start
      exact h.map b e ((was this).mp some_)
    · obtain ⟨⟨b,is,nine⟩,far,no⟩ := h.legacy e ((was (by omega)).mp some_)
      refine ⟨⟨b,(was far).mpr is,nine⟩,fun store => no ?_⟩
      unfold GotChanged.Store at store
      rw [offset] at store
      obtain ⟨a,b,c'⟩ := store
      rw [held.data _ (by omega)] at a b c'
      refine ⟨?_,?_,?_⟩ <;> rw [List.getElem?_eq_getElem (by omega),Option.map_some] <;> exact congrArg some ‹_›

/-! ## Uses of the GOT that stay -/

/-- What the loop knows about a record that uses the word at `a`. -/
def used (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (a : Nat) : Apply.Known :=
  {known S r t n k w (.whole (.slotRelative .address) 4 .signed) with meaning := {static S w.val with slot := fun _ => a}}

/-- Record `r` uses the word of the GOT for `n`, which is at `a`, and Bald leaves the instruction as it is. -/
structure Kept (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (a : Nat) (fitting : Bool) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  kind : t.val = 9 ∨ t.val = 41 ∨ t.val = 42 ∨ t.val = 43
  start : 2 ≤ k.val
  room : k.val+4 ≤ old.length
  symbol : Operand look Ready S n t w
  small : a < 2^64
  word : Apply.Slotted (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) a
  stays : ∀ s : Slice Std.U8, s.val.length = old.length → Same (k.val-2,6) s.val old → Apply.Relaxed s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) false s
  fits : (used S r t n k w a).rule.holds (used S r t n k w a).field.value = fitting

/-- Its effect: the field has the distance of the word, and the instruction stays. -/
def Kept.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (a : Nat) : Effect :=
  ⟨m,false,(k.val-2,6),Field (used S r t n k w a) 2 old⟩

/-- **Bald writes the distance of the word, and the claim accepts it.** -/
theorem Kept.handled {a : Nat} (h : Kept look Ready S old r t n k w a true) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Kept.effect S old (rank rs j) r t n k w a) := by
  have kind := h.kind
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have place := place_of zero r t n k (UScalar.hcast .I64 w) r.r_addend
  have is : X86.rule t.val = some (.whole (.slotRelative .address) 4 .signed) := by rcases kind with e | e | e | e <;> rw [e] <;> rfl
  refine { loud := loud_, record := rfl, next := nofun, some_ := by change 0 < 6; decide, word := fun one => (by rw [code] at one; omega), step := fun i i' is' next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · refine goes_step (x := used S r t n k w a) 2 (table i is') settled.guard is (h.symbol.goes ready settled zero told) (fun s size same => ?_) place h.fits (by rw [next,is']; rfl) h.start h.room
    change Apply.Finds s (Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend) {static S w.val with slot := fun _ => a} t.val
    rcases kind with e | e | e | e <;> rw [e] <;> exact ⟨h.word,h.stays s size same⟩
  intro c keeps i p u start held (field : Field (used S r t n k w a) 2 old u) row_ _ _ clear
  refine ⟨?_,fun mark => absurd ((told.quiet (by rcases kind with e | e | e | e <;> rw [e] <;> rfl) ..).symm.trans mark) (by decide)⟩
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have still : c.file.still (S.job.addr.val+k.val) 4 = true := (clear fun filled => by have := filled.1; rw [code] at this; omega).still (by change _+(k.val-2) ≤ _; omega) (by change _ ≤ _+(k.val-2)+6; have := h.start; omega)
  have holds := held.words n a ⟨h.small,_,_,_,_,_,h.word⟩ ⟨r,mem,symbol,by rw [code]; rcases kind with e | e | e | e <;> rw [e] <;> rfl⟩
  exact address_right (x := used S r t n k w a) (lead := 2) ⟨field,is,h.start,h.room,by rw [there]; exact code,by rw [there]; exact addend,by rw [there]; exact offset,rfl,held.size,held.data,held.near,held.bytes,h.fits,still⟩
    (.inl ⟨rfl,Nat.le_refl _⟩) (by change Case.threadCode t.val = false; rcases kind with e | e | e | e <;> rw [e] <;> rfl) h.small (by rw [there,symbol]; exact holds) _

/-! ## Words that the loader fills -/

/-- A word of 8 bytes with an address, in a file that the loader can move, or of a symbol of a library. `loaded` says that Bald leaves out the address, because the loader finds it with the symbol. -/
structure Pointer (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (size : Nat) (r : bald_elf_abi.Rela) (n : Std.U32) (k : Std.Usize) (w : Std.U64) (loaded : Bool) : Prop where
  info : r.r_info.val = 2^32*n.val+1
  offset : r.r_offset.val = k.val
  room : k.val+8 ≤ size
  symbol : Operand look Ready S n 1#u32 w
  /-- `Plainfield` is for the other words. -/
  moved : (S.layout.pie = true ∨ S.layout.shared = true) ∨ ∃ a, Library look Ready S n a
  found : S.layout.applied_symbolic_word S.obj S.resolution S.job (UScalar.cast .Usize n) = ok loaded

/-- Its effect: the word has the address, unless the loader finds it. -/
def Pointer.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (n : Std.U32) (k : Std.Usize) (w : Std.U64) (loaded : Bool) : Effect :=
  ⟨m,false,(k.val,8),fun u => loaded = false → Field (known S r 1#u32 n k w (.whole .address 8 .wrap)) 0 old u⟩

/-- **Bald writes the word, and the claim accepts it** if the loader does its part (`Held.pointers`). -/
theorem Pointer.handled {loaded : Bool} (h : Pointer look Ready S old.length r n k w loaded) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Pointer.effect S old (rank rs j) r n k w loaded) := by
  have told : Says r 1#u32 n k := ⟨h.info,h.offset,by decide⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have code : (row r).code = 1 := code
  have goes {l : L} (ready : Ready l) : Apply.Goes M look l S r 1#u32 n k (UScalar.hcast .I64 w) r.r_addend := h.symbol.goes ready settled zero told
  have room := h.room
  refine { loud := loud_, record := rfl, next := nofun, some_ := Nat.succ_pos _, word := fun _ => by rw [offset]; rfl, step := fun i i' is next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · cases loaded with
    | true =>
      have one := pointer_step (M := M) (D := D) (I := I) (relas := relas) (old := old) (m := rank rs j) (j := i') (table i is) settled.guard ((show 1#u32 = bald_elf_types.R_X86_64_64 by simp [bald_elf_types.R_X86_64_64]) ▸ goes ready) ⟨_,h.found⟩ (by rw [next,is]; rfl) room
      exact { one with local_ := fun _ _ _ _ => nofun, run := fun s big size same => by obtain ⟨r,u,a,b,c,_,d⟩ := one.run s big size same; exact ⟨r,u,a,b,c,nofun,d⟩ }
    | false =>
      have one := goes_step (M := M) (D := D) (I := I) (relas := relas) (old := old) (m := rank rs j) (j := i') (x := known S r 1#u32 n k w (.whole .address 8 .wrap)) 0 (table i is) settled.guard rfl (goes ready)
        (fun s _ _ => (by rw [show (known S r 1#u32 n k w (.whole .address 8 .wrap)).type.val = 1 from rfl]; exact ⟨h.found,Apply.Is.unsigned w⟩)) (place_of zero ..) (by simp [Rule.holds,known,Rule.whole,CoreLink.Patch.Fit.within]) (by rw [next,is]; rfl) (Nat.zero_le _) room
      exact { one with local_ := fun a b c d _ => one.local_ a b c (d rfl), run := fun s big size same => by obtain ⟨r,u,a,b,c,d,e⟩ := one.run s big size same; exact ⟨r,u,a,b,c,fun _ => d,e⟩ }
  intro c keeps i p u start held _ row_ _ _ clear
  refine ⟨?_,fun mark => absurd ((told.quiet (by decide) ..).symm.trans mark) (by decide)⟩
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have points := held.pointers r mem code (h.moved.imp (fun moved => ⟨code,fun ⟨fixed,_⟩ => by obtain ⟨a,b⟩ := held.fixed.mp fixed; rw [a,b] at moved; simp at moved⟩) fun ⟨a,own⟩ => ⟨n,a,symbol,.inl own⟩)
  exact pointer_right (by rw [there]; exact code) (by rw [there]; exact offset) held.near (by rw [held.same]; exact room) (by rw [there]; rw [← offset]; exact points) _

#print axioms Plainfield.handled
#print axioms Called.handled
#print axioms Direct.handled
#print axioms Kept.handled
#print axioms Pointer.handled
end Steps
