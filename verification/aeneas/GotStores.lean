import OutputContentTables
import GotWords
import Straight

/-! Which numbers Bald stores in the words of the GOT (`got::Slots::stored` in `bald-output-content-tables`), and which words it leaves to the loader, on every architecture. For
x86-64, the words that need no loader then hold what the claim about whole links asks for (`GotWords`). -/
open Aeneas Aeneas.Std Result bald_output_content_tables bald_output_content_tables.bald_got_key bald_output_content_tables.bald_got_types
namespace GotStores
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Slots (σ : Type) [Foreign σ] [Calls σ] := got.Slots (σ := σ)

/-- Bald stores `first` in the first word of the entry and `second` in the next. It leaves a word without a number alone. -/
def Gives (s : Slots σ) (entry : GotEntry) (first second : Option Std.U64) : Prop := s.stored entry = ok (.Ok (Array.make 2#usize [first,second]))

theorem index {α : Type} {l : Slice α} {i : Std.U32} {x : α} (h : l.val[i.val]? = some x) : l.index_usize (UScalar.cast .Usize i) = ok x := by
  have same : (UScalar.cast .Usize i : Std.Usize).val = i.val := by simp
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨y,run,at_⟩ := Straight.result (Slice.index_usize_spec l (UScalar.cast .Usize i) (by rw [same]; exact lt))
  rw [run]
  simp_all

theorem index_vec {α : Type} {l : alloc.vec.Vec α} {i : Std.U32} {x : α} (h : l.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) l (UScalar.cast .Usize i) = ok x := by
  have same : (UScalar.cast .Usize i : Std.Usize).val = i.val := by simp
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨y,run,at_⟩ := Straight.result (alloc.vec.Vec.index_usize_spec l (UScalar.cast .Usize i) (by rw [same]; exact lt))
  rw [alloc.vec.Vec.index_slice_index,run]
  simp_all

/-- One of the low bits of a name's flags. -/
theorem bit (flags : Std.U8) : (flags &&& 1#u8 = 0#u8 ↔ flags.val.testBit 0 = false) ∧ (flags &&& 4#u8 = 0#u8 ↔ flags.val.testBit 2 = false) := by
  have : ∀ b : BitVec 8, (b &&& 1#8 = 0#8 ↔ b.toNat.testBit 0 = false) ∧ (b &&& 4#8 = 0#8 ↔ b.toNat.testBit 2 = false) := by decide +kernel
  rw [UScalar.eq_equiv_bv_eq,UScalar.eq_equiv_bv_eq]
  exact this flags.bv

/-! ## What Bald looks up -/

/-- The address of a target, which must be defined. -/
def Address (s : Slots σ) (value : Std.U64) : GotTarget → Prop
  | .Global g => ∃ called, s.resolution.globals.val[g.val]? = some called ∧ called.def ≠ .DeferredUndef ∧ s.resolution.values.get g = ok value
  | .Local f i => ∃ values : Slice Std.U64, s.symbols.val[f.val]? = some values ∧ values.val[i.val]? = some value

/-- Whether the loader writes the address of a target, by a relocation with its called (`imports`) or, in a file that moves (`relative`), with an address of this file. -/
def Filled (s : Slots σ) (fills : Bool) : GotTarget → Prop
  | .Global g => match s.filled with
    | none => fills = false
    | some f => ∃ import_ flags, f.imports.contains g = ok import_ ∧ s.flags.val[g.val]? = some flags ∧ fills = (import_ || f.relative && flags.val.testBit 2)
  | .Local f i => match s.filled with
    | none => fills = false
    | some w => ∃ file symbol, s.files.val[f.val]? = some file ∧ file.symbols.val[i.val]? = some symbol ∧
        fills = (w.relative && symbol.st_shndx.val != 0xfff1 && symbol.st_shndx.val != 0)

/-- What a thread-local entry is for. -/
def Is (s : Slots σ) (v : words.Variable) : GotTarget → Prop
  | .Global g => ∃ flags, s.flags.val[g.val]? = some flags ∧ if flags.val.testBit 0 then v = .Bound else
      ∃ called, s.resolution.globals.val[g.val]? = some called ∧ match called.def with
        | .WeakUndef => v = .Missing
        | _ => ∃ value, v = .Own value ∧ Address s value (.Global g)
  | .Local f i => ∃ value, v = .Own value ∧ Address s value (.Local f i)

/-- What the quick way stores in a file where the loader fills nothing. -/
theorem value {s : Slots σ} {t : GotTarget} {n : Std.U64} (h : Address s n t) : s.value t = ok (.Ok n) := by
  cases t with
  | Global g =>
    obtain ⟨called,at_,defined,is⟩ := h
    have at_ := index_vec at_
    simp only [got.Slots.value,bald_input_types.GlobalId.index,bind_ok,at_,is]
    cases d : called.def <;>
      simp_all [bald_resolve_types.Global.value,core.bool.Bool.then,
        bald_resolve_types.Global.value.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once,bald_input_types.SymbolValue.resolved_value]
  | Local f i =>
    obtain ⟨values,list,get⟩ := h
    have list := index list
    have get := index get
    simp [got.Slots.value,bald_input_types.FileId.index,bald_input_types.SymbolId.index,list,get,bald_input_types.SymbolValue.resolved_value]

theorem fills {s : Slots σ} {t : GotTarget} {b : Bool} (h : Filled s b t) : s.loader_fills t = ok b := by
  have four : bald_reloc_scan.GF_BASE_REL = ok 4#u8 := by unfold bald_reloc_scan.GF_BASE_REL; rfl
  unfold got.Slots.loader_fills
  cases t with
  | Global g =>
    unfold Filled at h
    cases f : s.filled with
    | none => simp_all
    | some f' =>
      simp only [f] at h
      obtain ⟨import_,flags,contains,flag,rfl⟩ := h
      have flag := index flag
      cases import_ <;> cases r : f'.relative <;> cases b : flags.val.testBit 2 <;>
        simp [contains,r,bald_input_types.GlobalId.index,lift,flag,four,(bit flags).2,b]
  | Local f i =>
    unfold Filled at h
    cases w : s.filled with
    | none => simp_all
    | some w' =>
      simp only [w] at h
      obtain ⟨file,symbol,at_,row,rfl⟩ := h
      have at_ := index at_
      have row := index row
      have abs : bald_elf_abi.Sym.is_abs symbol = ok (decide (symbol.st_shndx.val = 0xfff1)) := by
        simp [bald_elf_abi.Sym.is_abs,bald_elf_abi.SHN_ABS,UScalar.eq_equiv]
      have undef : bald_elf_abi.Sym.is_undef symbol = ok (decide (symbol.st_shndx.val = 0)) := by
        simp [bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,UScalar.eq_equiv]
      by_cases one : symbol.st_shndx.val = 0xfff1 <;> by_cases two : symbol.st_shndx.val = 0 <;> cases r : w'.relative <;>
        simp [bald_input_types.FileId.index,bald_input_types.SymbolId.index,at_,row,r,abs,undef,one,two]

theorem variable_ {s : Slots σ} {t : GotTarget} {v : words.Variable} (h : Is s v t) : s.variable t = ok (.Ok v) := by
  have one : bald_reloc_scan.GF_INTERPOSABLE = ok 1#u8 := by unfold bald_reloc_scan.GF_INTERPOSABLE; rfl
  unfold got.Slots.variable
  cases t with
  | Local f i =>
    obtain ⟨n,rfl,h⟩ := h
    simp [value h,core.result.Result.Insts.CoreOpsTry.branch]
  | Global g =>
    obtain ⟨flags,flag,h⟩ := h
    have flag := index flag
    have set : (flags &&& 1#u8 != 0#u8) = flags.val.testBit 0 := by
      have := (bit flags).1
      cases b : flags.val.testBit 0 <;> simp_all only [bne_iff_ne,bne_eq_false_iff_eq,iff_true,iff_false,ne_eq,not_false_eq_true,Bool.true_eq_false]
    simp only [bald_input_types.GlobalId.index,lift,bind_ok,flag,one,set]
    cases b : flags.val.testBit 0 with
    | true =>
      simp only [b,ite_true] at h
      simp [h]
    | false =>
      simp only [b,Bool.false_eq_true,ite_false] at h
      obtain ⟨called,at_,h⟩ := h
      have at_ := index_vec at_
      cases d : called.def <;> simp only [d] at h <;>
        first
        | (subst h; simp [at_,d])
        | (obtain ⟨n,rfl,h⟩ := h; simp [at_,d,value h,core.result.Result.Insts.CoreOpsTry.branch])

/-! ## Addresses -/

/-- The entry has an address, perhaps with an addend. -/
def IsAddress : GotEntry → Prop
  | .Addr _ | .AddrAt _ _ => True
  | _ => False

/-- The number for the address of a target, which the quick ways to write many such words use, too. -/
theorem target {s : Slots σ} {t : GotTarget} {addend : Std.I64} {n : Std.U64} {b : Bool} {merged : Option Std.U64} (untagged : s.tags = none) (at_ : Address s n t)
    (filled : Filled s b t) (pieces : addend ≠ 0#i64 → bald_reloc.merged_got_value s.files s.placements s.merged (t,addend) = ok (.Ok merged)) (plain : addend = 0#i64 → merged = none) :
    s.address t addend = ok (.Ok (if b then none else some (merged.getD (core.num.U64.wrapping_add n (IScalar.hcast .U64 addend))))) := by
  by_cases z : addend = 0#i64
  · cases plain z
    cases b <;> simp [got.Slots.address,got.Slots.tagged_size,untagged,core.option.Try.branch,core.option.FromResidual.from_residual,fills filled,z,value at_,lift,
      core.result.Result.Insts.CoreOpsTry.branch]
  · have pieces := pieces z
    cases b <;> cases merged <;> simp [got.Slots.address,got.Slots.tagged_size,untagged,core.option.Try.branch,core.option.FromResidual.from_residual,fills filled,z,value at_,lift,
      pieces,core.result.Result.Insts.CoreOpsTry.branch]

/-- **A word for an address gets the address of its target**, unless the loader writes it. With an addend it can be a place in a merged section. -/
theorem address {s : Slots σ} {entry : GotEntry} {t : GotTarget} {addend : Std.I64} {n : Std.U64} {b : Bool} {merged : Option Std.U64} (kind : IsAddress entry)
    (slot : s.table.address_entry entry = ok (some (t,addend))) (untagged : s.tags = none) (at_ : Address s n t) (filled : Filled s b t)
    (pieces : addend ≠ 0#i64 → bald_reloc.merged_got_value s.files s.placements s.merged (t,addend) = ok (.Ok merged)) (plain : addend = 0#i64 → merged = none) :
    Gives s entry (if b then none else some (merged.getD (core.num.U64.wrapping_add n (IScalar.hcast .U64 addend)))) none := by
  have run := target untagged at_ filled pieces plain
  unfold Gives got.Slots.stored
  cases entry <;> first | exact kind.elim | simp [slot,run,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch]

/-! ## Thread-local variables -/

/-- The number that belongs in a word, plus `addend`, if the loader doesn't write it. -/
def kept (w : words.Word) (addend : Std.I64) : Option Std.U64 := match w with
  | .Stored n => some (U64.wrapping_add_signed n addend)
  | .Loaded _ _ => none

theorem number (w : words.Word) (addend : Std.I64) : got.number w addend = ok (kept w addend) := by
  cases w <;> simp [got.number,kept,lift]

theorem first_ {α : Type} (x y : α) : Array.index_usize (Array.make 2#usize [x,y]) 0#usize = ok x := by simp [Array.index_usize,Array.make]
theorem second_ {α : Type} (x y : α) : Array.index_usize (Array.make 2#usize [x,y]) 1#usize = ok y := by simp [Array.index_usize,Array.make]

def IsOffset : GotEntry → Prop
  | .TpOff _ | .TpOffAt _ _ => True
  | _ => False

def IsBlock : GotEntry → Prop
  | .DtpOff _ | .DtpOffAt _ _ => True
  | _ => False

/-- **The distance from the thread pointer**, in a program. -/
theorem offset {s : Slots σ} {entry : GotEntry} {t : GotTarget} {addend : Std.I64} {v : words.Variable} {w : words.Word} (kind : IsOffset entry)
    (slot : s.table.tpoff_entry entry = ok (some (t,addend))) (is : Is s v t) (program : s.module.shared = false) (word : s.module.thread_offset v = ok w) :
    Gives s entry (kept w addend) none := by
  unfold Gives got.Slots.stored
  cases entry <;> first | exact kind.elim |
    simp [slot,program,variable_ is,word,number,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch]

/-- The opposite number. -/
theorem opposite (n : Std.U64) : core.num.U64.wrapping_neg n = ok (core.num.U64.wrapping_sub 0#u64 n) := by
  change ok (⟨-n.bv⟩ : Std.U64) = _
  congr 1

/-- The same distance with the other sign, for i386. -/
theorem negated {s : Slots σ} {t : GotTarget} {v : words.Variable} {w : words.Word} (is : Is s v t) (program : s.module.shared = false)
    (word : s.module.thread_offset v = ok w) : Gives s (.NegTpOff t) (match w with | .Stored n => some (core.num.U64.wrapping_sub 0#u64 n) | .Loaded _ _ => none) none := by
  unfold Gives got.Slots.stored
  cases w <;> simp [program,variable_ is,word,opposite,core.result.Result.Insts.CoreOpsTry.branch]

/-- **The place in the block of the module.** -/
theorem block {s : Slots σ} {entry : GotEntry} {t : GotTarget} {addend : Std.I64} {v : words.Variable} {x y : words.Word} (kind : IsBlock entry)
    (slot : s.table.dtpoff_entry entry = ok (some (t,addend))) (is : Is s v t) (words_ : s.module.index v = ok (Array.make 2#usize [x,y])) :
    Gives s entry (kept y addend) none := by
  unfold Gives got.Slots.stored
  cases entry <;> first | exact kind.elim |
    simp [slot,variable_ is,words_,second_,number,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch]

/-- **The module and the place in its block.** -/
theorem pair {s : Slots σ} {t : GotTarget} {v : words.Variable} {x y : words.Word} (is : Is s v t) (words_ : s.module.index v = ok (Array.make 2#usize [x,y])) :
    Gives s (.TlsIndex t) (kept x 0#i64) (kept y 0#i64) := by
  unfold Gives got.Slots.stored
  simp [variable_ is,words_,first_,second_,number,core.result.Result.Insts.CoreOpsTry.branch]

/-- **This module alone.** -/
theorem single {s : Slots σ} {x : words.Word} (word : s.module.number = ok x) : Gives s .TlsLdIndex (kept x 0#i64) none := by
  unfold Gives got.Slots.stored
  simp [word,number]

/-- The words that the loader always writes, or another writer: descriptors, signed addresses, and the distances from the thread pointer in a library. -/
def Left (s : Slots σ) : GotEntry → Prop
  | .TlsDesc _ | .AuthAddr _ | .AuthTlsDesc _ => True
  | .TpOff _ | .TpOffAt _ _ | .NegTpOff _ => s.module.shared = true
  | _ => False

theorem left {s : Slots σ} {entry : GotEntry} (h : Left s entry) : Gives s entry none none := by
  unfold Gives got.Slots.stored
  cases entry <;> simp_all [Left]

/-! ## What the words then hold

For x86-64, in a file at a fixed address. `Put` says that the number is in the file and that nothing changes it. -/
open SystemLink.Meaning SystemLink.Stages GotWords

theorem plus_zero (n : Std.U64) : core.num.U64.wrapping_add n (IScalar.hcast .U64 0#i64) = n := by
  apply UScalar.eq_of_val_eq
  have := n.hBounds
  simp

/-- The words at `a` and after it have the numbers that Bald stores. -/
def Put (s : Slots σ) (c : Case) (entry : GotEntry) (a : Nat) : Prop :=
  ∀ first second, Gives s entry first second → (∀ n, first = some n → Stays c a n.val) ∧ ∀ n, second = some n → Stays c (a+8) n.val

theorem gives_same {s : Slots σ} {entry : GotEntry} {x y x' y' : Option Std.U64} (one : Gives s entry x y) (two : Gives s entry x' y') : x = x' ∧ y = y' := by
  have same := one.symm.trans two
  simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at same
  have same := congrArg (·.val) same
  simp only [Array.make] at same
  obtain ⟨rfl,rfl,_⟩ := same
  exact ⟨rfl,rfl⟩

theorem put_of {s : Slots σ} {c : Case} {entry : GotEntry} {a : Nat} {x y : Option Std.U64} (gives : Gives s entry x y) (one : ∀ n, x = some n → Stays c a n.val)
    (two : ∀ n, y = some n → Stays c (a+8) n.val) : Put s c entry a := by
  intro x' y' gives'
  obtain ⟨rfl,rfl⟩ := gives_same gives gives'
  exact ⟨one,two⟩

/-- **The word of an address holds it.** -/
theorem address_held {s : Slots σ} {c : Case} {k : SystemLink.Key} {a : Nat} {t : GotTarget} {n : Std.U64} (untagged : s.tags = none) (at_ : Address s n t)
    (filled : Filled s false t) (put : Put s c (.Addr t) a) (machine : c.view.machine = .x86) (fixed : c.view.kind = 2) (stands : c.stands k n.val 0 true = true)
    (known : c.place k = .missing → n.val = 0 ∧ (c.dynamic k = false ∨ c.absent k = true)) : Spots.holds c .address k a = true := by
  have gives := address (entry := .Addr t) (merged := none) trivial (by rfl) untagged at_ filled (fun h => (h rfl).elim) (fun _ => rfl)
  simp only [Bool.false_eq_true,ite_false,Option.getD_none,plus_zero] at gives
  exact address_stored machine fixed ((put _ _ gives).1 _ rfl) n.hBounds stands known

/-- The program's block of thread-local variables, whose thread pointer Bald knows. -/
structure Program (s : Slots σ) (c : Case) : Prop where
  machine : c.view.machine = .x86
  program : c.shared = false
  shared : s.module.shared = false
  numbered : s.module.numbered = false
  start : c.block.1 = s.module.start.val
  thread : c.block.2 = s.module.thread.val
  bias : s.module.bias.val = 0

/-- The variable is the one of the name. -/
def Names (c : Case) (k : SystemLink.Key) : words.Variable → Prop
  | .Bound => False
  | .Own address => c.owns k address.val 0 = true
  | .Missing => c.place k = .missing

theorem sub (x y : Std.U64) : (core.num.U64.wrapping_sub x y).val = (x.val+2^64-y.val) % 2^64 := by
  rw [core.num.U64.wrapping_sub_val_eq]
  simp only [UScalar.size,UScalarTy.numBits]
  have : x.val < 2^64 := x.hBounds
  have : y.val < 2^64 := y.hBounds
  omega

theorem kept_zero (n : Std.U64) : kept (.Stored n) 0#i64 = some n := by
  simp only [kept,Option.some.injEq]
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  exact (UScalar.wrapping_add_signed_bv_eq n 0#i64).trans (by simp)

/-- **The word of a distance holds the one of the variable.** -/
theorem offset_held {s : Slots σ} {c : Case} {k : SystemLink.Key} {a : Nat} {t : GotTarget} {v : words.Variable} (of : Program s c) (is : Is s v t) (names : Names c k v)
    (put : Put s c (.TpOff t) a) : Spots.holds c .threadOffset k a = true := by
  have gives {w : words.Word} := offset (entry := .TpOff t) (w := w) trivial (by rfl) is of.shared
  cases v with
  | Bound => exact names.elim
  | Own address =>
    have gives := gives (by simp [words.Module.thread_offset,of.shared,lift]; rfl)
    rw [kept_zero] at gives
    refine thread_stored of.machine of.program ((put _ _ gives).1 _ rfl) (owns_wrap ?_ names)
    rw [sub,of.thread]
    have : s.module.thread.val < 2^64 := s.module.thread.hBounds
    omega
  | Missing =>
    have gives := gives (by simp [words.Module.thread_offset,of.shared]; rfl)
    rw [kept_zero] at gives
    exact thread_stored of.machine of.program ((put _ _ gives).1 _ rfl) (owns_missing names)

/-- **The words of a pair hold the number of the module and the place of the variable.** -/
theorem pair_held {s : Slots σ} {c : Case} {k : SystemLink.Key} {a : Nat} {t : GotTarget} {v : words.Variable} (of : Program s c) (is : Is s v t) (names : Names c k v)
    (put : Put s c (.TlsIndex t) a) : Spots.holds c .general k a = true := by
  have gives {x y : words.Word} := pair (x := x) (y := y) is
  have one : (1#u64 : Std.U64).val = 1 := rfl
  cases v with
  | Bound => exact names.elim
  | Own address =>
    have gives := gives (by simp [words.Module.index,words.Module.number,of.numbered,lift]; rfl)
    rw [kept_zero,kept_zero] at gives
    obtain ⟨x,y⟩ := put _ _ gives
    refine general_own of.machine (.inr ⟨of.program,one ▸ x _ rfl⟩) (y _ rfl) (owns_wrap ?_ names)
    rw [sub,sub,of.bias,of.start]
    have : s.module.start.val < 2^64 := s.module.start.hBounds
    omega
  | Missing =>
    have gives := gives (by simp [words.Module.index,words.Module.number,of.numbered,lift]; rfl)
    rw [kept_zero,kept_zero] at gives
    obtain ⟨x,y⟩ := put _ _ gives
    exact general_own of.machine (.inr ⟨of.program,one ▸ x _ rfl⟩) (y _ rfl) (owns_missing names)

#print axioms value
#print axioms target
#print axioms address
#print axioms offset
#print axioms negated
#print axioms block
#print axioms pair
#print axioms single
#print axioms left
#print axioms address_held
#print axioms offset_held
#print axioms pair_held
end GotStores
