import OutputDynRecords
import Straight

/-! Which relocations Bald writes for the thread-local entries of the GOT (`tls::Slots::records`), on every architecture: for each kind of entry the symbol, the type and the addend
of each one. The first is for the first word of the entry and the second for the next word. -/
-- `looked` is for both overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_dyn_records bald_output_dyn_records.bald_got_key bald_output_dyn_records.bald_got_types
namespace TlsRecords
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Slots (σ : Type) [Foreign σ] [Calls σ] := tls.Slots (σ := σ)

/-- Where a variable is: the loader finds it by the dynamic symbol `row`, or it is in this file at `address`. -/
inductive Place where
  | found (row : Std.U32)
  | here (address : Std.U64)

/-- What Bald looks up for the target of an entry. -/
def At (s : Slots σ) (t : GotTarget) : Place → Prop
  | .found row => bald_reloc.got_target_dynsym t s.flags s.dynsyms = ok (some row)
  | .here address => bald_reloc.got_target_dynsym t s.flags s.dynsyms = ok none ∧ bald_reloc.got_target_value t s.resolution s.symbols = ok address

/-- A relocation of this type: the symbol is in the upper half of the field, and zero for a variable of this file. -/
def relocation (p : Place) (kind : Std.U32) (addend : Std.I64) : Nat × Int :=
  ((match p with | .found row => row.val*2^32 | .here _ => 0)+kind.val,addend.val)

/-- The distance of an address from the start of the module's block. -/
def distance (s : Slots σ) (address : Std.U64) : Std.U64 := core.num.U64.wrapping_sub address s.module.start

/-- Bald writes these relocations, the first for the first word of the entry and the second for the next. -/
def Gives (r : Result (core.result.Result (Array (Option tls.Record) 2#usize) anyhow.Error)) (first second : Option (Nat × Int)) : Prop :=
  ∃ x y : Option tls.Record, r = ok (.Ok (Array.make 2#usize [x,y])) ∧ x.map (fun x => (x.info.val,x.addend.val)) = first ∧ y.map (fun x => (x.info.val,x.addend.val)) = second

/-- A 32-bit number in 64 bits. -/
abbrev long (n : Std.U32) : Std.U64 := core.convert.num.FromU64U32.from n

theorem long_val (n : Std.U32) : (long n).val = n.val := by simp [long]

def symbol : Place → Std.U64
  | .found row => ⟨(long row).bv <<< 32⟩
  | .here _ => 0#u64

def known : Place → words.Variable
  | .found _ => .Bound
  | .here address => .Own address

theorem looked {s : Slots σ} {t : GotTarget} {p : Place} (h : At s t p) : s.variable t = ok (symbol p,known p) := by
  cases p with
  | here address => simp [tls.Slots.variable,h.1,h.2,symbol,known]
  | found row =>
    have h : bald_reloc.got_target_dynsym t s.flags s.dynsyms = ok (some row) := h
    have run : long row <<< 32#i32 = ok (symbol (.found row)) := Straight.shl (long row) 32#i32 ⟨by decide,by decide⟩
    -- Without overflow checks the shift is another function.
    have wrapped : (long row).wrapping_shl (IScalar.hcast .U32 32#i32) = symbol (.found row) := Straight.shlU64 (long row) 32#i32 ⟨by decide,by decide⟩
    simp only [tls.Slots.variable,h,bald_input_types.DynamicSymbolId.get,lift,bind_ok,run,wrapped,known]

theorem field (p : Place) (kind : Std.U32) : (symbol p ||| long kind).val = (match p with | .found row => row.val*2^32 | .here _ => 0)+kind.val := by
  have low := kind.hBounds
  cases p with
  | here address => simp [symbol,long]
  | found row =>
    have high := row.hBounds
    have low : kind.val < 2^32 := by scalar_tac
    have high : row.val < 2^32 := by scalar_tac
    have shifted : (symbol (.found row)).val = row.val <<< 32 := by
      change ((long row).bv <<< 32).toNat = _
      rw [BitVec.toNat_shiftLeft,show (long row).bv.toNat = row.val from long_val row]
      refine Nat.mod_eq_of_lt ?_
      rw [Nat.shiftLeft_eq]
      omega
    rw [UScalar.val_or,shifted,long_val,← Nat.shiftLeft_add_eq_or_of_lt low,Nat.shiftLeft_eq]

theorem loaded (s : Slots σ) (p : Place) (base : words.Base) (place : Std.U64) (addend : Std.I64) :
    ∃ r, s.record (symbol p) (.Loaded base place) addend = ok (some r) ∧
      (r.info.val,r.addend.val) = relocation p (match base with | .Thread => s.kinds.thread | .Module => s.kinds.module | .Block => s.kinds.block)
        (core.num.I64.wrapping_add (UScalar.hcast .I64 place) addend) := by
  cases base
  · exact ⟨⟨symbol p ||| long s.kinds.thread,_⟩,by simp [tls.Slots.record,lift]; rfl,by simp only [relocation,field]⟩
  · exact ⟨⟨symbol p ||| long s.kinds.module,_⟩,by simp [tls.Slots.record,lift]; rfl,by simp only [relocation,field]⟩
  · exact ⟨⟨symbol p ||| long s.kinds.block,_⟩,by simp [tls.Slots.record,lift]; rfl,by simp only [relocation,field]⟩

/-- What a word needs, for its addend `a`. -/
def expected (s : Slots σ) (p : Place) (a : Std.I64) : words.Word → Option (Nat × Int)
  | .Stored _ => none
  | .Loaded base place => some (relocation p (match base with | .Thread => s.kinds.thread | .Module => s.kinds.module | .Block => s.kinds.block)
      (core.num.I64.wrapping_add (UScalar.hcast .I64 place) a))

theorem recorded (s : Slots σ) (p : Place) (w : words.Word) (a : Std.I64) :
    ∃ r, s.record (symbol p) w a = ok r ∧ r.map (fun x => (x.info.val,x.addend.val)) = expected s p a w := by
  cases w with
  | Stored n => exact ⟨none,by simp [tls.Slots.record],rfl⟩
  | Loaded base place =>
    obtain ⟨r,run,value⟩ := loaded s p base place a
    exact ⟨some r,run,by rw [Option.map_some,value]; rfl⟩

theorem zero_add (a : Std.I64) : core.num.I64.wrapping_add (UScalar.hcast .I64 0#u64) a = a := by
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  change (0 : BitVec 64)+a.bv = a.bv
  simp

theorem add_zero (n : Std.U64) : core.num.I64.wrapping_add (UScalar.hcast .I64 n) 0#i64 = UScalar.hcast .I64 n := by
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  exact BitVec.add_zero _

theorem first_ {α : Type} (x y : α) : Array.index_usize (Array.make 2#usize [x,y]) 0#usize = ok x := by simp [Array.index_usize,Array.make]
theorem second_ {α : Type} (x y : α) : Array.index_usize (Array.make 2#usize [x,y]) 1#usize = ok y := by simp [Array.index_usize,Array.make]

/-- One word, which `m` returns. -/
theorem gives_one {s : Slots σ} {entry : GotEntry} {p : Place} {m : Result words.Word} {a : Std.I64}
    (run : s.records entry = (do let w ← m; let o ← s.record (symbol p) w a; ok (.Ok (Array.make 2#usize [o,none])))) {w : words.Word} (get : m = ok w) :
    Gives (s.records entry) (expected s p a w) none := by
  obtain ⟨r,is,value⟩ := recorded s p w a
  exact ⟨r,none,by simp only [run,get,bind_ok,is],value,rfl⟩

/-- **The distance of a variable from the thread pointer.** The loader finds it by name, and in a shared library it adds the place of the block to the distance
from there. A program knows the number. -/
theorem offset {s : Slots σ} {entry : GotEntry} {t : GotTarget} {a : Std.I64} {p : Place} (always : s.plt = false) (kind : (∃ t, entry = .TpOff t) ∨ ∃ f i, entry = .TpOffAt f i)
    (entry_ : s.got.tpoff_entry entry = ok (some (t,a))) (h : At s t p) :
    Gives (s.records entry) (match p with
      | .found _ => some (relocation p s.kinds.thread a)
      | .here address => if s.module.shared then some (relocation p s.kinds.thread (core.num.I64.wrapping_add (UScalar.hcast .I64 (distance s address)) a)) else none) none := by
  have run : s.records entry = (do
      let w ← s.module.thread_offset (known p)
      let o ← s.record (symbol p) w a
      ok (.Ok (Array.make 2#usize [o,none]))) := by
    rcases kind with ⟨t',rfl⟩ | ⟨f,i,rfl⟩ <;> simp [tls.Slots.records,always,entry_,looked h,core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,core.result.Result.Insts.CoreOpsTry.branch]
  cases p with
  | found row => simpa only [expected,zero_add] using gives_one run (w := .Loaded .Thread 0#u64) rfl
  | here address =>
    cases shared : s.module.shared with
    | true => exact gives_one run (w := .Loaded .Thread (distance s address)) (by simp [known,words.Module.thread_offset,shared,lift,distance])
    | false => exact gives_one run (w := .Stored (core.num.U64.wrapping_sub address s.module.thread)) (by simp [known,words.Module.thread_offset,shared,lift])

/-- The entry of i386 with the distance below the thread pointer. Its type adds the number that others subtract. -/
theorem negated {s : Slots σ} {t : GotTarget} {p : Place} (always : s.plt = false) (h : At s t p) :
    Gives (s.records (.NegTpOff t)) (match p with
      | .found _ => some (relocation p bald_elf_types.R_386_TLS_TPOFF32 0#i64)
      | .here address => if s.module.shared then some (relocation p bald_elf_types.R_386_TLS_TPOFF32 (UScalar.hcast .I64 (core.num.U64.wrapping_sub s.module.start address))) else none) none := by
  have some_ (n : Std.U64) : Gives (ok (.Ok (Array.make 2#usize [some ⟨symbol p ||| long bald_elf_types.R_386_TLS_TPOFF32,UScalar.hcast .I64 n⟩,none])))
      (some (relocation p bald_elf_types.R_386_TLS_TPOFF32 (UScalar.hcast .I64 n))) none := ⟨_,_,rfl,by simp only [Option.map_some,relocation,field],rfl⟩
  have run {n : Std.U64} (get : s.module.thread_offset (known p) = ok (.Loaded .Thread n)) : s.records (.NegTpOff t) =
      ok (.Ok (Array.make 2#usize [some ⟨symbol p ||| long bald_elf_types.R_386_TLS_TPOFF32,UScalar.hcast .I64 (⟨-n.bv⟩ : Std.U64)⟩,none])) := by
    simp [tls.Slots.records,always,looked h,get,lift,show core.num.U64.wrapping_neg n = ok (⟨-n.bv⟩ : Std.U64) from rfl]
  cases p with
  | found row =>
    rw [run (n := 0#u64) rfl]
    exact some_ 0#u64
  | here address =>
    cases shared : s.module.shared with
    | true =>
      have flip : (⟨-(distance s address).bv⟩ : Std.U64) = core.num.U64.wrapping_sub s.module.start address := by
        apply (UScalar.eq_equiv_bv_eq _ _).mpr
        change -(address.bv-s.module.start.bv) = s.module.start.bv-address.bv
        bv_omega
      rw [run (n := distance s address) (by simp [known,words.Module.thread_offset,shared,lift,distance]),flip]
      exact some_ _
    | false =>
      refine ⟨none,none,?_,rfl,rfl⟩
      simp [tls.Slots.records,always,looked h,known,words.Module.thread_offset,shared,lift]

/-- **The place of a variable in its module's block.** Only the loader knows it for a variable that it finds by name. -/
theorem block {s : Slots σ} {entry : GotEntry} {t : GotTarget} {a : Std.I64} {p : Place} (always : s.plt = false) (kind : (∃ t, entry = .DtpOff t) ∨ ∃ f i, entry = .DtpOffAt f i)
    (entry_ : s.got.dtpoff_entry entry = ok (some (t,a))) (h : At s t p) :
    Gives (s.records entry) (match p with | .found _ => some (relocation p s.kinds.block a) | .here _ => none) none := by
  have run : s.records entry = (do
      let w ← (do let v ← s.module.index (known p); Array.index_usize v 1#usize)
      let o ← s.record (symbol p) w a
      ok (.Ok (Array.make 2#usize [o,none]))) := by
    rcases kind with ⟨t',rfl⟩ | ⟨f,i,rfl⟩ <;> simp [tls.Slots.records,always,entry_,looked h,core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,core.result.Result.Insts.CoreOpsTry.branch]
  cases p with
  | found row => simpa only [expected,zero_add] using gives_one run (w := .Loaded .Block 0#u64) (by simp only [known,words.Module.index,bind_ok,second_])
  | here address =>
    refine gives_one run (w := .Stored (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub address s.module.start) s.module.bias)) ?_
    cases numbered : s.module.numbered <;> simp [known,words.Module.index,words.Module.number,numbered,lift,second_]

/-- **The module of a variable and its place in the block**, in two words. For a variable of this file the loader only gives the number of the module, and only
where it is not known to be one. -/
theorem pair {s : Slots σ} {t : GotTarget} {p : Place} (always : s.plt = false) (h : At s t p) :
    Gives (s.records (.TlsIndex t)) (match p with
      | .found _ => some (relocation p s.kinds.module 0#i64)
      | .here _ => if s.module.numbered then some (relocation p s.kinds.module 0#i64) else none)
      (match p with | .found _ => some (relocation p s.kinds.block 0#i64) | .here _ => none) := by
  have run : s.records (.TlsIndex t) = (do
      let v ← s.module.index (known p)
      let number ← Array.index_usize v 0#usize
      let place ← Array.index_usize v 1#usize
      let o ← s.record (symbol p) number 0#i64
      let o1 ← s.record (symbol p) place 0#i64
      ok (.Ok (Array.make 2#usize [o,o1]))) := by simp [tls.Slots.records,always,looked h]
  have two {x y : words.Word} (index : s.module.index (known p) = ok (Array.make 2#usize [x,y])) :
      Gives (s.records (.TlsIndex t)) (expected s p 0#i64 x) (expected s p 0#i64 y) := by
    obtain ⟨r,one,first⟩ := recorded s p x 0#i64
    obtain ⟨r',two,second⟩ := recorded s p y 0#i64
    exact ⟨r,r',by simp only [run,index,bind_ok,first_,second_,one,two],first,second⟩
  cases p with
  | found row => simpa only [expected,zero_add] using two (x := .Loaded .Module 0#u64) (y := .Loaded .Block 0#u64) rfl
  | here address =>
    cases numbered : s.module.numbered with
    | true =>
      simpa only [expected,zero_add,ite_true] using two (x := .Loaded .Module 0#u64) (y := .Stored (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub address s.module.start) s.module.bias))
        (by simp [known,words.Module.index,words.Module.number,numbered,lift])
    | false =>
      exact two (x := .Stored 1#u64) (y := .Stored (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub address s.module.start) s.module.bias))
        (by simp [known,words.Module.index,words.Module.number,numbered,lift])

/-- The number of this module. -/
theorem single {s : Slots σ} (always : s.plt = false) :
    Gives (s.records .TlsLdIndex) (if s.module.numbered then some (relocation (.here 0#u64) s.kinds.module 0#i64) else none) none := by
  have run : s.records .TlsLdIndex = (do
      let w ← s.module.number
      let o ← s.record (symbol (.here 0#u64)) w 0#i64
      ok (.Ok (Array.make 2#usize [o,none]))) := by simp [tls.Slots.records,always,symbol]
  cases numbered : s.module.numbered with
  | true => simpa only [expected,zero_add,ite_true] using gives_one run (w := .Loaded .Module 0#u64) (by simp [words.Module.number,numbered])
  | false => exact gives_one run (w := .Stored 1#u64) (by simp [words.Module.number,numbered])

/-- The addend of a descriptor. -/
def described (s : Slots σ) : Place → Std.U64
  | .found _ => 0#u64
  | .here address => distance s address

theorem descriptor_run {s : Slots σ} {t : GotTarget} {p : Place} (h : At s t p) (kind : Std.U32) :
    s.descriptor t kind = ok ⟨symbol p ||| long kind,UScalar.hcast .I64 (described s p)⟩ := by
  cases p <;> simp [tls.Slots.descriptor,looked h,known,words.Module.descriptor,lift,distance,described]

/-- **A descriptor**, whose two words the loader fills by one relocation. `plt` picks those with a table of their own, which the other round leaves out (`later`). -/
theorem descriptor {s : Slots σ} {t : GotTarget} {p : Place} (h : At s t p) (round : s.plt = true ∨ s.apart = false) :
    Gives (s.records (.TlsDesc t)) (some (relocation p s.kinds.descriptor (UScalar.hcast .I64 (described s p)))) none := by
  refine ⟨some ⟨symbol p ||| long s.kinds.descriptor,UScalar.hcast .I64 (described s p)⟩,none,?_,by simp only [Option.map_some,relocation,field],rfl⟩
  rcases round with round | round <;> cases plt : s.plt <;> simp_all [tls.Slots.records,descriptor_run h]

/-- The same for a descriptor with signed pointers, which only AArch64 has. -/
theorem signed {s : Slots σ} {t : GotTarget} {p : Place} (h : At s t p) (round : s.plt = false) :
    Gives (s.records (.AuthTlsDesc t)) (some (relocation p bald_aarch64_pauth.R_AARCH64_AUTH_TLSDESC (UScalar.hcast .I64 (described s p)))) none :=
  ⟨some ⟨symbol p ||| long bald_aarch64_pauth.R_AARCH64_AUTH_TLSDESC,UScalar.hcast .I64 (described s p)⟩,none,by simp [tls.Slots.records,round,descriptor_run h],by simp only [Option.map_some,relocation,field],rfl⟩

/-- Each descriptor gets its relocation in one of the two rounds. -/
theorem later {s : Slots σ} {t : GotTarget} (first : s.plt = false) (apart : s.apart = true) : Gives (s.records (.TlsDesc t)) none none :=
  ⟨none,none,by simp [tls.Slots.records,first,apart],rfl,rfl⟩

/-- Entries with addresses get none here, and in the round for descriptors only these get any. -/
theorem nothing {s : Slots σ} {entry : GotEntry} (kind : (∃ t, entry = .Addr t ∨ entry = .AuthAddr t) ∨ (∃ f i, entry = .AddrAt f i) ∨ s.plt = true ∧ ¬∃ t, entry = .TlsDesc t) :
    Gives (s.records entry) none none := by
  refine ⟨none,none,?_,rfl,rfl⟩
  rcases kind with ⟨t,rfl | rfl⟩ | ⟨f,i,rfl⟩ | ⟨plt,other⟩
  · cases plt : s.plt <;> simp [tls.Slots.records,plt]
  · cases plt : s.plt <;> simp [tls.Slots.records,plt]
  · cases plt : s.plt <;> simp [tls.Slots.records,plt]
  · cases entry <;> first | exact absurd ⟨_,rfl⟩ other | simp [tls.Slots.records,plt]

#print axioms offset
#print axioms negated
#print axioms block
#print axioms pair
#print axioms single
#print axioms descriptor
#print axioms signed
#print axioms later
#print axioms nothing
end TlsRecords
