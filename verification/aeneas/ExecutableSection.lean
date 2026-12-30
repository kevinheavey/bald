import SectionTable
import FieldPlaces
import GotWords
import ContentsStage
import ApplyRow
import ApplyFields
import ApplyTlsSlot

/-! A section of an executable, from Bald's table of relocations to what the claim says about the section. Each record has a turn that the claim accepts (`Handled`): `ExecutableKinds` has them.
Everything else is about the section as a whole (`Held`). -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace Steps
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8} {l : L}

/-- What the loop has for a weak symbol that is missing: no import that a loader would fill in, and no entry in the PLT. -/
structure Empty (S : Section (σ := σ)) (n : Std.U32) : Prop where
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.DISCARDED = 0#u8
  forced : ∀ t, bald_output_apply_routing.forced_import_field S.obj S.resolution S.layout S.job n t = ok false
  /-- Calls go to address zero, too. -/
  weak : ∀ t, (if S.weak_calls then row.Section.weak_call S t n else ok 0#i64) = ok 0#i64
  call : bald_output_apply_routing.plt_address S.obj S.resolution S.layout S.job (UScalar.cast .Usize n) = ok none

/-- Bald's table has this address for the symbol. It is zero for a weak one that is missing, and also for one of a library that no call goes to. The symbol can be thread-local, but not in a merged section. -/
structure Valued (look : Lookups L) (l : L) (S : Section (σ := σ)) (n : Std.U32) (w : Std.U64) : Prop where
  value : S.values.val[n.val]? = some w
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.MERGE = 0#u8 ∧ f &&& bald_input_types.symbol_flags.DEFERRED = 0#u8
  own : look.merges l (UScalar.cast .Usize n) = ok false
  empty : w = 0#u64 → Empty S n

/-- A library has the symbol, and the file has no address for it. A call goes to `a`, its entry of the PLT. -/
structure Library (look : Lookups L) (l : L) (S : Section (σ := σ)) (n : Std.U32) (a : Std.U64) : Prop where
  value : S.values.val[n.val]? = some 0#u64
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.MERGE = 0#u8 ∧ f &&& bald_input_types.symbol_flags.DEFERRED = 0#u8 ∧ f &&& bald_input_types.symbol_flags.DISCARDED = 0#u8
  own : look.merges l (UScalar.cast .Usize n) = ok false
  forced : ∀ t, bald_output_apply_routing.forced_import_field S.obj S.resolution S.layout S.job n t = ok false
  call : ∀ t, (if S.weak_calls then row.Section.weak_call S t n else ok 0#i64) = ok (UScalar.hcast .I64 (if t = 4#u32 then a else 0#u64))

theorem Library.none {n : Std.U32} {a : Std.U64} (h : Library look l S n a) (alone : S.weak_calls = false) : a = 0#u64 := by
  have := h.call 4#u32
  rw [alone] at this
  have same : (0#i64 : Std.I64) = UScalar.hcast .I64 a := by simpa using this
  have bits : (0 : BitVec 64) = a.bv.setWidth 64 := congrArg IScalar.bv same
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using bits.symm)

/-- What a relocation of type `t` counts from: the address of the symbol, or for a symbol of a library its entry of the PLT or zero. -/
inductive Operand (look : Lookups L) (l : L) (S : Section (σ := σ)) (n t : Std.U32) : Std.U64 → Prop
  | own {w} (h : Valued look l S n w) : Operand look l S n t w
  | library {a} (h : Library look l S n a) : Operand look l S n t (if t = 4#u32 then a else 0#u64)

/-- The relocations for which Bald can change an instruction. -/
def rewrites (code : Nat) : Bool := [9,19,20,22,34,35,41,42,43,44,45,50].contains code

/-- The word of the GOT for the address of the symbol is at `a`, in Bald's table. -/
def Word (S : Section (σ := σ)) (n : Std.U32) (a : Nat) : Prop := a < 2^64 ∧ ∃ r t k v b, Apply.Slotted (Apply.input S r t n k v b) a

/-- The same for the offset of a variable of a library from the thread pointer. -/
def ThreadWord (S : Section (σ := σ)) (n : Std.U32) (a : Nat) : Prop := a < 2^64 ∧ ∃ r t k v b x, (row r).symbol = n.val ∧ (x = .TpOff ∨ x = .RelaxedTpOff) ∧ tls.imported (Apply.input S r t n k v b) = ok true ∧ Apply.Holds (Apply.input S r t n k v b) x a

/-- The accesses that take the call behind them with them, as an executable needs no call. -/
def pairs (code : Nat) : Bool := code == 19 || code == 20

/-- The record belongs to such an access. -/
def behind (rs : List bald_elf_abi.Rela) : Nat → Bool
  | 0 => false
  | j+1 => (rs[j]?).any (fun r => pairs (row r).code) && !behind rs j

/-- Bald changes the instruction of the record, so that it does without its word of the GOT. -/
def Reworked (S : Section (σ := σ)) (r : bald_elf_abi.Rela) : Prop := [9,41,42,43].contains (row r).code = true ∧ ∃ t n k v b s u, (row r).symbol = (n : Std.U32).val ∧ Apply.Relaxed s (Apply.input S r t n k v b) true u

/-- The fields that need the address of the symbol, or a distance to it. -/
def needs (code : Nat) : Bool := [2,4,10,11,12,13,14,15,24].contains code

/-- The loader can fill the word of the record: any with an address, unless the file has a fixed place and the symbol's address. -/
def Filled (c : Case) (file : Nat) (r : bald_elf_abi.Rela) : Prop := (row r).code = 1 ∧ ¬(c.view.kind = 2 ∧ ∃ w, FieldPlaces.Here c (c.link.key file (row r).symbol) w)

/-- The loader leaves these bytes alone. -/
structure Clear (c : Case) (a n : Nat) : Prop where
  writes : ∀ w ∈ c.view.writes c.bytes, w.1+w.2 ≤ a ∨ a+n ≤ w.1
  entries : ∀ e ∈ c.view.entries, e.site < a ∨ a+n ≤ e.site

theorem Clear.still {c : Case} {a n b m : Nat} (h : Clear c a n) (low : a ≤ b) (high : b+m ≤ a+n) : c.file.still b m = true := by
  unfold File.still
  refine List.all_eq_true.mpr fun w mem => ?_
  have := h.writes w mem
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem Clear.free {c : Case} {a n : Nat} (h : Clear c a n) (some_ : 0 < n) : c.view.sites[a]? = none := GotWords.unlisted fun e mem => by have := h.entries e mem; omega

/-- **What the claim is told** about section `i`, whose records are `rs`, in an executable where it has the bytes `u`: the file has them, and the layout and the file agree with the tables that
Bald's loop has. -/
structure Held (look : Lookups L) (l : L) (S : Section (σ := σ)) (rs : List bald_elf_abi.Rela) (old u : List Std.U8) (c : Case) (i p : Nat) : Prop where
  rows : (c.data i).relocs.toList = (rs.filter loud).map row
  size : (c.data i).size = old.length
  data : ∀ q (h : q < old.length), Relr.Elf.bytes (c.data i).data q = old[q].val
  placed : SectionMeans.Placed c (c.data i) S.job.addr.val p
  same : u.length = old.length
  bytes : ∀ q (h : q < u.length), Relr.Elf.bytes c.bytes (p+q) = u[q].val
  /-- Bald knows whether the loader can move the file. -/
  fixed : c.view.kind = 2 ↔ S.layout.pie = false
  alone : c.shared = false
  machine : c.view.machine = .x86
  /-- When the program starts, only such words change in the section, and they get what they are for. -/
  writes : ∀ w ∈ c.view.writes c.bytes, w.1+w.2 ≤ S.job.addr.val ∨ S.job.addr.val+old.length ≤ w.1 ∨
    ∃ (j : Nat) (r : bald_elf_abi.Rela), rs[j]? = some r ∧ behind rs j = false ∧ Filled c c.program.atoms[i]!.file r ∧ S.job.addr.val+(row r).offset = w.1 ∧ w.2 ≤ 8
  entries : ∀ e ∈ c.view.entries, e.site < S.job.addr.val ∨ S.job.addr.val+old.length ≤ e.site ∨
    ∃ (j : Nat) (r : bald_elf_abi.Rela), rs[j]? = some r ∧ behind rs j = false ∧ Filled c c.program.atoms[i]!.file r ∧ S.job.addr.val+(row r).offset = e.site
  pointers : ∀ r ∈ rs, (row r).code = 1 → Filled c c.program.atoms[i]!.file r ∨ (∃ (n : Std.U32) (a : Std.U64), (row r).symbol = n.val ∧ Library look l S n a) → c.points (S.job.addr.val+(row r).offset) (c.link.key c.program.atoms[i]!.file (row r).symbol) (row r).addend = true
  /-- Changed instructions are in code that stays as it is. -/
  constant : (∃ r ∈ rs, rewrites (row r).code = true) → c.constant S.job.addr.val old.length 5 = true
  /-- The layout has the symbols at the addresses of the table, and lacks the ones without an address, except where the GOT or the loader has the address anyway. The name for the whole block of thread-local variables isn't in a section. -/
  here : ∀ (n : Std.U32) (w : Std.U64), Valued look l S n w → (∃ r ∈ rs, loud r = true ∧ (row r).code ≠ 35 ∧ (row r).symbol = n.val ∧ (w ≠ 0#u64 ∨ needs (row r).code = true ∨ Reworked S r)) →
    c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase → FieldPlaces.Here c (c.link.key c.program.atoms[i]!.file n.val) w.val
  /-- The file moves together with the symbols whose distance it stores. A call can also be for a function that is missing, and only goes to the start of a variable of a library. -/
  moves : ∀ r ∈ rs, [2,13,15,24].contains (row r).code = true ∨ Reworked S r → c.immobile (c.link.key c.program.atoms[i]!.file (row r).symbol) = false
  calls : ∀ r ∈ rs, (row r).code = 4 → (c.immobile (c.link.key c.program.atoms[i]!.file (row r).symbol) = false ∨ c.place (c.link.key c.program.atoms[i]!.file (row r).symbol) = .missing) ∧
    ∀ l i', c.place (c.link.key c.program.atoms[i]!.file (row r).symbol) = .shared l i' → c.plan.function (c.link.key c.program.atoms[i]!.file (row r).symbol) = false → (row r).addend = -4
  /-- Thread-local variables of the program have a template, and Bald and the file mean the same thread pointer. -/
  thread : (∃ (n : Std.U32) (w : Std.U64), Valued look l S n w ∧ w ≠ 0#u64 ∧ ∃ r ∈ rs, Case.threadCode (row r).code = true ∧ (row r).symbol = n.val) → c.view.template.isSome = true ∧ S.layout.tp_addr.val = c.block.2
  inside : ∀ (n : Std.U32) (w : Std.U64), Valued look l S n w → w ≠ 0#u64 → (∃ r ∈ rs, Case.threadCode (row r).code = true ∧ (row r).code ≠ 20 ∧ (row r).code ≠ 35 ∧ (row r).symbol = n.val) →
    c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase → ∃ a b o, c.place (c.link.key c.program.atoms[i]!.file n.val) = .inside a b o
  /-- That name is for the thread pointer, where offsets count from. Only descriptors use it. -/
  block : ∀ (n : Std.U32) (w : Std.U64), Valued look l S n w → c.label (c.link.key c.program.atoms[i]!.file n.val) = Case.moduleBase → w = S.layout.tp_addr ∧
    ∀ r ∈ rs, loud r = true → (row r).symbol = n.val → [20,34,35,45].contains (row r).code = true
  /-- Only code has offsets in the block, next to an access for the whole block. -/
  within : (∃ r ∈ rs, (row r).code = 17 ∨ (row r).code = 21) → (c.data i).code = true ∧
    ∃ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true
  /-- The words of the GOT hold the addresses. `StageExamples` and the stage for the GOT are about that. -/
  words : ∀ (n : Std.U32) (a : Nat), Word S n a → (∃ r ∈ rs, (row r).symbol = n.val ∧ [9,41,42,43].contains (row r).code = true) →
    Stages.Spots.holds c .address (c.link.key c.program.atoms[i]!.file n.val) a = true
  threads : ∀ (n : Std.U32) (a : Nat), ThreadWord S n a → (∃ r ∈ rs, (row r).symbol = n.val ∧ Case.threadCode (row r).code = true) →
    Stages.Spots.holds c .threadOffset (c.link.key c.program.atoms[i]!.file n.val) a = true
  /-- The entries of the PLT run the functions of libraries. -/
  entry : ∀ (n : Std.U32) (a : Std.U64), Library look l S n a → a ≠ 0#u64 → (∃ r ∈ rs, (row r).code = 4 ∧ (row r).symbol = n.val) →
    c.dynamic (c.link.key c.program.atoms[i]!.file n.val) = true ∧ c.calls a.val (c.link.key c.program.atoms[i]!.file n.val) false = true
  /-- No library has the name for the whole block. -/
  named : ∀ (n : Std.U32) (a : Std.U64), Library look l S n a → (∃ r ∈ rs, Case.threadCode (row r).code = true ∧ (row r).symbol = n.val) → c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase
  /-- The call behind an access is one of the function for it. -/
  call : ∀ (j : Nat) r r', rs[j]? = some r → pairs (row r).code = true → rs[j+1]? = some r' → c.label (c.link.key c.program.atoms[i]!.file (row r').symbol) = "__tls_get_addr"

namespace Held
variable {rs : List bald_elf_abi.Rela} {u : List Std.U8} {c : Case} {i p : Nat} (h : Held look l S rs old u c i p)
include h

theorem near : c.near S.job.addr.val u.length = some p := by rw [h.same,← h.size]; exact h.placed.near

theorem code_stays {k n : Nat} (room : k+n ≤ old.length) (some_ : 0 < n) (which : ∃ r ∈ rs, rewrites (row r).code = true) : c.constant (S.job.addr.val+k) n 5 = true :=
  FileRows.constant_part (h.constant which) some_ room

/-- A record that can't be for the whole block has a symbol that the layout has. -/
theorem layout_has {r : bald_elf_abi.Rela} {n : Std.U32} {w : Std.U64} (valued : Valued look l S n w) (mem : r ∈ rs) (some_ : loud r = true) (symbol : (row r).symbol = n.val)
    (other : [20,34,35,45].contains (row r).code = false) (needed : w ≠ 0#u64 ∨ needs (row r).code = true ∨ Reworked S r) : c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase ∧ FieldPlaces.Here c (c.link.key c.program.atoms[i]!.file n.val) w.val := by
  have no : c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase := fun is => Bool.false_ne_true (other.symm.trans ((h.block n w valued is).2 r mem some_ symbol))
  have not_call : (row r).code ≠ 35 := by intro e; rw [e] at other; cases other
  exact ⟨no,h.here n w valued ⟨r,mem,some_,not_call,symbol,needed⟩ no⟩

end Held

/-- **One record of an executable**: Bald's turn for it has the effect `e`, which the claim accepts. -/
structure Handled (M D I : Bool) (look : Lookups L) (S : Section (σ := σ)) (relas : bald_reloc_records.Relocations) (old : List Std.U8) (l : L) (rs : List bald_elf_abi.Rela) (j : Nat)
    (r : bald_elf_abi.Rela) (e : Effect) : Prop where
  loud : loud r = true
  record : e.record = rank rs j
  pair : e.pair = pairs (row r).code
  /-- The call of a pair, which is no such access itself. -/
  next : e.pair = true → ∃ r', rs[j+1]? = some r' ∧ Steps.loud r' = true ∧ (row r').code ≠ 20 ∧ (row r').code ≠ 34 ∧ (row r').code ≠ 45
  step : ∀ i i' : Std.Usize, i.val = j → i'.val = j+1+e.pair.toNat → Step M D I look S relas old i i' l l e
  some_ : 0 < e.part.2
  /-- The part for a word of 8 bytes is that word. -/
  word : (row r).code = 1 → e.part = ((row r).offset,8)
  /-- The claim accepts what the turn leaves. If some access is for the whole block, then offsets count from the thread pointer. -/
  right : ∀ {c : Case} {i p : Nat} {u : List Std.U8} (start : Option Nat), Held look l S rs old u c i p → e.holds u → (c.data i).relocs[e.record]! = row r →
    ((∃ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true) → start = some c.block.2) →
    (e.pair = true → ∃ r', rs[j+1]? = some r' ∧ (c.data i).relocs[e.record+1]? = some (row r')) →
    (¬Filled c c.program.atoms[i]!.file r → Clear c (S.job.addr.val+e.part.1) e.part.2) →
    Right c S.job.addr.val c.program.atoms[i]!.file (c.data i) start (fun _ => false) old u e ∧
      (SectionMeans.anchors c c.program.atoms[i]!.file (row r) = true →
        ∃ t, c.access S.job.addr.val c.program.atoms[i]!.file (c.data i) (row r) (c.data i).relocs[e.record+1]? none = some t ∧ t.start = some c.block.2)

/-- **A whole section of an executable**: if each record has such a turn, except the calls that belong to one, and no two turns change the same byte, then Bald's loop goes through, each turn has its
effect, the other bytes stay, and the claim accepts the section in each file that has it. -/
theorem program_section {rs : List bald_elf_abi.Rela} {effect : Nat → Effect} {first stop : Std.Usize} (start : first.val = 0) (count : stop.val = rs.length)
    (table : ∀ (i : Std.Usize) r, rs[i.val]? = some r → bald_reloc_records.Relocations.at relas i = ok r)
    (each : ∀ (j : Nat) r, rs[j]? = some r → behind rs j = false → Apply.Quiet S r old.length ∧ loud r = false ∨ Handled M D I look S relas old l rs j r (effect j))
    (apart : ∀ j j' r r', rs[j]? = some r → rs[j']? = some r' → loud r = true → loud r' = true → behind rs j = false → behind rs j' = false → j ≠ j' → Apart (effect j).part (effect j').part)
    (s : Slice Std.U8) (big : Apply.Roomy s) (copied : s.val = old) :
    ∃ u : Slice Std.U8, bald_output_apply_x86_64_section.run M D I look S l s relas first stop = ok (.Ok false, l, u) ∧ u.val.length = old.length ∧
      (∀ j r, rs[j]? = some r → loud r = true → behind rs j = false → (effect j).holds u.val) ∧
      (∀ q, (∀ j r, rs[j]? = some r → loud r = true → behind rs j = false → Outside (effect j).part q) → u.val[q]? = old[q]?) ∧
      ∀ (c : Case) (i p : Nat), Held look l S rs old u.val c i p → c.holds i S.job.addr.val = true := by
  let Q : Nat → bald_elf_abi.Rela → Effect → Prop := fun j r e => e = effect j ∧ Handled M D I look S relas old l rs j r e
  have after {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (alone : behind rs j = false) : behind rs (j+1) = pairs (row r).code := by
    unfold behind; rw [at_,alone]; simp
  have silent {r : bald_elf_abi.Rela} (no : loud r = false) : pairs (row r).code = false := by
    have : (row r).code = 0 := by unfold loud at no; change r.r_info.val % 2^32 = 0; simpa using no
    rw [this]; rfl
  have made : ∀ j r, rs[j]? = some r → behind rs j = false → Apply.Quiet S r old.length ∧ loud r = false ∧ behind rs (j+1) = false ∨
      ∃ e, Turning M D I look S relas old l rs (fun j r e => e.part = (effect j).part ∧ Q j r e) j r e ∧ behind rs (j+1) = e.pair := by
    intro j r at_ alone
    rcases each j r at_ alone with ⟨quiet,no⟩ | h
    · exact .inl ⟨quiet,no,by rw [after at_ alone,silent no]⟩
    · exact .inr ⟨effect j,{ loud := h.loud, record := h.record, pair := fun two => by obtain ⟨r',at',some_,_⟩ := h.next two; exact ⟨r',at',some_⟩, step := h.step, more := ⟨rfl,rfl,h⟩ },
        by rw [after at_ alone,h.pair]⟩
  obtain ⟨u,run,size,fields,rest,right⟩ := table_right (M := M) (D := D) (I := I) (Q := Q) (behind := behind rs) (span := fun j => (effect j).part) start count table made rfl
    (fun j on_ => by unfold behind; rw [on_]; simp) apart s big copied
  refine ⟨u,run,size,fun j r at_ some_ alone => ?_,rest,fun c i p held => ?_⟩
  · obtain ⟨e,turn,holds⟩ := fields j r at_ some_ alone
    rw [← turn.more.2.1]; exact holds
  -- Offsets count from the thread pointer if some access is for the whole block.
  let from_ : Option Nat := if ∃ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true then some c.block.2 else none
  have known : ∀ start : Option Nat, start = SectionMeans.origin c S.job.addr.val c.program.atoms[i]!.file (c.data i) from_ →
      (∃ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true) → start = some c.block.2 := by
    rintro start rfl some_
    unfold SectionMeans.origin
    rw [ite_eq_right ?_]
    · exact ite_eq_left some_
    · obtain ⟨n,lt,mark⟩ := some_
      have mem : n ∈ (List.range (c.data i).relocs.size).filter fun n => SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! := List.mem_filter.mpr ⟨List.mem_range.mpr lt,mark⟩
      simp only [Bool.and_eq_true,List.isEmpty_iff,not_and]
      intro none_
      rw [none_] at mem; cases mem
  -- The record behind a pair is the next one for the claim, too.
  have follows {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (h : Handled M D I look S relas old l rs j r (effect j)) (two : (effect j).pair = true) :
      ∃ r', rs[j+1]? = some r' ∧ (c.data i).relocs[(effect j).record+1]? = some (row r') := by
    obtain ⟨r',at',some_,_⟩ := h.next two
    refine ⟨r',at',?_⟩
    have step := rank_next at_
    rw [h.loud,Bool.toNat_true,← h.record] at step
    rw [← Array.getElem?_toList,held.rows,List.getElem?_map,← step,rank_at at' some_]; rfl
  -- The parts of other records stay as they are when the program starts.
  have clear {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (alone : behind rs j = false) (h : Handled M D I look S relas old l rs j r (effect j)) (no : ¬Filled c c.program.atoms[i]!.file r) :
      Clear c (S.job.addr.val+(effect j).part.1) (effect j).part.2 := by
    have room : (effect j).part.1+(effect j).part.2 ≤ old.length := by
      have lt : j < rs.length := (List.getElem?_eq_some_iff.mp at_).1
      have small : rs.length ≤ Std.Usize.max := by rw [← count]; scalar_tac
      have fits : j+1+(effect j).pair.toNat ≤ rs.length := by
        cases two : (effect j).pair with
        | false => simp only [Bool.toNat_false]; omega
        | true => obtain ⟨r',at',_⟩ := h.next two; have := (List.getElem?_eq_some_iff.mp at').1; simp only [Bool.toNat_true]; omega
      exact (h.step (Std.Usize.ofNatCore j (by scalar_tac)) (Std.Usize.ofNatCore (j+1+(effect j).pair.toNat) (by scalar_tac)) (by simp) (by simp)).room
    have other {j' : Nat} {r' : bald_elf_abi.Rela} (at' : rs[j']? = some r') (alone' : behind rs j' = false) (filled : Filled c c.program.atoms[i]!.file r') :
        (row r').offset+8 ≤ (effect j).part.1 ∨ (effect j).part.1+(effect j).part.2 ≤ (row r').offset := by
      have ne : j ≠ j' := by rintro rfl; obtain rfl := Option.some.inj (at_.symm.trans at'); exact no filled
      rcases each j' r' at' alone' with ⟨_,silent⟩ | h'
      · have : (row r').code = 0 := by unfold loud at silent; change r'.r_info.val % 2^32 = 0; simpa using silent
        exact absurd (this.symm.trans filled.1) (by decide)
      have separate := apart j j' r r' at_ at' h.loud h'.loud alone alone' ne
      rw [h'.word filled.1] at separate
      have some_ := h.some_
      have a := separate (effect j).part.1
      have b := separate (row r').offset
      unfold Outside at a b
      dsimp only at a b
      omega
    constructor
    · intro w mem
      rcases held.writes w mem with h | h | ⟨j',r',at',alone',filled,is,le⟩
      · omega
      · omega
      · have := other at' alone' filled; omega
    · intro e mem
      rcases held.entries e mem with h | h | ⟨j',r',at',alone',filled,is⟩
      · omega
      · omega
      · have := other at' alone' filled; omega
  refine right c i S.job.addr.val p from_ (fun _ => false) held.rows held.size held.data held.placed held.bytes (fun n lt mark => ?_) (fun none_ => ?_) (fun j r e at_ alone turn holds row_ => ?_) (fun w mem => ?_)
  · have all_ : ∃ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true := ⟨n,lt,mark⟩
    have is : from_ = some c.block.2 := ite_eq_left all_
    have low : n < (rs.filter loud).length := by rw [← Array.length_toList,held.rows,List.length_map] at lt; exact lt
    obtain ⟨j,r,at_,some_,place⟩ : ∃ j r, rs[j]? = some r ∧ loud r = true ∧ rank rs j = n := rank_onto low
    subst place
    rw [row_at held.rows at_ some_] at mark ⊢
    cases alone : behind rs j with
    | true =>
      exfalso
      cases j with
      | zero => cases alone
      | succ j =>
        unfold behind at alone
        simp only [Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true] at alone
        obtain ⟨⟨r',at',two⟩,alone⟩ := alone
        rcases each j r' at' alone with ⟨_,no⟩ | h
        · rw [silent no] at two; cases two
        · obtain ⟨x,atx,_,a,b,c'⟩ := h.next (h.pair.trans two)
          obtain rfl : x = r := Option.some.inj (atx.symm.trans at_)
          unfold SectionMeans.anchors at mark
          simp [a,b,c'] at mark
    | false =>
      rcases each j r at_ alone with ⟨_,no⟩ | h
      · exact absurd (some_.symm.trans no) (by decide)
      · have holds := fields j r at_ some_ alone
        obtain ⟨e,turn,holds⟩ := holds
        rw [turn.more.2.1] at holds
        obtain ⟨t,access,start⟩ := (h.right (some c.block.2) held holds (by rw [h.record]; exact row_at held.rows at_ some_) (fun _ => rfl) (follows at_ h) (clear at_ alone h)).2 mark
        rw [h.record] at access
        exact ⟨t,access,by rw [start,is]⟩
  · exact ite_eq_right fun ⟨n,lt,mark⟩ => Bool.false_ne_true ((none_ n lt).symm.trans mark)
  · obtain ⟨_,rfl,h⟩ := turn.more
    exact (h.right _ held holds row_ (known _ rfl) (follows at_ h) (clear at_ alone h)).1
  · rcases held.writes w mem with h | h | ⟨j,r,at_,alone,filled,is,le⟩
    · exact .inl h
    · exact .inr (.inl (by rw [held.size]; exact h))
    · rcases each j r at_ alone with ⟨_,silent⟩ | h
      · have : (row r).code = 0 := by unfold loud at silent; change r.r_info.val % 2^32 = 0; simpa using silent
        exact absurd (this.symm.trans filled.1) (by decide)
      · refine .inr (.inr ⟨j,r,at_,h.loud,alone,by rw [filled.1]; decide,is,?_⟩)
        rw [h.word filled.1]; omega

#print axioms program_section
end Steps
