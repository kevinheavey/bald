import SectionTable
import FieldPlaces
import GotWords
import ContentsStage
import ApplyRow
import ApplyFields
import ApplyTlsSlot
import SectionSlots

/-! A section of a program or shared library, from Bald's table of relocations to what the claim says about the section. Each record has a turn that the claim accepts (`Handled`): `WholeKinds`, `WholeThreads` and `LibraryKinds` have them.
Everything else is about the section as a whole (`Held`). -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace Steps
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8} {Ready : L → Prop}

/-- What the loop has for a weak symbol that is missing: no import that a loader would fill in, and no entry in the PLT. -/
structure Empty (S : Section (σ := σ)) (n : Std.U32) : Prop where
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.DISCARDED = 0#u8
  forced : ∀ t, bald_output_apply_routing.forced_import_field S.obj S.resolution S.layout S.job n t = ok false
  /-- Calls go to address zero, too. -/
  weak : ∀ t, (if S.weak_calls then row.Section.weak_call S t n else ok 0#i64) = ok 0#i64
  call : bald_output_apply_routing.plt_address S.obj S.resolution S.layout S.job (UScalar.cast .Usize n) = ok none

/-- Bald's table has this address for the symbol. `Ready` says what holds for Bald's lookups in merged sections, which can take notes for later ones. It is zero for a weak one that is missing, and also for one of a library that no call goes to. The symbol can be thread-local, but not in a merged section. -/
structure Valued (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (n : Std.U32) (w : Std.U64) : Prop where
  value : S.values.val[n.val]? = some w
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.MERGE = 0#u8 ∧ f &&& bald_input_types.symbol_flags.DEFERRED = 0#u8
  own : ∀ l, Ready l → look.merges l (UScalar.cast .Usize n) = ok false
  empty : w = 0#u64 → Empty S n

/-- A library has the symbol, and the file has no address for it. A call goes to `a`, its entry of the PLT. -/
structure Library (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (n : Std.U32) (a : Std.U64) : Prop where
  value : S.values.val[n.val]? = some 0#u64
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.MERGE = 0#u8 ∧ f &&& bald_input_types.symbol_flags.DEFERRED = 0#u8 ∧ f &&& bald_input_types.symbol_flags.DISCARDED = 0#u8
  own : ∀ l, Ready l → look.merges l (UScalar.cast .Usize n) = ok false
  forced : ∀ t, bald_output_apply_routing.forced_import_field S.obj S.resolution S.layout S.job n t = ok false
  call : ∀ t, (if S.weak_calls then row.Section.weak_call S t n else ok 0#i64) = ok (UScalar.hcast .I64 (if t = 4#u32 then a else 0#u64))

theorem Library.none {n : Std.U32} {a : Std.U64} (h : Library look Ready S n a) (alone : S.weak_calls = false) : a = 0#u64 := by
  have := h.call 4#u32
  rw [alone] at this
  have same : (0#i64 : Std.I64) = UScalar.hcast .I64 a := by simpa using this
  have bits : (0 : BitVec 64) = a.bv.setWidth 64 := congrArg IScalar.bv same
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using bits.symm)

/-- The symbol is in a merged section, and with the addend `a` it means the fragment at `w`. Bald finds that again each time. -/
structure Fragmented (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (n : Std.U32) (a : Std.I64) (w : Std.U64) : Prop where
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& SPECIAL ≠ 0#u8
  own : ∀ l, Ready l → look.merges l (UScalar.cast .Usize n) = ok true ∨ look.merges l (UScalar.cast .Usize n) = ok false ∧
    ∀ M, ∃ x, bald_output_apply_merge.symbol_value M S.obj S.values S.symbol_flags n = ok (.Ok (x,true))
  found : ∀ l, Ready l → ∃ l', Ready l' ∧ look.merged l (UScalar.cast .Usize n) a = ok (.Ok w,l')

/-- Where the symbol would be, if its fragment were a part of the section as the input has it. -/
def fragment_base (a : Std.I64) (w : Std.U64) : Nat := (((w.val : Int)-a.val) % 2^64).toNat

/-- What a relocation of type `t` counts from: the address of the symbol, or for a symbol of a library its entry of the PLT or zero. -/
inductive Operand (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (n t : Std.U32) : Std.U64 → Prop
  | own {w} (h : Valued look Ready S n w) : Operand look Ready S n t w
  | library {a} (h : Library look Ready S n a) : Operand look Ready S n t (if t = 4#u32 then a else 0#u64)

/-- The relocations for which Bald can change an instruction. -/
def rewrites (code : Nat) : Bool := [9,19,20,22,34,35,41,42,43,44,45,50].contains code

/-- The word of the GOT for the address of the symbol is at `a`, in Bald's table. -/
def Word (S : Section (σ := σ)) (n : Std.U32) (a : Nat) : Prop := a < 2^64 ∧ ∃ r t k v b, Apply.Slotted (Apply.input S r t n k v b) a

/-- The same for the offset of a variable of a library from the thread pointer. -/
def ThreadWord (S : Section (σ := σ)) (n : Std.U32) (a : Nat) : Prop := a < 2^64 ∧ ∃ r t k v b x, (row r).symbol = n.val ∧ (x = .TpOff ∨ x = .RelaxedTpOff) ∧ (tls.imported (Apply.input S r t n k v b) = ok true ∨ S.layout.shared = true) ∧ Apply.Holds (Apply.input S r t n k v b) x a

/-- The word of the GOT that the record's instruction uses is at `a`, in a library where the instruction stays. -/
def Stayed (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (slot : Slot) (a : Nat) : Prop := a < 2^64 ∧ S.layout.shared = true ∧ ∃ t n k v b m lead, (row r).symbol = (n : Std.U32).val ∧ (row r).code = (t : Std.U32).val ∧
  slot_of t.val = some (slot,lead) ∧ (m : SystemLink.Meaning).slot slot = a ∧ ∀ s, Apply.Finds s (Apply.input S r t n k v b) m t.val

/-- The record's call leads to `a`. -/
def Leads (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (a : Std.U64) : Prop := ∃ t n k w b, (row r).symbol = (n : Std.U32).val ∧ (row r).code = (t : Std.U32).val ∧
  Operand look Ready S n t w ∧ basic.branch_target (Apply.input S r t n k (UScalar.hcast .I64 w) b) = ok (UScalar.hcast .I64 a)

/-- The accesses with a call behind them. In an executable they take it with them, as it needs no call. -/
def pairs (code : Nat) : Bool := code == 19 || code == 20

/-- The record belongs to the effect of the one before it. -/
def behind (rs : List bald_elf_abi.Rela) (effect : Nat → Effect) : Nat → Bool
  | 0 => false
  | j+1 => (rs[j]?).any loud && (effect j).pair && !behind rs effect j

/-- Where offsets in the block count from: the start of the block in a library, and the thread pointer in a program. -/
def counting (c : Case) : Nat := if c.shared then c.block.1 else c.block.2

/-- Bald leaves the descriptors of the symbol (`true`), as in a library whose GOT hasn't the offset of the symbol anyway. -/
def Keeps (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (b : Bool) : Prop := ∃ t n k v a x, (row r).symbol = (n : Std.U32).val ∧ tls.shared_initial_exec (Apply.input S r t n k v a) = ok x ∧ b = (S.layout.shared && !x)

/-- Bald changes the instruction of the record, so that it does without its word of the GOT. -/
def Reworked (S : Section (σ := σ)) (r : bald_elf_abi.Rela) : Prop := [9,41,42,43].contains (row r).code = true ∧ ∃ t n k v b s u, (row r).symbol = (n : Std.U32).val ∧ Apply.Relaxed s (Apply.input S r t n k v b) true u

/-- The fields that need the address of the symbol, or a distance to it. -/
def needs (code : Nat) : Bool := [2,4,10,11,12,13,14,15,24].contains code

/-- The record needs the symbol to be where Bald's table has it. In a library, others can take the place of a symbol, so only distances count there. -/
def Wanted (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (w : Std.U64) : Prop :=
  Reworked S r ∨ if S.layout.shared then [2,13,15,17,21,24].contains (row r).code = true else w ≠ 0#u64 ∨ needs (row r).code = true

omit [ForeignCalls σ] in
theorem Wanted.program {r : bald_elf_abi.Rela} {w : Std.U64} (program : S.layout.shared = false) (h : w ≠ 0#u64 ∨ needs (row r).code = true) : Wanted S r w :=
  .inr (by rw [program]; exact h)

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

/-- **What the claim is told** about section `i`, whose records are `rs`, in an output where it has the bytes `u`: the file has them, and the layout and the file agree with the tables that
Bald's loop has. -/
structure Held (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (rs : List bald_elf_abi.Rela) (old u : List Std.U8) (c : Case) (keeps : Key → Bool) (i p : Nat) : Prop where
  rows : (c.data i).relocs.toList = (rs.filter loud).map row
  size : (c.data i).size = old.length
  data : ∀ q (h : q < old.length), Relr.Elf.bytes (c.data i).data q = old[q].val
  placed : SectionMeans.Placed c (c.data i) S.job.addr.val p
  same : u.length = old.length
  bytes : ∀ q (h : q < u.length), Relr.Elf.bytes c.bytes (p+q) = u[q].val
  /-- Bald knows whether the loader can move the file. -/
  fixed : c.view.kind = 2 ↔ S.layout.pie = false ∧ S.layout.shared = false
  shared : c.shared = S.layout.shared
  machine : c.view.machine = .x86
  /-- When the program starts, only such words change in the section, and they get what they are for. -/
  writes : ∀ w ∈ c.view.writes c.bytes, w.1+w.2 ≤ S.job.addr.val ∨ S.job.addr.val+old.length ≤ w.1 ∨
    ∃ (j : Nat) (r : bald_elf_abi.Rela), rs[j]? = some r ∧ Filled c c.program.atoms[i]!.file r ∧ S.job.addr.val+(row r).offset = w.1 ∧ w.2 ≤ 8
  entries : ∀ e ∈ c.view.entries, e.site < S.job.addr.val ∨ S.job.addr.val+old.length ≤ e.site ∨
    ∃ (j : Nat) (r : bald_elf_abi.Rela), rs[j]? = some r ∧ Filled c c.program.atoms[i]!.file r ∧ S.job.addr.val+(row r).offset = e.site
  pointers : ∀ r ∈ rs, (row r).code = 1 → Filled c c.program.atoms[i]!.file r ∨ (∃ (n : Std.U32) (a : Std.U64), (row r).symbol = n.val ∧ (Library look Ready S n a ∨ Fragmented look Ready S n r.r_addend a)) → c.points (S.job.addr.val+(row r).offset) (c.link.key c.program.atoms[i]!.file (row r).symbol) (row r).addend = true
  /-- Constants are merged with equal ones, so the layout only has to have the right contents there. -/
  fragments : ∀ r ∈ rs, ∀ (n : Std.U32) (w : Std.U64), (row r).symbol = n.val → Fragmented look Ready S n r.r_addend w →
    ([10,11,12,14].contains (row r).code = true → c.stands (c.link.key c.program.atoms[i]!.file n.val) (fragment_base r.r_addend w) (row r).addend true = true) ∧
    ([2,13,15,24].contains (row r).code = true → FieldMeans.Reaches c c.program.atoms[i]!.file (c.data i) (row r) (fragment_base r.r_addend w))
  /-- Changed instructions are in code that stays as it is. -/
  constant : (∃ r ∈ rs, rewrites (row r).code = true) → c.constant S.job.addr.val old.length 5 = true
  /-- The layout has the symbols at the addresses of the table, and lacks the ones without an address, except where the GOT or the loader has the address anyway. The name for the whole block of thread-local variables isn't in a section. -/
  here : ∀ (n : Std.U32) (w : Std.U64), Valued look Ready S n w → (∃ r ∈ rs, loud r = true ∧ (row r).code ≠ 35 ∧ (row r).symbol = n.val ∧ Wanted S r w) →
    c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase → FieldPlaces.Here c (c.link.key c.program.atoms[i]!.file n.val) w.val
  /-- The file moves together with the symbols whose distance it stores. A call can also be for a function that is missing, and only goes to the start of a variable of a library. -/
  moves : ∀ r ∈ rs, [2,13,15,24].contains (row r).code = true ∨ Reworked S r → c.immobile (c.link.key c.program.atoms[i]!.file (row r).symbol) = false
  calls : ∀ r ∈ rs, (row r).code = 4 → (c.immobile (c.link.key c.program.atoms[i]!.file (row r).symbol) = false ∨ c.place (c.link.key c.program.atoms[i]!.file (row r).symbol) = .missing) ∧
    ∀ l i', c.place (c.link.key c.program.atoms[i]!.file (row r).symbol) = .shared l i' → c.plan.function (c.link.key c.program.atoms[i]!.file (row r).symbol) = false → (row r).addend = -4
  /-- Thread-local variables of the program have a template, and Bald and the file mean the same thread pointer. -/
  thread : (∃ (n : Std.U32) (w : Std.U64), Valued look Ready S n w ∧ w ≠ 0#u64 ∧ ∃ r ∈ rs, Case.threadCode (row r).code = true ∧ (row r).symbol = n.val) → c.view.template.isSome = true ∧ S.layout.tp_addr.val = c.block.2 ∧ S.layout.tls_vaddr.val = c.block.1
  inside : ∀ (n : Std.U32) (w : Std.U64), Valued look Ready S n w → w ≠ 0#u64 → (∃ r ∈ rs, Case.threadCode (row r).code = true ∧ (row r).code ≠ 20 ∧ (row r).code ≠ 35 ∧ (S.layout.shared = true → (row r).code = 17 ∨ (row r).code = 21) ∧ (row r).symbol = n.val) →
    c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase → ∃ a b o, c.place (c.link.key c.program.atoms[i]!.file n.val) = .inside a b o
  /-- That name is for where offsets count from: the thread pointer in a program, and the start of the block in a library. Only descriptors use it. -/
  block : ∀ (n : Std.U32) (w : Std.U64), Valued look Ready S n w → c.label (c.link.key c.program.atoms[i]!.file n.val) = Case.moduleBase → w = (if S.layout.shared then S.layout.tls_vaddr else S.layout.tp_addr) ∧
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
  entry : ∀ (n : Std.U32) (a : Std.U64), Library look Ready S n a → a ≠ 0#u64 → (∃ r ∈ rs, (row r).code = 4 ∧ (row r).symbol = n.val) →
    c.dynamic (c.link.key c.program.atoms[i]!.file n.val) = true ∧ c.calls a.val (c.link.key c.program.atoms[i]!.file n.val) false = true
  /-- No library has the name for the whole block. -/
  named : ∀ (n : Std.U32) (a : Std.U64), Library look Ready S n a → (∃ r ∈ rs, Case.threadCode (row r).code = true ∧ (row r).symbol = n.val) → c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase
  /-- The other words of the GOT for such variables do what they are for. -/
  filled : ∀ r ∈ rs, ∀ slot a, Stayed S r slot a → [19,20,34,45].contains (row r).code = true → Stages.Spots.holds c slot (c.link.key c.program.atoms[i]!.file (row r).symbol) a = true ∧
    (slot = .descriptor → c.label (c.link.key c.program.atoms[i]!.file (row r).symbol) = Case.moduleBase → ∀ e, c.view.sites[a]? = some e → e.row = 0 ∧ e.addend = 0)
  /-- In a library, a call goes to the function or to an entry of the PLT that runs it. -/
  sent : S.layout.shared = true → ∀ r ∈ rs, (row r).code = 4 → ∀ a, Leads look Ready S r a → c.reaches (c.link.key c.program.atoms[i]!.file (row r).symbol) a.val ((row r).addend+4) = true
  /-- All uses of a descriptor stay or go together. -/
  together : ∀ r ∈ rs, [34,35,45].contains (row r).code = true → ∀ b, Keeps S r b → keeps (c.link.key c.program.atoms[i]!.file (row r).symbol) = b
  /-- The call behind an access is one of the function for it. -/
  call : ∀ (j : Nat) r r', rs[j]? = some r → pairs (row r).code = true → rs[j+1]? = some r' → c.label (c.link.key c.program.atoms[i]!.file (row r').symbol) = "__tls_get_addr"

namespace Held
variable {rs : List bald_elf_abi.Rela} {u : List Std.U8} {c : Case} {keeps : Key → Bool} {i p : Nat} (h : Held look Ready S rs old u c keeps i p)
include h

theorem near : c.near S.job.addr.val u.length = some p := by rw [h.same,← h.size]; exact h.placed.near

theorem code_stays {k n : Nat} (room : k+n ≤ old.length) (some_ : 0 < n) (which : ∃ r ∈ rs, rewrites (row r).code = true) : c.constant (S.job.addr.val+k) n 5 = true :=
  FileRows.constant_part (h.constant which) some_ room

/-- A record that can't be for the whole block has a symbol that the layout has. -/
theorem layout_has {r : bald_elf_abi.Rela} {n : Std.U32} {w : Std.U64} (valued : Valued look Ready S n w) (mem : r ∈ rs) (some_ : loud r = true) (symbol : (row r).symbol = n.val)
    (other : [20,34,35,45].contains (row r).code = false) (needed : Wanted S r w) : c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase ∧ FieldPlaces.Here c (c.link.key c.program.atoms[i]!.file n.val) w.val := by
  have no : c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase := fun is => Bool.false_ne_true (other.symm.trans ((h.block n w valued is).2 r mem some_ symbol))
  have not_call : (row r).code ≠ 35 := by intro e; rw [e] at other; cases other
  exact ⟨no,h.here n w valued ⟨r,mem,some_,not_call,symbol,needed⟩ no⟩

end Held

/-- **One record**: Bald's turn for it has the effect `e`, which the claim accepts. -/
structure Handled (M D I : Bool) (look : Lookups L) (S : Section (σ := σ)) (relas : bald_reloc_records.Relocations) (old : List Std.U8) (Ready : L → Prop) (rs : List bald_elf_abi.Rela) (j : Nat)
    (r : bald_elf_abi.Rela) (e : Effect) : Prop where
  loud : loud r = true
  record : e.record = rank rs j
  /-- The call of a pair, which is no such access itself. -/
  next : e.pair = true → ∃ r', rs[j+1]? = some r' ∧ Steps.loud r' = true ∧ (row r').code ≠ 20 ∧ (row r').code ≠ 34 ∧ (row r').code ≠ 45 ∧ (row r').code ≠ 1
  step : ∀ i i' : Std.Usize, i.val = j → i'.val = j+1+e.pair.toNat → ∀ l, Ready l → ∃ l', Ready l' ∧ Step M D I look S relas old i i' l l' e
  some_ : 0 < e.part.2
  /-- The part for a word of 8 bytes is that word. -/
  word : (row r).code = 1 → e.part = ((row r).offset,8)
  /-- The claim accepts what the turn leaves. If some access is for the whole block, then offsets count from there. -/
  right : ∀ {c : Case} {keeps : Key → Bool} {i p : Nat} {u : List Std.U8} (start : Option Nat), Held look Ready S rs old u c keeps i p → e.holds u → (c.data i).relocs[e.record]! = row r →
    ((∃ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true) → start = some (counting c)) →
    (e.pair = true → ∃ r', rs[j+1]? = some r' ∧ (c.data i).relocs[e.record+1]? = some (row r')) →
    (¬Filled c c.program.atoms[i]!.file r → Clear c (S.job.addr.val+e.part.1) e.part.2) →
    Right c S.job.addr.val c.program.atoms[i]!.file (c.data i) start keeps old u e ∧
      (SectionMeans.anchors c c.program.atoms[i]!.file (row r) = true →
        ∃ t, c.access S.job.addr.val c.program.atoms[i]!.file (c.data i) (row r) (c.data i).relocs[e.record+1]? none = some t ∧ t.start = some (counting c))

/-- **A whole section**: if each record has such a turn, except the calls that belong to one, and no two turns change the same byte, then Bald's loop goes through, each turn has its
effect, the other bytes stay, and the claim accepts the section in each file that has it. -/
theorem program_section {rs : List bald_elf_abi.Rela} {effect : Nat → Effect} {first stop : Std.Usize} (start : first.val = 0) (count : stop.val = rs.length)
    (table : ∀ (i : Std.Usize) r, rs[i.val]? = some r → bald_reloc_records.Relocations.at relas i = ok r)
    (each : ∀ (j : Nat) r, rs[j]? = some r → behind rs effect j = false → Apply.Quiet S r old.length ∧ loud r = false ∨ Handled M D I look S relas old Ready rs j r (effect j))
    (apart : ∀ j j' r r', rs[j]? = some r → rs[j']? = some r' → loud r = true → loud r' = true → behind rs effect j = false → behind rs effect j' = false → j ≠ j' → Apart (effect j).part (effect j').part)
    {l : L} (ready : Ready l) (s : Slice Std.U8) (big : Apply.Roomy s) (copied : s.val = old) :
    ∃ (l' : L) (u : Slice Std.U8), Ready l' ∧ bald_output_apply_x86_64_section.run M D I look S l s relas first stop = ok (.Ok false, l', u) ∧ u.val.length = old.length ∧
      (∀ j r, rs[j]? = some r → loud r = true → behind rs effect j = false → (effect j).holds u.val) ∧
      (∀ q, (∀ j r, rs[j]? = some r → loud r = true → behind rs effect j = false → Outside (effect j).part q) → u.val[q]? = old[q]?) ∧
      ∀ (c : Case) (keeps : Key → Bool) (i p : Nat), Held look Ready S rs old u.val c keeps i p → c.holds i S.job.addr.val = true := by
  let Q : Nat → bald_elf_abi.Rela → Effect → Prop := fun j r e => e = effect j ∧ Handled M D I look S relas old Ready rs j r e
  have after {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (alone : behind rs effect j = false) : behind rs effect (j+1) = (loud r && (effect j).pair) := by
    unfold behind; rw [at_,alone]; simp
  have made : ∀ j r, rs[j]? = some r → behind rs effect j = false → Apply.Quiet S r old.length ∧ loud r = false ∧ behind rs effect (j+1) = false ∨
      ∃ e, Turning M D I look S relas old Ready rs (fun j r e => e.part = (effect j).part ∧ Q j r e) j r e ∧ behind rs effect (j+1) = e.pair := by
    intro j r at_ alone
    rcases each j r at_ alone with ⟨quiet,no⟩ | h
    · exact .inl ⟨quiet,no,by rw [after at_ alone,no]; rfl⟩
    · exact .inr ⟨effect j,{ loud := h.loud, record := h.record, pair := fun two => by obtain ⟨r',at',some_,_⟩ := h.next two; exact ⟨r',at',some_⟩, step := h.step, more := ⟨rfl,rfl,h⟩ },
        by rw [after at_ alone,h.loud]; rfl⟩
  obtain ⟨l',u,ready',run,size,fields,rest,right⟩ := table_right (ready := ready) (M := M) (D := D) (I := I) (Q := Q) (behind := behind rs effect) (span := fun j => (effect j).part) start count table made rfl
    (fun j on_ => by unfold behind; rw [on_]; simp) apart s big copied
  refine ⟨l',u,ready',run,size,fun j r at_ some_ alone => ?_,rest,fun c keeps i p held => ?_⟩
  · obtain ⟨e,turn,holds⟩ := fields j r at_ some_ alone
    rw [← turn.more.2.1]; exact holds
  -- Offsets count from the thread pointer if some access is for the whole block.
  let from_ : Option Nat := if ∃ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true then some (counting c) else none
  have known : ∀ start : Option Nat, start = SectionMeans.origin c S.job.addr.val c.program.atoms[i]!.file (c.data i) from_ →
      (∃ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true) → start = some (counting c) := by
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
  have follows {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (h : Handled M D I look S relas old Ready rs j r (effect j)) (two : (effect j).pair = true) :
      ∃ r', rs[j+1]? = some r' ∧ (c.data i).relocs[(effect j).record+1]? = some (row r') := by
    obtain ⟨r',at',some_,_⟩ := h.next two
    refine ⟨r',at',?_⟩
    have step := rank_next at_
    rw [h.loud,Bool.toNat_true,← h.record] at step
    rw [← Array.getElem?_toList,held.rows,List.getElem?_map,← step,rank_at at' some_]; rfl
  -- A word of 8 bytes doesn't belong to the record before it.
  have lone {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (one : (row r).code = 1) : behind rs effect j = false := by
    cases j with
    | zero => rfl
    | succ j =>
      by_contra no
      have no := Bool.eq_true_of_not_eq_false no
      unfold behind at no
      simp only [Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true] at no
      obtain ⟨⟨⟨r',at',some_⟩,two⟩,alone⟩ := no
      rcases each j r' at' alone with ⟨_,silent⟩ | h
      · exact absurd (some_.symm.trans silent) (by decide)
      · obtain ⟨x,atx,_,_,_,_,other⟩ := h.next two
        obtain rfl : x = r := Option.some.inj (atx.symm.trans at_)
        exact other one
  -- The parts of other records stay as they are when the program starts.
  have clear {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (alone : behind rs effect j = false) (h : Handled M D I look S relas old Ready rs j r (effect j)) (no : ¬Filled c c.program.atoms[i]!.file r) :
      Clear c (S.job.addr.val+(effect j).part.1) (effect j).part.2 := by
    have room : (effect j).part.1+(effect j).part.2 ≤ old.length := by
      have lt : j < rs.length := (List.getElem?_eq_some_iff.mp at_).1
      have small : rs.length ≤ Std.Usize.max := by rw [← count]; scalar_tac
      have fits : j+1+(effect j).pair.toNat ≤ rs.length := by
        cases two : (effect j).pair with
        | false => simp only [Bool.toNat_false]; omega
        | true => obtain ⟨r',at',_⟩ := h.next two; have := (List.getElem?_eq_some_iff.mp at').1; simp only [Bool.toNat_true]; omega
      exact (h.step (Std.Usize.ofNatCore j (by scalar_tac)) (Std.Usize.ofNatCore (j+1+(effect j).pair.toNat) (by scalar_tac)) (by simp) (by simp) l ready).choose_spec.2.room
    have other {j' : Nat} {r' : bald_elf_abi.Rela} (at' : rs[j']? = some r') (alone' : behind rs effect j' = false) (filled : Filled c c.program.atoms[i]!.file r') :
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
      rcases held.writes w mem with h | h | ⟨j',r',at',filled,is,le⟩
      · omega
      · omega
      · have := other at' (lone at' filled.1) filled; omega
    · intro e mem
      rcases held.entries e mem with h | h | ⟨j',r',at',filled,is⟩
      · omega
      · omega
      · have := other at' (lone at' filled.1) filled; omega
  refine right c i S.job.addr.val p from_ keeps held.rows held.size held.data held.placed held.bytes (fun n lt mark => ?_) (fun none_ => ?_) (fun j r e at_ alone turn holds row_ => ?_) (fun w mem => ?_)
  · have all_ : ∃ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true := ⟨n,lt,mark⟩
    have is : from_ = some (counting c) := ite_eq_left all_
    have low : n < (rs.filter loud).length := by rw [← Array.length_toList,held.rows,List.length_map] at lt; exact lt
    obtain ⟨j,r,at_,some_,place⟩ : ∃ j r, rs[j]? = some r ∧ loud r = true ∧ rank rs j = n := rank_onto low
    subst place
    rw [row_at held.rows at_ some_] at mark ⊢
    cases alone : behind rs effect j with
    | true =>
      exfalso
      cases j with
      | zero => cases alone
      | succ j =>
        unfold behind at alone
        simp only [Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true] at alone
        obtain ⟨⟨⟨r',at',loud'⟩,two⟩,alone⟩ := alone
        rcases each j r' at' alone with ⟨_,no⟩ | h
        · exact absurd (loud'.symm.trans no) (by decide)
        · obtain ⟨x,atx,_,a,b,c',_⟩ := h.next two
          obtain rfl : x = r := Option.some.inj (atx.symm.trans at_)
          unfold SectionMeans.anchors at mark
          simp [a,b,c'] at mark
    | false =>
      rcases each j r at_ alone with ⟨_,no⟩ | h
      · exact absurd (some_.symm.trans no) (by decide)
      · have holds := fields j r at_ some_ alone
        obtain ⟨e,turn,holds⟩ := holds
        rw [turn.more.2.1] at holds
        obtain ⟨t,access,start⟩ := (h.right (some (counting c)) held holds (by rw [h.record]; exact row_at held.rows at_ some_) (fun _ => rfl) (follows at_ h) (clear at_ alone h)).2 mark
        rw [h.record] at access
        exact ⟨t,access,by rw [start,is]⟩
  · exact ite_eq_right fun ⟨n,lt,mark⟩ => Bool.false_ne_true ((none_ n lt).symm.trans mark)
  · obtain ⟨_,rfl,h⟩ := turn.more
    exact (h.right _ held holds row_ (known _ rfl) (follows at_ h) (clear at_ alone h)).1
  · rcases held.writes w mem with h | h | ⟨j,r,at_,filled,is,le⟩
    · exact .inl h
    · exact .inr (.inl (by rw [held.size]; exact h))
    · have alone := lone at_ filled.1
      rcases each j r at_ alone with ⟨_,silent⟩ | h
      · have : (row r).code = 0 := by unfold loud at silent; change r.r_info.val % 2^32 = 0; simpa using silent
        exact absurd (this.symm.trans filled.1) (by decide)
      · refine .inr (.inr ⟨j,r,at_,h.loud,alone,by rw [filled.1]; decide,is,?_⟩)
        rw [h.word filled.1]; omega

#print axioms program_section
end Steps
