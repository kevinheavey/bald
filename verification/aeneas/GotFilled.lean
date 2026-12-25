import GotStores
import TlsRecords
import GotRecords

/-! The numbers that Bald stores in the GOT (`GotStores`) and its relocations for thread-local entries (`TlsRecords`) together: each such entry then holds what the claim about whole
links asks for, in programs and shared libraries for x86-64. Two crates write these two parts, so a word that both leave out, or that both write, would be a bug. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning SystemLink.Stages GotWords
namespace GotFilled
variable {σ τ : Type} [bald_output_content_tables.Foreign σ] [bald_output_content_tables.Calls σ] [bald_output_dyn_records.Foreign τ] [bald_output_dyn_records.Calls τ]
variable {s : GotStores.Slots σ} {r : TlsRecords.Slots τ} {c : Case} {k : SystemLink.Key} {a row : Nat}

abbrev Stored := bald_output_content_tables.bald_got_key.GotEntry
abbrev Recorded := bald_output_dyn_records.bald_got_key.GotEntry

/-- Both writers know the same module, which is the one of the file. -/
structure Same (s : GotStores.Slots σ) (r : TlsRecords.Slots τ) (c : Case) : Prop where
  machine : c.view.machine = .x86
  shared : s.module.shared = c.shared ∧ r.module.shared = c.shared
  numbered : r.module.numbered = s.module.numbered
  /-- In a program, the number of the module is one. -/
  one : s.module.numbered = false → c.shared = false
  start : c.block.1 = s.module.start.val ∧ r.module.start = s.module.start
  /-- A shared library doesn't know its thread pointer. -/
  thread : c.shared = false → c.block.2 = s.module.thread.val
  bias : s.module.bias.val = 0
  kinds : r.kinds.thread.val = 18 ∧ r.kinds.module.val = 16 ∧ r.kinds.block.val = 17 ∧ r.kinds.descriptor.val = 36
  /-- Not the round for descriptors that are filled at their first use. -/
  plt : r.plt = false

/-- Both look up the variable of the name `k`: one that the loader finds by the dynamic symbol `row`, one of this file, or an optional one that nothing defines. -/
def Meant (s : GotStores.Slots σ) (r : TlsRecords.Slots τ) (c : Case) (k : SystemLink.Key) (t : bald_output_content_tables.bald_got_key.GotTarget) (t' : bald_output_dyn_records.bald_got_key.GotTarget) : Prop :=
  (∃ row : Std.U32, row.val ≠ 0 ∧ c.finds k row.val = true ∧ GotStores.Is s .Bound t ∧ TlsRecords.At r t' (.found row)) ∨
  (∃ address : Std.U64, c.owns k address.val 0 = true ∧ GotStores.Is s (.Own address) t ∧ TlsRecords.At r t' (.here address)) ∨
  c.place k = .missing ∧ GotStores.Is s .Missing t ∧ TlsRecords.At r t' (.here 0#u64)

/-- The file has this relocation for the word at `a`: the type is in the lower half of the field, and the symbol in the upper. -/
def Has (c : Case) (a : Nat) (x : Option (Nat × Int)) : Prop := ∀ info addend, x = some (info,addend) → By c a (info % 2^32) (info / 2^32) (addend % 2^64).toNat

/-- The file has the relocations that Bald writes for the entry at `a`. -/
def Listed (r : TlsRecords.Slots τ) (c : Case) (entry : Recorded) (a : Nat) : Prop := ∀ first second, TlsRecords.Gives (r.records entry) first second → Has c a first ∧ Has c (a+8) second

theorem listed_of {entry : Recorded} {x y : Option (Nat × Int)} (gives : TlsRecords.Gives (r.records entry) x y) (one : Has c a x) (two : Has c (a+8) y) : Listed r c entry a := by
  rintro first second ⟨p,q,run,rfl,rfl⟩
  obtain ⟨p',q',run',rfl,rfl⟩ := gives
  have same := run.symm.trans run'
  simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at same
  have same := congrArg (·.val) same
  simp only [Array.make] at same
  obtain ⟨rfl,rfl,_⟩ := same
  exact ⟨one,two⟩

/-- The symbol of a relocation, which is zero for a variable of this file. -/
def symbol : TlsRecords.Place → Nat
  | .found row => row.val
  | .here _ => 0

theorem has {p : TlsRecords.Place} {kind : Std.U32} {n : Std.I64} (h : Has c a (some (TlsRecords.relocation p kind n))) : By c a kind.val (symbol p) (n.val % 2^64).toNat := by
  have small : kind.val < 2^32 := by scalar_tac
  have is := h _ _ rfl
  cases p with
  | found row =>
    rw [show (row.val*2^32+kind.val)/2^32 = row.val by omega,show (row.val*2^32+kind.val)%2^32 = kind.val by omega] at is
    exact is
  | here _ =>
    rw [show (0+kind.val)/2^32 = 0 by omega,show (0+kind.val)%2^32 = kind.val by omega] at is
    exact is

theorem has_of {p : TlsRecords.Place} {kind : Std.U32} {n : Std.I64} {code addend : Nat} (h : By c a code (symbol p) addend) (one : kind.val = code) (two : (n.val % 2^64).toNat = addend) :
    Has c a (some (TlsRecords.relocation p kind n)) := by
  intro info extra eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  have small : kind.val < 2^32 := by scalar_tac
  subst one two
  cases p with
  | found row =>
    change By c a ((row.val*2^32+kind.val)%2^32) ((row.val*2^32+kind.val)/2^32) _
    rw [show (row.val*2^32+kind.val)/2^32 = row.val by omega,show (row.val*2^32+kind.val)%2^32 = kind.val by omega]
    exact h
  | here _ =>
    change By c a ((0+kind.val)%2^32) ((0+kind.val)/2^32) _
    rw [show (0+kind.val)/2^32 = 0 by omega,show (0+kind.val)%2^32 = kind.val by omega]
    exact h

theorem whole (n : Std.U64) : ((UScalar.hcast .I64 n : Std.I64).val % 2^64).toNat = n.val := by
  have small : n.val < 2^64 := n.hBounds
  have same : (UScalar.hcast .I64 n : Std.I64).val = Int.bmod n.val (2^64) := by simp [UScalar.hcast_val_eq]
  have wrapped : Int.bmod n.val (2^64) % ((2^64 : Nat) : Int) = n.val % ((2^64 : Nat) : Int) := Int.bmod_emod
  rw [same]
  omega

theorem distance_val (same : Same s r c) (address : Std.U64) : (TlsRecords.distance r address).val = (address.val+2^64-c.block.1) % 2^64 := by
  unfold TlsRecords.distance
  rw [same.start.2,GotStores.sub,same.start.1]

/-- **The word with the distance of a variable from the thread pointer.** -/
theorem offset_filled {t t'} (same : Same s r c) (meant : Meant s r c k t t') (put : GotStores.Put s c (.TpOff t) a) (listed : Listed r c (.TpOff t') a) :
    Spots.holds c .threadOffset k a = true := by
  have record {p : TlsRecords.Place} (h : TlsRecords.At r t' p) := (listed _ _ (TlsRecords.offset (entry := .TpOff t') (a := 0#i64) same.plt (.inl ⟨_,rfl⟩) (by rfl) h)).1
  have own {address : Std.U64} (at_ : TlsRecords.At r t' (.here address)) (owns : c.owns k address.val 0 = true) (library : c.shared = true) : Spots.holds c .threadOffset k a = true := by
    have h := record at_
    simp only [same.shared.2,library,ite_true] at h
    rw [TlsRecords.add_zero] at h
    have h := has h
    rw [same.kinds.1,whole] at h
    refine thread_own same.machine h (owns_wrap ?_ owns)
    rw [distance_val same,same.start.1]
    have : s.module.start.val < 2^64 := s.module.start.hBounds
    omega
  rcases meant with ⟨row,some_,finds,is,at_⟩ | ⟨address,owns,is,at_⟩ | ⟨none_,is,at_⟩
  · have h := has (record at_)
    rw [same.kinds.1] at h
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero some_
    simp only [symbol,eq] at h finds
    exact thread_found same.machine h finds
  · cases library : c.shared with
    | true => exact own at_ owns library
    | false =>
      have gives := GotStores.offset (entry := .TpOff t) (w := .Stored (core.num.U64.wrapping_sub address s.module.thread)) trivial (by rfl) is (same.shared.1.trans library)
        (by simp [bald_output_content_tables.bald_got_types.words.Module.thread_offset,same.shared.1.trans library,lift])
      rw [GotStores.kept_zero] at gives
      refine thread_stored same.machine library ((put _ _ gives).1 _ rfl) (owns_wrap ?_ owns)
      rw [GotStores.sub,same.thread library]
      have : s.module.thread.val < 2^64 := s.module.thread.hBounds
      omega
  · cases library : c.shared with
    | true => exact own at_ (owns_missing none_) library
    | false =>
      have gives := GotStores.offset (entry := .TpOff t) (w := .Stored 0#u64) trivial (by rfl) is (same.shared.1.trans library)
        (by simp [bald_output_content_tables.bald_got_types.words.Module.thread_offset,same.shared.1.trans library])
      rw [GotStores.kept_zero] at gives
      exact thread_stored same.machine library ((put _ _ gives).1 _ rfl) (owns_missing none_)

/-- The number of this module: one in a program, and otherwise the loader writes it. -/
theorem module_filled (same : Same s r c) {first : Option Std.U64} {word : Option (Nat × Int)}
    (stored : first = if s.module.numbered then none else some 1#u64) (recorded : word = if r.module.numbered then some (TlsRecords.relocation (.here 0#u64) r.kinds.module 0#i64) else none)
    (put : ∀ n, first = some n → Stays c a n.val) (has_ : Has c a word) : By c a 16 0 0 ∨ c.shared = false ∧ Stays c a 1 := by
  cases h : s.module.numbered with
  | true =>
    rw [same.numbered,h] at recorded
    subst recorded
    have := has has_
    rw [same.kinds.2.1] at this
    exact .inl this
  | false => exact .inr ⟨same.one h,put 1#u64 (by simp [stored,h])⟩

/-- **The two words with the module and the place of a variable.** -/
theorem pair_filled {t t'} (same : Same s r c) (meant : Meant s r c k t t') (put : GotStores.Put s c (.TlsIndex t) a) (listed : Listed r c (.TlsIndex t') a) :
    Spots.holds c .general k a = true := by
  have record {p : TlsRecords.Place} (h : TlsRecords.At r t' p) := listed _ _ (TlsRecords.pair same.plt h)
  have own {v : bald_output_content_tables.bald_got_types.words.Variable} {address n : Std.U64} (at_ : TlsRecords.At r t' (.here address)) (is : GotStores.Is s v t)
      (words_ : s.module.index v = (do let w ← s.module.number; ok (Array.make 2#usize [w,.Stored n]))) (owns : c.owns k (c.block.1+n.val) 0 = true) : Spots.holds c .general k a = true := by
    have one := (record at_).1
    cases h : s.module.numbered with
    | true =>
      have gives := GotStores.pair (x := .Loaded .Module 0#u64) (y := .Stored n) is (by simp [words_,bald_output_content_tables.bald_got_types.words.Module.number,h])
      rw [GotStores.kept_zero] at gives
      exact general_own same.machine (module_filled same (first := none) (by simp [h]) rfl nofun one) ((put _ _ gives).2 _ rfl) owns
    | false =>
      have gives := GotStores.pair (x := .Stored 1#u64) (y := .Stored n) is (by simp [words_,bald_output_content_tables.bald_got_types.words.Module.number,h])
      rw [GotStores.kept_zero,GotStores.kept_zero] at gives
      exact general_own same.machine (module_filled same (first := some 1#u64) (by simp [h]) rfl (put _ _ gives).1 one) ((put _ _ gives).2 _ rfl) owns
  rcases meant with ⟨row,some_,finds,is,at_⟩ | ⟨address,owns,is,at_⟩ | ⟨none_,is,at_⟩
  · obtain ⟨one,two⟩ := record at_
    have one := has one
    have two := has two
    rw [same.kinds.2.1] at one
    rw [same.kinds.2.2.1] at two
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero some_
    simp only [symbol,eq] at one two finds
    exact general_found same.machine one two finds
  · refine own at_ is (n := core.num.U64.wrapping_sub (core.num.U64.wrapping_sub address s.module.start) s.module.bias)
      (by simp [bald_output_content_tables.bald_got_types.words.Module.index,lift]) (owns_wrap ?_ owns)
    rw [GotStores.sub,GotStores.sub,same.bias,same.start.1]
    have : s.module.start.val < 2^64 := s.module.start.hBounds
    omega
  · exact own at_ is (n := core.num.U64.wrapping_sub 0#u64 s.module.bias) (by simp [bald_output_content_tables.bald_got_types.words.Module.index,lift]) (owns_missing none_)

/-- **The two words for this module.** Bald leaves the second one alone, so it needs the zero that a new file has. -/
theorem single_filled (same : Same s r c) (put : GotStores.Put s c .TlsLdIndex a) (listed : Listed r c .TlsLdIndex a) (zero : Stays c (a+8) 0) : Spots.holds c .module k a = true := by
  have one := (listed _ _ (TlsRecords.single same.plt)).1
  refine module_own same.machine ?_ zero
  cases h : s.module.numbered with
  | true => exact module_filled same (first := none) (by simp [h]) rfl nofun one
  | false =>
    have gives := GotStores.single (s := s) (x := .Stored 1#u64) (by simp [bald_output_content_tables.bald_got_types.words.Module.number,h])
    rw [GotStores.kept_zero] at gives
    exact module_filled same (first := some 1#u64) (by simp [h]) rfl (put _ _ gives).1 one

/-- **The descriptor of a variable**, whose words only the loader writes. -/
theorem descriptor_filled {t t'} (same : Same s r c) (meant : Meant s r c k t t') (whole_ : r.apart = false) (listed : Listed r c (.TlsDesc t') a) : Spots.holds c .descriptor k a = true := by
  have record {p : TlsRecords.Place} (h : TlsRecords.At r t' p) := has (listed _ _ (TlsRecords.descriptor h (.inr whole_))).1
  have own {address : Std.U64} (at_ : TlsRecords.At r t' (.here address)) (owns : c.owns k address.val 0 = true) : Spots.holds c .descriptor k a = true := by
    have h := record at_
    simp only [TlsRecords.described,same.kinds.2.2.2,whole] at h
    refine descriptor_own same.machine h (.inr (owns_wrap ?_ owns))
    rw [distance_val same,same.start.1]
    have : s.module.start.val < 2^64 := s.module.start.hBounds
    omega
  rcases meant with ⟨row,some_,finds,_,at_⟩ | ⟨address,owns,_,at_⟩ | ⟨none_,_,at_⟩
  · have h := record at_
    simp only [TlsRecords.described,same.kinds.2.2.2,whole] at h
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero some_
    simp only [symbol,eq] at h finds
    exact descriptor_found same.machine h finds
  · exact own at_ owns
  · exact own at_ (owns_missing none_)

/-! ## Addresses -/

/-- What the packed table and the bytes of the file say about the word of an address: the table has the word, and the word has the number that Bald stores. -/
structure Packed (s : GotStores.Slots σ) (c : Case) (t : bald_output_content_tables.bald_got_key.GotTarget) (a : Nat) : Prop where
  number : ∀ n rest, GotStores.Gives s (.Addr t) (some n) rest → c.number a 8 = some n.val
  /-- The loader reads this table and no other one. No copy goes to the same address. -/
  table : ∃ startup packed main jumps found sites, FileRows.Tables c.bytes startup c.view packed main jumps ∧ Relr.Elf.table c.bytes c.view.segments c.view.tags 36 35 37 8 = .ok found ∧
    Relr.readIncremental (Relr.Elf.payload c.bytes found) = some sites ∧ a ∈ sites
  copies : ∀ x ∈ c.view.entries, x.site = a → x.code ≠ 5

/-- **The word of an address that moves with the file**: the loader fills it by a relocation of its own or by the packed table, which counts on the number that Bald stores there. -/
theorem address_filled {o : bald_output_dyn_records.got.Slots (σ := τ)} {t t'} {n : Std.U64} (machine : c.view.machine = .x86) (arch : o.arch = .X86_64) (finds : GotRecords.Finds o n true t')
    (pieces : bald_output_dyn_records.bald_reloc.merged_got_value o.files o.placements o.merged (t',0#i64) = ok (.Ok none)) (untagged : GotRecords.tag o t' = ok none)
    (own : ∀ m, o.recorded (.Addr t') = ok (.Ok (some m)) → By c a 8 0 m.val)
    (table : o.packed = true → s.tags = none ∧ GotStores.Address s n t ∧ GotStores.Filled s false t ∧ Packed s c t a)
    (moves : c.immobile k = false) (stands : c.stands k n.val 0 true = true)
    (inside : (∃ g i off, c.place k = .inside g i off) ∨ (∃ l i, c.place k = .shared l i) ∨ ∃ m, c.place k = .layout m) : Spots.holds c .address k a = true := by
  refine GotRecords.moved arch finds pieces untagged machine own (fun none_ => ?_) moves stands inside
  have packed : o.packed = true := by
    have run := GotRecords.recorded arch (entry := .Addr t') (by rfl) finds pieces untagged
    cases h : o.packed with
    | true => rfl
    | false => simp [run,h] at none_
  obtain ⟨tags,at_,free,number,⟨_,_,_,_,_,_,tables,found,read,mem⟩,copies⟩ := table packed
  have gives := GotStores.address (entry := .Addr t) (merged := none) trivial (by rfl) tags at_ free (fun h => (h rfl).elim) (fun _ => rfl)
  simp only [Bool.false_eq_true,ite_false,Option.getD_none,GotStores.plus_zero] at gives
  obtain ⟨m,has_,by_⟩ := packed_site machine tables found read mem copies
  cases has_.symm.trans (number _ _ gives)
  exact by_

#print axioms address_filled
#print axioms offset_filled
#print axioms pair_filled
#print axioms single_filled
#print axioms descriptor_filled
end GotFilled
