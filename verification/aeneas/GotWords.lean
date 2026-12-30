import ContentsStage
import FileRows

/-! What a word of the GOT needs so that it holds what its slot is for (`Spots.holds`), one theorem for each way in which a linker fills such a word on x86-64: a relocation
with the symbol of a library, one that only knows this file, or a stored number. -/
namespace GotWords
open SystemLink SystemLink.Meaning SystemLink.Stages
variable {c : Case} {a row n : Nat} {k : Key}

/-- The loader fills this word by such a relocation. -/
def By (c : Case) (a code row addend : Nat) : Prop := c.view.sites[a]? = some ⟨a,code,row,addend⟩

/-- The word has this number, also once the file is loaded. -/
structure Stays (c : Case) (a n : Nat) : Prop where
  free : c.view.sites[a]? = none
  number : c.number a 8 = some n
  still : c.file.still a 8 = true

/-- **A relocation of the file fills its word**, if no copy goes to the same address. -/
theorem row_listed (machine : c.view.machine = .x86) {e : Entry} (mem : e ∈ c.view.entries) (copies : ∀ x ∈ c.view.entries, x.site = e.site → x.code ≠ 5) :
    By c e.site e.code e.row e.addend := by
  have read := c.file.read
  obtain ⟨xs,ys,all⟩ := List.append_of_mem mem
  have apart := read.apart
  unfold View.writes at apart
  have apart := (List.pairwise_append.mp apart).1
  rw [show c.file.view.entries = xs ++ e :: ys from all,List.map_append,List.map_cons,List.pairwise_append] at apart
  have apart := (List.pairwise_cons.mp apart.2.1).1
  unfold By
  rw [show c.view.sites = _ from read.sites,show c.file.view.entries = xs ++ e :: ys from all,List.foldl_append,List.foldl_cons,FileRows.insert_other,Std.HashMap.getElem?_insert_self]
  intro x mem' same
  have := apart _ (List.mem_map_of_mem mem')
  have one := FileRows.writes_some (v := c.file.view) (b := c.file.bytes) machine (copies e mem rfl)
  have two := FileRows.writes_some (v := c.file.view) (b := c.file.bytes) machine (copies x (by rw [all]; simp [mem']) same)
  simp only at this
  omega

/-- A word without a relocation. -/
theorem unlisted (none_ : ∀ x ∈ c.view.entries, x.site ≠ a) : c.view.sites[a]? = none := by
  rw [show c.view.sites = _ from c.file.read.sites,FileRows.insert_other (a := a) c.file.view.entries _ none_]
  simp

theorem word_by {code addend : Nat} (machine : c.view.machine = .x86) (h : By c a code row addend) : c.view.word c.bytes a = match Machine.x86.request code with
    | some .relative => some (.moved addend) | some .pointer => some (.found row addend) | some .slot => some (.found row 0) | some .jump => some (.found row 0)
    | some .module => some (.module row) | some .block => some (.block row addend) | some .thread => some (.thread row addend) | _ => none := by
  unfold By at h
  unfold View.word
  rw [h,machine]
  simp only []
  generalize Machine.x86.request code = r
  rcases r with _ | r
  · rfl
  cases r <;> rfl

theorem word_stays (machine : c.view.machine = .x86) (h : Stays c a n) : c.view.word c.bytes a = some (.fixed n) := by
  obtain ⟨p,at_,value⟩ := Option.map_eq_some_iff.mp h.number
  have at_ : c.view.offset c.bytes a (Machine.word .x86) = some p := at_
  unfold View.word
  rw [h.free,machine]
  simp only [at_,Option.map_some,← value]
  simp [Machine.format,Relr.Elf.Format.address,Relr.Elf.Format.number]

/-! ## Addresses -/

/-- `R_X86_64_GLOB_DAT` with the symbol of the name. The type for calls would not do (`Case.points`). -/
theorem address_found (machine : c.view.machine = .x86) {addend : Nat} (by_ : By c a 6 row addend) (finds : c.finds k row = true) : Spots.holds c .address k a = true := by
  have := word_by machine by_
  rw [show Machine.x86.request 6 = some .slot by decide] at this
  unfold Spots.holds Case.points
  have code : c.view.machine.request 6 = some .slot := by rw [machine]; decide
  simp [this,finds,show c.view.sites[a]? = _ from by_,code]

/-- `R_X86_64_RELATIVE` with the address of the name, if this is no number (`Case.immobile`). -/
theorem address_moved (machine : c.view.machine = .x86) (by_ : By c a 8 0 n) (small : n < 2^64) (moves : c.immobile k = false) (stands : c.stands k n 0 true = true)
    (inside : (∃ g i off, c.place k = .inside g i off) ∨ (∃ l i, c.place k = .shared l i) ∨ ∃ m, c.place k = .layout m) : Spots.holds c .address k a = true := by
  have := word_by machine by_
  rw [show Machine.x86.request 8 = some .relative by decide] at this
  have same : (((n : Int)-0) % 2^64).toNat = n := by omega
  unfold Spots.holds Case.points
  simp only [this,same]
  rcases inside with ⟨_,_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,h⟩ <;> simp [h,stands,moves]

/-- A site of the packed table: the loader adds the load address to what the word holds. No copy goes to the same address. -/
theorem packed_site {startup : Option (Nat × Nat)} {packed main jumps : List Entry} (machine : c.view.machine = .x86) (tables : FileRows.Tables c.bytes startup c.view packed main jumps)
    {t : Option Relr.Elf.Table} {sites : List Nat} (table : Relr.Elf.table c.bytes c.view.segments c.view.tags 36 35 37 8 = .ok t)
    (read : Relr.readIncremental (Relr.Elf.payload c.bytes t) = some sites) (mem : a ∈ sites) (copies : ∀ x ∈ c.view.entries, x.site = a → x.code ≠ 5) :
    ∃ n, c.number a 8 = some n ∧ By c a 8 0 n := by
  obtain ⟨t',sites',table',read',all⟩ := tables.sites
  cases table.symm.trans table'
  cases read.symm.trans read'
  obtain ⟨e,own,is⟩ : ∃ e ∈ packed, FileRows.packed c.bytes c.view.segments a = some e := by
    obtain ⟨e,own,is⟩ := FileRows.mapM_mem all mem
    exact ⟨e,by simpa using own,is⟩
  obtain ⟨o,at_,rfl⟩ := Option.map_eq_some_iff.mp is
  refine ⟨_,?_,row_listed (e := ⟨a,8,0,_⟩) machine (tables.all ▸ List.mem_append_left _ (List.mem_append_left _ own)) copies⟩
  unfold Case.number
  rw [show c.near a 8 = some o from at_]
  rfl

/-- The address itself, in a file that is not moved. -/
theorem address_stored (machine : c.view.machine = .x86) (fixed : c.view.kind = 2) (h : Stays c a n) (small : n < 2^64) (stands : c.stands k n 0 true = true)
    (known : c.place k = .missing → n = 0 ∧ (c.dynamic k = false ∨ c.absent k = true)) : Spots.holds c .address k a = true := by
  have := word_stays machine h
  have same : (((n : Int)-0) % 2^64).toNat = n := by omega
  unfold Spots.holds Case.points
  simp only [this,same,h.still,stands,Bool.true_and,fixed]
  cases p : c.place k <;> simp
  exact ⟨(known p).1,(known p).2⟩

/-- An absolute value, in any file. -/
theorem address_absolute (machine : c.view.machine = .x86) (h : Stays c a n) (small : n < 2^64) (at_ : c.place k = .absolute n) : Spots.holds c .address k a = true := by
  have := word_stays machine h
  have same : (((n : Int)-0) % 2^64).toNat = n := by omega
  unfold Spots.holds Case.points Case.stands
  simp only [this,same,h.still,at_]
  simp

/-- An optional name that nothing defines is a null pointer, if the loader does not look for it or the program has settled that it is missing. -/
theorem address_missing (machine : c.view.machine = .x86) (h : Stays c a 0) (at_ : c.place k = .missing) (quiet : c.dynamic k = false ∨ c.absent k = true) : Spots.holds c .address k a = true := by
  have := word_stays machine h
  unfold Spots.holds Case.points Case.stands
  simp [this,h.still,at_,quiet]

/-! ## Offsets from the thread pointer -/

/-- Addresses count modulo 2^64. -/
theorem owns_wrap {x y : Int} (same : x % 2^64 = y % 2^64) (h : c.owns k x 0 = true) : c.owns k y 0 = true := by
  unfold Case.owns at h ⊢
  simpa only [Int.sub_zero,same] using h

theorem owns_missing {x : Int} (h : c.place k = .missing) : c.owns k x 0 = true := by
  unfold Case.owns
  rw [h]

/-- `R_X86_64_TPOFF64` with the symbol of the name. -/
theorem thread_found (machine : c.view.machine = .x86) (by_ : By c a 18 (row+1) 0) (finds : c.finds k (row+1) = true) : Spots.holds c .threadOffset k a = true := by
  have := word_by machine by_
  rw [show Machine.x86.request 18 = some .thread by decide] at this
  unfold Spots.holds Case.initial
  simp [this,finds]

/-- `R_X86_64_TPOFF64` with the place in the block of this file. -/
theorem thread_own (machine : c.view.machine = .x86) (by_ : By c a 18 0 n) (owns : c.owns k (c.block.1+n) 0 = true) : Spots.holds c .threadOffset k a = true := by
  have := word_by machine by_
  rw [show Machine.x86.request 18 = some .thread by decide] at this
  unfold Spots.holds Case.initial Case.distance
  simp [this,owns]

/-- The offset itself, in a program. -/
theorem thread_stored (machine : c.view.machine = .x86) (program : c.shared = false) (h : Stays c a n) (owns : c.owns k ((c.block.2+n) % 2^64 : Nat) 0 = true) :
    Spots.holds c .threadOffset k a = true := by
  have := word_stays machine h
  unfold Spots.holds Case.initial Case.distance
  simp only [this,program,h.still,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false,Option.any_some]
  exact owns

/-! ## Modules -/

/-- `R_X86_64_DTPMOD64` and `R_X86_64_DTPOFF64` with the symbol of the name. -/
theorem general_found (machine : c.view.machine = .x86) (one : By c a 16 (row+1) 0) (two : By c (a+8) 17 (row+1) 0) (finds : c.finds k (row+1) = true) :
    Spots.holds c .general k a = true := by
  have one := word_by machine one
  have two := word_by machine two
  rw [show Machine.x86.request 16 = some .module by decide] at one
  rw [show Machine.x86.request 17 = some .block by decide] at two
  unfold Spots.holds Case.general
  simp [one,two,finds]

/-- The module of this file, by `R_X86_64_DTPMOD64` or, in a program, as the number one. -/
theorem self_exact (machine : c.view.machine = .x86) (h : By c a 16 0 0 ∨ c.shared = false ∧ Stays c a 1) : c.self a = true := by
  unfold Case.self
  rcases h with h | ⟨program,h⟩
  · have := word_by machine h
    rw [show Machine.x86.request 16 = some .module by decide] at this
    simp [this]
  · simp [word_stays machine h,program,h.still]

/-- This file's module with a stored offset. -/
theorem general_own (machine : c.view.machine = .x86) (one : By c a 16 0 0 ∨ c.shared = false ∧ Stays c a 1) (two : Stays c (a+8) n) (owns : c.owns k (c.block.1+n) 0 = true) :
    Spots.holds c .general k a = true := by
  have self := self_exact machine one
  have two' := word_stays machine two
  show c.general a k = true
  unfold Case.general
  split
  · rename_i h; rw [two'] at h; cases h
  · rename_i m h
    rw [two'] at h
    cases h
    simp [self,two.still,owns]
  · rename_i no _
    exact (no n two').elim

/-- The entry for local-dynamic accesses. -/
theorem module_own (machine : c.view.machine = .x86) (one : By c a 16 0 0 ∨ c.shared = false ∧ Stays c a 1) (two : Stays c (a+8) 0) : Spots.holds c .module k a = true := by
  unfold Spots.holds
  simp [self_exact machine one,word_stays machine two]

/-! ## Descriptors -/

/-- `R_X86_64_TLSDESC` with the symbol of the name. -/
theorem descriptor_found (machine : c.view.machine = .x86) (by_ : By c a 36 (row+1) 0) (finds : c.finds k (row+1) = true) : Spots.holds c .descriptor k a = true := by
  unfold By at by_
  unfold Spots.holds
  simp [by_,machine,finds,show Machine.x86.request 36 = some .descriptor by decide]

/-- `R_X86_64_TLSDESC` with the place in the block of this file, or its start for `_TLS_MODULE_BASE_`. -/
theorem descriptor_own (machine : c.view.machine = .x86) (by_ : By c a 36 0 n) (owns : c.label k = Case.moduleBase ∨ c.owns k (c.block.1+n) 0 = true) :
    Spots.holds c .descriptor k a = true := by
  unfold By at by_
  unfold Spots.holds
  simp only [by_,machine,show Machine.x86.request 36 = some .descriptor by decide,Option.any_some,beq_self_eq_true,Bool.true_and,bne_self_eq_false,Bool.false_eq_true,ite_false,
    Bool.or_eq_true,beq_iff_eq]
  exact owns

#print axioms row_listed
#print axioms unlisted
#print axioms address_found
#print axioms address_moved
#print axioms packed_site
#print axioms address_stored
#print axioms address_absolute
#print axioms address_missing
#print axioms thread_found
#print axioms thread_own
#print axioms thread_stored
#print axioms general_found
#print axioms self_exact
#print axioms general_own
#print axioms module_own
#print axioms descriptor_found
#print axioms descriptor_own
end GotWords
