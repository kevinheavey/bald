import ApplyRun
import ApplyAbsent
import SystemLinkMachine
import SectionFields

/-! A section of a static executable. Every relocation against an ordinary
symbol stores the field that the reference stores. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkBytes
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}

/-- The reference's encoder gives the bytes that Rust stores. -/
theorem store_little (w n : Nat) : SystemLink.Machine.x86.store w n = bytes (little w n) := by
  have all (w n : Nat) : Relr.Elf.digits w n = (little w n).map raw := by
    induction w generalizing n with
    | zero => rfl
    | succ w ih =>
      have one : raw (byte n) = n.toUInt8 := by
        rw [raw_ofNat (byte n) (byte n).val rfl]
        apply UInt8.toNat_inj.mp
        change (n % 2 ^ 8) % 2 ^ 8 = n % 2 ^ 8
        omega
      rw [Relr.Elf.digits, little, List.map_cons, ih, one]
  change (⟨(Relr.Elf.digits w n).toArray⟩ : ByteArray) = _
  rw [all]; apply ByteArray.ext; simp [bytes, List.data_toByteArray]

/-- A number of `w` bytes is below `256 ^ w`. -/
theorem unsigned_small (l : List Std.U8) : Stub.unsigned l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [Stub.unsigned]
  | cons b l ih =>
    have := b.hBounds
    rw [Stub.unsigned, List.length_cons, show 8 * (l.length + 1) = 8 * l.length + 8 by omega, Nat.pow_add]
    simp at this ⊢; omega

/-- The reference's reading of a field. -/
theorem number_small (l : List Std.U8) (p n : Nat) (fits : p + n ≤ l.length) : SystemLink.Machine.x86.read (bytes l) p n < 2 ^ (8 * n) := by
  change Relr.Elf.number (bytes l) p n < _
  have h := LinkFields.field_unsigned l p n fits
  simp only [CoreLink.field, bytes_size, fits, ite_true, Except.ok.injEq] at h
  rw [h]
  have := unsigned_small (Stub.field l p n)
  rwa [show (Stub.field l p n).length = n by simp [Stub.field]; omega] at this

/-- A relocation with what the reference knows about it. For a symbol in a
merged section, `value` is the address of its fragment. -/
structure Known where
  rela : bald_elf_abi.Rela
  type : Std.U32
  symbol : Std.U32
  offset : Std.Usize
  value : Std.I64
  addend : Std.I64
  meaning : SystemLink.Meaning
  address : Nat
  rule : SystemLink.Rule

def Known.field (x : Known) : Field :=
  ⟨x.offset.val, x.rule, SystemLink.reduce x.rule.fit (x.rule.value.compute x.meaning x.addend.val x.address)⟩

variable (M : Bool) (look : Lookups L) (S : Section (σ := σ)) (size : Nat)

/-- What both kinds of symbol have in common: the linker's tables say what the
reference says, and the field is in the section. -/
structure Agrees (x : Known) : Prop where
  rule : SystemLink.X86.rule x.type.val = some x.rule
  finds : ∀ s, Finds s (input S x.rela x.type x.symbol x.offset x.value x.addend) x.meaning x.type.val
  place : At (input S x.rela x.type x.symbol x.offset x.value x.addend).place x.address
  room : x.offset.val + x.rule.width ≤ size

/-- The symbol is an ordinary one, weak and undefined, or in a merged section. Looking a fragment
up changes the state of the lookups. -/
inductive Reads (x : Known) : L → L → Prop
  | plain {l} (p : Plain M look l S x.rela x.type x.symbol x.offset x.value x.addend) : Reads x l l
  | absent {l} (p : Absent M look l S x.rela x.type x.symbol x.offset x.addend) (zero : x.value = 0#i64) : Reads x l l
  | merged {l l' w} (p : Merged M look l l' S x.rela x.type x.symbol x.offset w) (value : x.value = UScalar.hcast .I64 w)
      (none_ : x.addend = 0#i64)
      (flag : ∃ f, S.symbol_flags.val[x.symbol.val]? = some f ∧ f &&& SPECIAL ≠ 0#u8) : Reads x l l'

/-- The records of the table that are not `R_X86_64_NONE` agree, with the lookups as the ones before them left them. -/
inductive Follows : List bald_elf_abi.Rela → List Known → L → L → Prop
  | nil {l} : Follows [] [] l l
  | skip {r rs xs l l'} (quiet : Quiet S r size) (rest : Follows rs xs l l') : Follows (r :: rs) xs l l'
  | cons {x rs xs l l1 l'} (agrees : Agrees S size x) (reads : Reads M look S x l l1) (rest : Follows rs xs l1 l') :
      Follows (x.rela :: rs) (x :: xs) l l'

variable {M look S size}

theorem stored_length (r : SystemLink.Rule) (m : SystemLink.Meaning) (a : Int) (f o : Nat) : (stored r m a f o).length = r.width := little_length _ _

omit [ForeignCalls σ] in
/-- A symbol with a special flag takes the slow path. -/
theorem slow_special {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {s : Slice Std.U8} (rec : Record S r t n k)
    (same : S.values.val.length = S.symbol_flags.val.length) (flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& SPECIAL ≠ 0#u8) :
    row.Section.direct S s r = ok (false, s) := by
  obtain ⟨f, flag, special⟩ := flag
  rcases direct_word (s := s) rec same with h | ⟨_, _, _, hit⟩
  · exact h
  · have here := hit.flag
    rw [flag] at here
    cases here
    exact absurd hit.free special

/-- The loop stores the field of one record, if the value fits. What `Finds` says about the section only has to hold for this one. -/
theorem known_turn (D I d : Bool) (same : S.values.val.length = S.symbol_flags.val.length) {x : Known} {l l1 : L} {s : Slice Std.U8}
    (known : SystemLink.X86.rule x.type.val = some x.rule) (finds : Finds s (input S x.rela x.type x.symbol x.offset x.value x.addend) x.meaning x.type.val)
    (place : At (input S x.rela x.type x.symbol x.offset x.value x.addend).place x.address) (room : x.offset.val + x.rule.width ≤ s.val.length) (reads : Reads M look S x l l1) (holds : x.rule.holds x.field.value = true) (big : Roomy s) :
    ∃ u : Slice Std.U8, u.val = s.val.setSlice! x.offset.val (stored x.rule x.meaning x.addend.val x.address
      (SystemLink.Machine.x86.read (bytes s.val) x.offset.val x.rule.width)) ∧ (row.Section.direct S s x.rela = ok (true, u) ∧ l1 = l ∨
        row.Section.direct S s x.rela = ok (false, s) ∧ row.Section.row M D I look S l d s x.rela = ok (.Ok false, l1, d, u)) := by
  have old := number_small s.val x.offset.val x.rule.width room
  cases reads with
  | plain p =>
    obtain ⟨u, is, way⟩ := field_step D I d p same x.meaning x.address _ known finds place holds old big room
    exact ⟨u, is, way.imp_left (⟨·, rfl⟩)⟩
  | absent p zero =>
    rw [zero] at finds place
    obtain ⟨u, is, way⟩ := absent_step D I d p same x.meaning x.address _ known finds place holds old big room
    exact ⟨u, is, way.imp_left (⟨·, rfl⟩)⟩
  | @merged _ w p value none_ flag =>
    simp only [Known.field] at holds
    rw [value, none_] at finds place
    rw [none_] at holds ⊢
    obtain ⟨u, put, is⟩ := merged_written I p.toRecord x.meaning x.address _ known finds place holds old big room
    exact ⟨u, is, .inr ⟨slow_special p.toRecord same flag, row_kept D I d p.unedited (general_merged D I d p (by omega) put)⟩⟩

theorem known_step (D I d : Bool) (same : S.values.val.length = S.symbol_flags.val.length) {x : Known} {l l1 : L} {s : Slice Std.U8}
    (a : Agrees S s.val.length x) (reads : Reads M look S x l l1) (holds : x.rule.holds x.field.value = true) (big : Roomy s) :
    ∃ u : Slice Std.U8, u.val = s.val.setSlice! x.offset.val (stored x.rule x.meaning x.addend.val x.address
      (SystemLink.Machine.x86.read (bytes s.val) x.offset.val x.rule.width)) ∧ (row.Section.direct S s x.rela = ok (true, u) ∧ l1 = l ∨
        row.Section.direct S s x.rela = ok (false, s) ∧ row.Section.row M D I look S l d s x.rela = ok (.Ok false, l1, d, u)) :=
  known_turn D I d same a.rule (a.finds s) a.place a.room reads holds big

/-- The loop writes what the reference's loop over the same fields writes. -/
theorem fields_written (D I : Bool) (same : S.values.val.length = S.symbol_flags.val.length) (relas : bald_reloc_records.Relocations)
    (stop : Std.Usize) {rs : List bald_elf_abi.Rela} {xs : List Known} {l l' : L} (all : Follows M look S size rs xs l l')
    (fit : ∀ x ∈ xs, x.rule.holds x.field.value = true) (first : Std.Usize) (s : Slice Std.U8) (d : Bool)
    (count : first.val + rs.length = stop.val)
    (read : ∀ j (h : j < rs.length) (i : Std.Usize), i.val = first.val + j → bald_reloc_records.Relocations.at relas i = ok rs[j])
    (long : s.val.length = size) (big : Roomy s) :
    ∃ u ps, Turns M D I look S relas stop l' d u first l d s ps ∧ (xs.map Known.field).foldlM Field.put (bytes s.val) = .ok (bytes u.val) := by
  induction all generalizing first s with
  | nil => exact ⟨s, [], .done (by simpa using count.ge), rfl⟩
  | @skip r rs xs l l' quiet _ ih =>
    simp only [List.length_cons] at count
    have top : stop.val ≤ Std.Usize.max := by scalar_tac
    obtain ⟨m, _, _, next⟩ := Straight.plusSize first 1#usize (by simp; omega)
    have next : m.val = first.val + 1 := next
    obtain ⟨w, ps, rest, puts⟩ := ih fit m s (by omega)
      (fun j h i at_ => by have := read (j + 1) (by simp; omega) i (by omega); simpa using this) long big
    obtain ⟨slow, way⟩ := row_quiet (M := M) (look := look) (l := l) D I d (long ▸ quiet)
    exact ⟨w, _, .turn (by omega) ⟨r, read 0 (by simp) first (by simp), Stores.none s, .inr ⟨false, slow, way, by simpa using next⟩⟩ rest, by simpa using puts⟩
  | @cons x rs xs l l1 l' a reads _ ih =>
    subst long
    have room := a.room
    obtain ⟨u, is, way⟩ := known_step D I d same a reads (fit x (by simp)) big
    have len : u.val.length = s.val.length := by rw [is, List.length_setSlice!]
    simp only [List.length_cons] at count
    have top : stop.val ≤ Std.Usize.max := by scalar_tac
    obtain ⟨m, _, _, next⟩ := Straight.plusSize first 1#usize (by simp; omega)
    have next : m.val = first.val + 1 := next
    obtain ⟨w, ps, rest, puts⟩ := ih (fun y m => fit y (List.mem_cons_of_mem _ m)) m u (by omega)
      (fun j h i at_ => by have := read (j + 1) (by simp; omega) i (by omega); simpa using this)
      len (by unfold Roomy at big ⊢; rw [len]; exact big)
    have st : Stores s [(x.offset.val, _)] u := Stores.one (by rw [stored_length]; exact room) is
    refine ⟨w, _, .turn (by omega) ⟨x.rela, read 0 (by simp) first (by simp), st, ?_⟩ rest, ?_⟩
    · rcases way with ⟨h, k⟩ | ⟨h, g⟩
      · exact .inl ⟨h, next, k, rfl⟩
      · exact .inr ⟨false, h, g, by simpa using next⟩
    · have one : Field.put (bytes s.val) x.field = .ok (bytes u.val) := by
        rw [is, ← LinkFields.patched _ _ _ (by rw [stored_length]; exact room)]
        simp only [Field.put, Known.field, store_little, stored]
      rw [List.map_cons, List.foldlM_cons, one]; exact puts

/-- The whole loop over a section of such relocations. -/
theorem section_written (D I : Bool) (same : S.values.val.length = S.symbol_flags.val.length) (relas : bald_reloc_records.Relocations)
    (first stop : Std.Usize) {rs : List bald_elf_abi.Rela} {xs : List Known} {l l' : L} (s : Slice Std.U8)
    (all : Follows M look S s.val.length rs xs l l') (fit : ∀ x ∈ xs, x.rule.holds x.field.value = true)
    (count : first.val + rs.length = stop.val)
    (read : ∀ j (h : j < rs.length) (i : Std.Usize), i.val = first.val + j → bald_reloc_records.Relocations.at relas i = ok rs[j])
    (big : Roomy s) :
    ∃ u : Slice Std.U8, run M D I look S l s relas first stop = ok (.Ok false, l', u) ∧
      (xs.map Known.field).foldlM Field.put (bytes s.val) = .ok (bytes u.val) := by
  obtain ⟨u, _, turns, puts⟩ := fields_written D I same relas stop all fit first s false count read rfl big
  exact ⟨u, turns.run, puts⟩

/-- The field that the static reference (`LinkLayout`) plans for a relocation: the same place and addend, and a
target that the linker's tables name. An offset from the thread pointer becomes an address with another addend. -/
inductive Planned (start : Nat) (x : Known) (f : LinkLayout.Field) : Prop
  | plain (kind : LinkObjects.kindOf x.type.val = .ok f.kind) (file : f.file = start + x.offset.val) (place : f.place = x.address)
      (addend : f.addend = x.addend.val) (names : Names x.meaning f)
  | thread (kind : (x.type.val = 18 ∧ f.kind = .abs64) ∨ (x.type.val = 23 ∧ f.kind = .signed32)) (file : f.file = start + x.offset.val)
      (place : f.place = x.address) (addend : f.addend = LinkLayout.signed64 (x.addend.val - x.meaning.thread))
      (target : x.meaning.symbol = f.target)

theorem Planned.like {start : Nat} {x : Known} {f : LinkLayout.Field} (h : Planned start x f)
    (rule : SystemLink.X86.rule x.type.val = some x.rule) : x.field.Like (fieldOf start f) := by
  cases h with
  | plain kind file place addend names =>
    have real : f.kind ≠ .literal := by
      intro lit
      rw [lit] at kind
      unfold LinkObjects.kindOf at kind
      split at kind <;> cases kind
    have same := rule_kind kind
    rw [rule] at same
    have eq : x.field = fieldOf start f := by
      rw [← field_known names file real]
      unfold Known.field
      rw [Option.some.inj same, addend, place]
    rw [eq]
    exact ⟨fun _ => rfl, rfl⟩
  | thread kind file place addend target =>
    unfold Known.field
    rw [← place]
    exact field_thread kind rule target addend file

theorem Follows.agree {rs : List bald_elf_abi.Rela} {xs : List Known} {l l' : L} (h : Follows M look S size rs xs l l') : ∀ x ∈ xs, Agrees S size x := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | cons a _ _ ih => exact List.forall_mem_cons.mpr ⟨a, ih⟩

/-- Both references accept the same values. -/
theorem planned_fit {start : Nat} {xs : List Known} {fs : List LinkLayout.Field} (agree : ∀ x ∈ xs, Agrees S size x)
    (plan : List.Forall₂ (Planned start) xs fs) :
    (∀ f ∈ fs, (fieldOf start f).rule.holds (fieldOf start f).value = true) ↔ ∀ x ∈ xs, x.rule.holds x.field.value = true := by
  induction plan with
  | nil => simp
  | cons h _ ih =>
    rw [List.forall_mem_cons, List.forall_mem_cons, ih fun y m => agree y (List.mem_cons_of_mem _ m),
      ← (h.like (agree _ (by simp)).rule).holds]
    rfl

/-- The loop stores the fields that the static reference plans for the section, if all of them fit. This is
`run` of `Relocated` in BaldStageFields. -/
theorem section_planned (D I : Bool) (same : S.values.val.length = S.symbol_flags.val.length) (relas : bald_reloc_records.Relocations)
    (first stop : Std.Usize) {rs : List bald_elf_abi.Rela} {xs : List Known} {l l' : L} (s : Slice Std.U8)
    (all : Follows M look S s.val.length rs xs l l')
    (count : first.val + rs.length = stop.val)
    (read : ∀ j (h : j < rs.length) (i : Std.Usize), i.val = first.val + j → bald_reloc_records.Relocations.at relas i = ok rs[j])
    (big : Roomy s) (start : Nat) {fs : List LinkLayout.Field} (plan : List.Forall₂ (Planned start) xs fs)
    (fit : ∀ f ∈ fs, (fieldOf start f).rule.holds (fieldOf start f).value = true) :
    ∃ u : Slice Std.U8, run M D I look S l s relas first stop = ok (.Ok false, l', u) ∧
      (fs.map (fieldOf start)).foldlM Field.put (bytes s.val) = .ok (bytes u.val) := by
  have agree := all.agree
  obtain ⟨u, runs, puts⟩ := section_written D I same relas first stop s all ((planned_fit agree plan).mp fit) count read big
  refine ⟨u, runs, ?_⟩
  rw [← puts]
  generalize bytes s.val = b
  clear puts runs read count all fit
  induction plan generalizing b with
  | nil => rfl
  | @cons x f xs fs h _ ih =>
    simp only [List.map_cons, List.foldlM_cons]
    rw [(h.like (agree x (by simp)).rule).put b]
    congr 1
    funext c
    exact ih (fun y m => agree y (List.mem_cons_of_mem _ m)) c

#print axioms section_written
#print axioms section_planned

end Apply
