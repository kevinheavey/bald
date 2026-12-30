import ScanSlots
import FileNotes
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! **From the tables of a link to its sections.** If the tables hold what the scans of all files note, the slots are enough for the link. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Imports Scan.Slots
open bald_reloc_scan_loop (FileCx)
open bald_reloc_records
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
open SystemLink (Reloc Rule X86.rule Key Slot Atom Contribution)
open SystemLink.Stages.Slots (serves source bound absent indirect program)
open SystemLink.Stages (Slots SlotTables)
open SystemLink.Meaning (Selection)

variable {σ : Type} [Foreign σ] [Calls σ]
variable {p : Selection} {changes : SystemLink.Meaning.Section → Nat → Bool} {a : Atom}
variable {cx : FileCx} {text : X86Section} {rows : Relocations} {head : bald_elf_abi.Shdr}
variable {t : SlotTables} {K : GotTarget → Key} {field : bald_input_types.SectionRelocationId → SystemLink.Meaning.Section × Nat}
  {constant : bald_input_types.SectionRelocationId → Prop} {b : Demands}
variable {uses : Nat → List (Id × ImportKind)} {new : Nat → List GotEntry} {left : Nat → Bool} {named stub : Nat → List GotTarget}

/-- What a field with a size asks of its symbol: a protected symbol of the image is bound here, and a weak name without a definition stays without one in an
executable. LLD mode has a field in read-only data that gets the size of a copy, which is not covered. -/
structure Sized (p : Selection) (cx : FileCx) (text : X86Section) (r : bald_elf_abi.Rela) (k : Key) : Prop where
  copy : cx.common.lld = false ∨ cx.shared = true ∨ text.writable = true
  own : ∀ g f x, Names cx r g → cx.global_flags.val[g.val]? = some f → cx.common.resolution.globals.val[g.val]? = some x → f &&& 8#u8 = 0#u8 → x.visibility = 3#u8 → cx.common.lld = false →
    bound p k = false
  zero : ∀ g f, Names cx r g → cx.global_flags.val[g.val]? = some f → f &&& 32#u8 ≠ 0#u8 → cx.common.pic = false ∨ cx.shared = false → absent p k = true

/-- **The section `a` of the reference is the one that Bald has scanned**, with the rows `rows`: relocation `n` is row `place n`. The reference leaves out rows of type 0 only. -/
structure Matched (t : SlotTables) (p : Selection) (changes : SystemLink.Meaning.Section → Nat → Bool) (a : Atom) (K : GotTarget → Key)
    (field : bald_input_types.SectionRelocationId → SystemLink.Meaning.Section × Nat) (constant : bald_input_types.SectionRelocationId → Prop) (cx : FileCx) (shndx : Nat) (text : X86Section)
    (rows : Relocations) (head : bald_elf_abi.Shdr) (new : Nat → List GotEntry) (place : Nat → Std.Usize) : Prop where
  row : ∀ n < (source p a).relocs.size, ∃ r, Relocations.get rows (place n) = ok (some r) ∧ (Scan.Static.row r).code ≠ 0 ∧ Agreed p a n K text cx r ∧
    (ifuncsOf cx r ≠ [] → bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = false) ∧
    ((Scan.Static.row r).code ∈ sizes → Sized p cx text r (p.link.key a.file (source p a).relocs[n]!.symbol)) ∧
    (Scan.Static.Resolver cx.obj (Scan.Static.row r).symbol → p.link.name (p.link.key a.file (source p a).relocs[n]!.symbol) = "__tls_get_addr") ∧
    (constant (ident shndx (place n).val) → (Scan.Static.row r).code = 1 ∧ Settled t p (p.link.key a.file (source p a).relocs[n]!.symbol) (if cx.has_ifuncs then stubsOf cx head r else []))
  next : ∀ n < (source p a).relocs.size, ∀ (i : Std.Usize) r, i.val + 1 = (place n).val → Relocations.get rows i = ok (some r) → (Scan.Static.row r).code ≠ 0 → ∃ m, m + 1 = n ∧ place m = i
  field : ∀ n < (source p a).relocs.size, field (ident shndx (place n).val) = ((a.file,a.data.index),(source p a).relocs[n]!.offset)
  /-- The linker changes each instruction whose slot is not noted. -/
  changed : ∀ n < (source p a).relocs.size, ∀ q, (X86.rule (source p a).relocs[n]!.code).bind (·.value.slot) = some q → (∀ e ∈ new (place n).val, slotKind e ≠ some q) →
    changes (a.file,a.data.index) n = true

private theorem Asked.takes {pie : Bool} {i : Std.Usize} {r uses new m} (h : Asked pie cx text rows i r uses new m) : m.val = 0 ∨ m.val = 1 ∧ ∃ y,
    (∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok (some y)) ∧ Call (nats text.bytes) cx.obj (row r) (row y) ∧
      ∀ e ∈ new, slotKind e ≠ some .general ∧ slotKind e ≠ some .module := by
  cases h with
  | own_call y _ there call => exact .inr ⟨rfl,y,there,call,by simp⟩
  | call y _ _ _ _ there call => exact .inr ⟨rfl,y,there,call,by simp [slotKind]⟩
  | _ => exact .inl rfl

private theorem Sizes.type_ {r uses late} (h : Sizes cx text r uses late) : (row r).code ∈ sizes := by cases h <;> assumption

private theorem rowed_of {n : Nat} {r : bald_elf_abi.Rela} {shndx j : Nat} {left : Nat → Bool} (agreed : Agreed p a n K text cx r)
    (at_ : field (ident shndx j) = ((a.file,a.data.index),(source p a).relocs[n]!.offset)) (word : (Scan.Static.row r).code = 1 → left j = true)
    (settled : constant (ident shndx j) → (Scan.Static.row r).code = 1 ∧ Settled t p (p.link.key a.file (source p a).relocs[n]!.symbol) (if cx.has_ifuncs then stubsOf cx head r else [])) :
    Rowed t p a n K field constant text cx head r (fields shndx left j) :=
  { agreed with word := fun one => ⟨ident shndx j,by simp [fields,word one],at_,fun c => (settled c).2⟩ }

/-- What the rows of a section of an executable ask for. `program_section` proves that the scan notes it. `n` counts the rows that a rewritten access takes besides its own. -/
structure ProgramRows (pie : Bool) (cx : FileCx) (text : X86Section) (rows : Relocations) (head : bald_elf_abi.Shdr) (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry)
    (n : Nat → Std.Usize) (left : Nat → Bool) (named stub : Nat → List GotTarget) : Prop where
  asked : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → (∀ j, j + 1 = i.val → (n j).val = 0) →
    (pie = true → (row r).code ∉ narrow) ∧ (left i.val = decide ((row r).code = 1) ∧ Asked pie cx text rows i r (uses i.val) (new i.val) (n i.val) ∨
      Sizes cx text r (uses i.val) (left i.val) ∧ new i.val = [] ∧ n i.val = 0#usize) ∧
      named i.val = (if cx.has_ifuncs then ifuncsOf cx r else []) ∧ stub i.val = (if cx.has_ifuncs then stubsOf cx head r else [])
  quiet : ∀ i, (n i).val = 1 → (n (i + 1)).val = 0

/-- **Each relocation of a section of an executable has a way to its target**, if the tables hold what the file notes. -/
theorem program_enough (is : program p = true) {pie : Bool} (image : pie = p.options.kind.pic) (filed : Filed t p K field constant b) {shndx : Nat} {n : Nat → Std.Usize}
    (listed : ProgramRows pie cx text rows head uses new n left named stub)
    (noted : ∀ k < count rows, Recorded (uses k) (new k) (fields shndx left k) (named k) (stub k) b)
    {place : Nat → Std.Usize} (matched : Matched t p changes a K field constant cx shndx text rows head new place) :
    ∀ m < (source p a).relocs.size, serves p (t.slots p) changes a m = true := by
  intro m lt
  obtain ⟨asked,quiet⟩ := listed
  obtain ⟨r,here,some_,agreed,free,sized,name_,settled⟩ := matched.row m lt
  have inside (i : Std.Usize) (r) (h : Relocations.get rows i = ok (some r)) : i.val < count rows := by
    by_contra over
    have := (past rows i over).symm.trans h
    simp at this
  -- a sequence takes one row more, or none
  have few : ∀ k, ∀ i : Std.Usize, i.val = k → k < count rows → (n k).val = 0 ∨ (n k).val = 1 ∧ ∀ j, j + 1 = k → (n j).val = 0 := by
    intro k
    induction k with
    | zero =>
      intro i vi lt
      obtain ⟨r,get,_⟩ := read rows i (by omega)
      obtain ⟨_,q,_⟩ := asked i r get (fun j e => by omega)
      rw [vi] at q
      rcases q with ⟨_,q⟩ | ⟨_,_,q⟩
      · exact q.takes.imp_right fun h => ⟨h.1,fun j e => by omega⟩
      · exact .inl (by rw [q]; rfl)
    | succ k ih =>
      intro i vi lt
      rcases ih ⟨BitVec.ofNat _ k⟩ (by have := i.hBounds; exact Nat.mod_eq_of_lt (by omega)) (by omega) with zero | ⟨one,_⟩
      · obtain ⟨r,get,_⟩ := read rows i (by omega)
        have before (j) (e : j + 1 = i.val) : (n j).val = 0 := by rw [show j = k by omega]; exact zero
        obtain ⟨_,q,_⟩ := asked i r get before
        rw [vi] at q
        rcases q with ⟨_,q⟩ | ⟨_,_,q⟩
        · exact q.takes.imp_right fun h => ⟨h.1,fun j e => by rw [show j = k by omega]; exact zero⟩
        · exact .inl (by rw [q]; rfl)
      · exact .inl (quiet k one)
  have lt' := inside _ _ here
  by_cases before : ∀ j, j + 1 = (place m).val → (n j).val = 0
  · obtain ⟨wide,ask,isNamed,isStub⟩ := asked (place m) r here before
    have note := noted (place m).val lt'
    rw [isNamed,isStub] at note
    rcases ask with ⟨isLeft,ask⟩ | ⟨size,none_,_⟩
    · refine program_row filed (rowed_of agreed (matched.field m lt) (fun one => by rw [isLeft]; simp [one]) settled) is image note free (fun q h => ?_) wide some_ ask
      exact matched.changed m lt q (by rw [agreed.same.code]; exact h)
    · rw [none_] at note
      have big := size.other
      obtain ⟨copy,own,zero⟩ := sized size.type_
      exact size_row filed (rowed_of agreed (matched.field m lt) (fun one => absurd one big) settled) note
        (fun late => ⟨_,by simp only [fields,late,ite_true,List.mem_singleton],matched.field m lt,fun c => big (settled c).1⟩) copy own zero size
  · -- the row belongs to the access before it
    push Not at before
    obtain ⟨j,e,some'⟩ := before
    obtain ⟨i,vi⟩ : ∃ i : Std.Usize, i.val = j := ⟨⟨BitVec.ofNat _ j⟩,by have := (place m).hBounds; exact Nat.mod_eq_of_lt (by omega)⟩
    obtain ⟨one,before⟩ := (few j i vi (by omega)).resolve_left some'
    obtain ⟨q,get,_⟩ := read rows i (by omega)
    obtain ⟨_,ask,_⟩ := asked i q get (by rw [vi]; exact before)
    have call : ∃ y, Relocations.get rows (place m) = ok (some y) ∧ Call (nats text.bytes) cx.obj (row q) (row y) ∧ ∀ e ∈ new j, slotKind e ≠ some .general ∧ slotKind e ≠ some .module := by
      rw [vi] at ask
      rcases ask with ⟨_,ask⟩ | ⟨_,_,ask⟩
      · obtain ⟨_,y,there,call⟩ := ask.takes.resolve_left some'
        exact ⟨y,there _ (by omega),call⟩
      · rw [ask] at one; exact absurd one (by decide)
    obtain ⟨y,there,call,none_⟩ := call
    obtain rfl : y = r := by rw [here] at there; simpa using there.symm
    have which : (row q).code = 19 ∨ (row q).code = 20 := by
      obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := call
      · exact .inl h
      · exact .inr h
    obtain ⟨m',next,is'⟩ := matched.next m lt i q (by omega) get (by omega)
    subst next
    obtain ⟨q',get',_,agreed',_⟩ := matched.row m' (by omega)
    obtain rfl : q' = q := by rw [is',get] at get'; simpa using get'.symm
    refine call_served is agreed'.same call ?_ (name_ (by obtain ⟨_,_,_,_,_,_,h⟩ := call; exact h))
    have at_ : (place m').val = j := by rw [is',vi]
    rcases which with h | h
    · exact matched.changed m' (by omega) .general (by rw [agreed'.same.code,h]; rfl) (fun e m => (none_ e (at_ ▸ m)).1)
    · exact matched.changed m' (by omega) .module (by rw [agreed'.same.code,h]; rfl) (fun e m => (none_ e (at_ ▸ m)).2)


/-- What the rows of a section of a shared library ask for. `library_section` proves that the scan notes it. -/
def LibraryRows (x : X86) (cx : FileCx) (text : X86Section) (rows : Relocations) (head : bald_elf_abi.Shdr) (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry)
    (left : Nat → Bool) (named stub : Nat → List GotTarget) : Prop := ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) →
  ∃ late, left i.val = (decide ((row r).code = 1) || late) ∧ (Exports cx text r (uses i.val) (new i.val) late ∨ Sizes cx text r (uses i.val) late ∧ new i.val = [] ∨
    Resolves x cx text r (uses i.val) (new i.val) late) ∧
    named i.val = (if cx.has_ifuncs then ifuncsOf cx r else []) ∧ stub i.val = (if cx.has_ifuncs then stubsOf cx head r else [])

/-- What the reference demands of a shared library: no distance goes to a symbol that the loader binds (`no_distance`), also if it is an IFUNC. No name of another library has an
address in this one. -/
structure Distant (t : SlotTables) (p : Selection) (a : Atom) (x : X86) (cx : FileCx) (rows : Relocations) (place : Nat → Std.Usize) : Prop where
  pic : cx.common.pic = true
  fixed : t.fixed = []
  near : ∀ n < (source p a).relocs.size, bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = true → (source p a).relocs[n]!.code ∉ distances
  /-- The library binds the IFUNC itself, unless another module can define it. -/
  binds : ∀ n < (source p a).relocs.size, ∀ r, Relocations.get rows (place n) = ok (some r) → ∀ g, Names cx r g → Resolver cx g → Binds x g false →
    bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = true

private theorem resolver_kind {r : bald_elf_abi.Rela} {g : Id} (names : Names cx r g) (h : Resolver cx g) : (ifuncAt cx r).isSome = true := by
  obtain ⟨f,at_,_,_,is⟩ := h
  have small : (row r).symbol < 2^32 := by
    obtain ⟨u,_,vu⟩ := symbol r
    rw [← vu]; exact u.hBounds
  obtain ⟨si,vi⟩ : ∃ si : Std.Usize, si.val = (row r).symbol := ⟨Std.Usize.ofNat (row r).symbol (by scalar_tac),by simp⟩
  have here := names si vi
  rw [global_exact,vi] at here
  have here : globalAt cx (row r).symbol = some g := by simpa using here
  unfold ifuncAt
  have is : ¬f &&& 16#u8 = 0#u8 := is
  simp [here,at_,is]

/-- **Each relocation of a section of a shared library has a way to its target**, if the tables hold what the file notes. -/
theorem library_enough (library : program p = false) {x : X86} (filed : Filed t p K field constant b) {shndx : Nat} (listed : LibraryRows x cx text rows head uses new left named stub)
    (noted : ∀ k < count rows, Recorded (uses k) (new k) (fields shndx left k) (named k) (stub k) b)
    {place : Nat → Std.Usize} (matched : Matched t p changes a K field constant cx shndx text rows head new place) (distant : Distant t p a x cx rows place) :
    ∀ m < (source p a).relocs.size, serves p (t.slots p) changes a m = true := by
  intro m lt
  obtain ⟨r,here,some_,agreed,free,sized,_,settled⟩ := matched.row m lt
  have inside : (place m).val < count rows := by
    by_contra over
    have := (past rows _ over).symm.trans here
    simp at this
  obtain ⟨late,isLeft,ask,isNamed,isStub⟩ := listed _ r here
  have note := noted _ inside
  rw [isNamed,isStub] at note
  have rowed := rowed_of (left := left) agreed (matched.field m lt) (fun one => by rw [isLeft]; simp [one]) settled
  have near := distant.near m lt
  rw [agreed.same.code] at near
  have pic : p.options.kind.pic = true := agreed.agree.pic.trans distant.pic
  rcases ask with ask | ⟨size,none_⟩ | ask
  · refine library_row filed rowed distant.pic note free (fun q h => ?_) some_ near ask
    exact matched.changed m lt q (by rw [agreed.same.code]; exact h)
  · rw [none_] at note
    obtain ⟨copy,own,zero⟩ := sized size.type_
    exact size_row filed rowed note (fun late => ⟨_,by simp only [fields,isLeft,late,Bool.or_true,ite_true,List.mem_singleton],matched.field m lt,fun c => size.other (settled c).1⟩) copy own zero size
  · have kinds : (∃ g, Names cx r g ∧ Resolver cx g) ∧ (late = false ∨ ∃ g, Names cx r g ∧ Resolver cx g ∧ Binds x g false) := by
      generalize uses _ = u at ask
      generalize new _ = v at ask
      cases ask with
      | address names own | near names own | wide names own | load names own => exact ⟨⟨_,names,own⟩,.inl rfl⟩
      | distance names own _ binds => exact ⟨⟨_,names,own⟩,.inr ⟨_,names,own,binds⟩⟩
    obtain ⟨⟨g,names,own⟩,late_⟩ := kinds
    refine resolves_row filed rowed note (agreed.kind (resolver_kind names own)) distant.fixed library pic (fun far => ?_) ask
    have here' : bound p (p.link.key a.file (source p a).relocs[m]!.symbol) = false := by
      by_contra q
      exact near (by simpa using q) far
    refine ⟨by simp [indirect,here',agreed.kind (resolver_kind names own)],late_.resolve_right ?_⟩
    rintro ⟨g,names,own,binds⟩
    exact absurd (distant.binds m lt r here g names own binds) (by simp [here'])


/-! ## The whole link -/

/-- One run of the scan over sections of a file: what it reads, and what each row asks for. Bald splits a large file into several runs. -/
structure Run (σ : Type) [Foreign σ] [Calls σ] where
  /-- The options, with the class of each relocation type. A file with absolute symbols has a table of its own. -/
  x : X86 (σ := σ)
  cx : FileCx (σ := σ)
  places : bald_layout_placement.ScanTargets
  sections : core.ops.range.Range Std.Usize
  start : Demands
  rows : Nat → Relocations
  text : Nat → X86Section
  uses : Nat → Nat → List (Id × ImportKind)
  new : Nat → Nat → List GotEntry
  left : Nat → Nat → Bool
  named : Nat → Nat → List GotTarget
  stub : Nat → Nat → List GotTarget

/-- The run ends without an error and returns the notes `b`. -/
def Run.Ends (u : Run σ) (b : Demands) : Prop :=
  bald_reloc_scan_loop.scan_sections (target (σ := σ)) u.x u.cx u.places u.sections u.start = ok (.Ok (),u.x,b)

/-- The run has room for its notes, and reads each of its sections as `Part` says. `program_section` and `library_section` prove the loop of a part. -/
structure Run.Ready (u : Run σ) : Prop where
  once : u.cx.common.all_errors = false
  all : ∃ all, bald_layout_placement.ScanTargets.indices u.places = ok all ∧ u.sections.start.val ≤ u.sections.end.val ∧ u.sections.end.val ≤ all.end.val
  parts : ∀ i : Std.Usize, u.sections.start.val ≤ i.val → i.val < u.sections.end.val →
    ∃ place head, Part u.x u.cx u.places (u.rows i.val) (u.text i.val) i place head (u.uses i.val) (u.new i.val) (u.left i.val) (u.named i.val) (u.stub i.val)
  honest : Honest u.start
  room : Room u.start (total u.rows u.sections.end.val)

/-- The notes that the run returns: those of its sections, in their order. -/
theorem Run.Ready.notes {u : Run σ} (ready : u.Ready) {b : Demands} (ends : u.Ends b) :
    let all {α : Type} (f : Nat → Nat → List α) := (List.range' u.sections.start.val (u.sections.end.val - u.sections.start.val)).flatMap fun i => whole (u.rows i) (f i)
    Grows (all u.uses) (all u.new) (all fun i => fields i (u.left i)) (all u.named) (all u.stub) 0 u.start b := by
  obtain ⟨once,⟨all,indices,range⟩,parts,honest,room⟩ := ready
  obtain ⟨c,run,grows⟩ := file_notes u.x u.cx once u.places u.rows u.text u.sections.start u.sections.end all indices range _ _ _ _ _ parts _ honest room
  unfold Run.Ends at ends
  have : b = c := by have := ends.symm.trans run; simpa using this
  subst this
  exact grows

/-- Section `i` of the run is the section `a` of the reference. Its rows ask for what they need in this kind of output. -/
def Run.Holds (u : Run σ) (t : SlotTables) (p : Selection) (changes : SystemLink.Meaning.Section → Nat → Bool) (K : GotTarget → Key)
    (field : bald_input_types.SectionRelocationId → SystemLink.Meaning.Section × Nat) (constant : bald_input_types.SectionRelocationId → Prop) (a : Atom) (i : Nat) : Prop :=
  ∃ head place, Matched t p changes a K field constant u.cx i (u.text i) (u.rows i) head (u.new i) place ∧
    (program p = true ∧ (∃ n, ProgramRows p.options.kind.pic u.cx (u.text i) (u.rows i) head (u.uses i) (u.new i) n (u.left i) (u.named i) (u.stub i)) ∨
      program p = false ∧ LibraryRows u.x u.cx (u.text i) (u.rows i) head (u.uses i) (u.new i) (u.left i) (u.named i) (u.stub i) ∧ Distant t p a u.x u.cx (u.rows i) place)

/-- **Bald's slots are enough for the link**, whatever kind of output it makes: each scan ends without an error, and if the tables of the link hold what the scans return,
each relocation of a kept section has a way to its target. -/
theorem link_enough {ι : Type} (runs : ι → Run σ) (ready : ∀ f, (runs f).Ready) (which : Atom → ι) (kept : SystemLink.Meaning.Section → Bool) :
    (∀ f, ∃ b, (runs f).Ends b) ∧
    ∀ (t : SlotTables) (p : Selection) (K : GotTarget → Key) (field : ι → bald_input_types.SectionRelocationId → SystemLink.Meaning.Section × Nat)
      (constant : ι → bald_input_types.SectionRelocationId → Prop) (changes : SystemLink.Meaning.Section → Nat → Bool),
      (∀ f b, (runs f).Ends b → Filed t p K (field f) (constant f) b) →
      (∀ a ∈ p.atoms, kept (a.file,a.data.index) = true → ∃ i, (runs (which a)).sections.start.val ≤ i ∧ i < (runs (which a)).sections.end.val ∧
        (runs (which a)).Holds t p changes K (field (which a)) (constant (which a)) a i) →
      SystemLink.Stages.Slots.Enough p (t.slots p) changes kept := by
  have run (f) : ∃ b, (runs f).Ends b ∧ ∀ i, (runs f).sections.start.val ≤ i → i < (runs f).sections.end.val → ∀ k < count ((runs f).rows i),
      Recorded ((runs f).uses i k) ((runs f).new i k) (fields i ((runs f).left i) k) ((runs f).named i k) ((runs f).stub i k) b := by
    obtain ⟨once,⟨all,indices,range⟩,parts,honest,room⟩ := ready f
    exact file_noted (runs f).x (runs f).cx once (runs f).places (runs f).rows (runs f).text (runs f).sections.start (runs f).sections.end all indices range _ _ _ _ _ parts _ honest room
  refine ⟨fun f => (run f).imp fun _ h => h.1,fun t p K field constant changes filed holds a mem live => ?_⟩
  obtain ⟨i,low,high,head,place,matched,kind⟩ := holds a mem live
  obtain ⟨b,ends,noted⟩ := run (which a)
  rcases kind with ⟨is,n,listed⟩ | ⟨is,listed,distant⟩
  · exact program_enough is rfl (filed _ b ends) listed (noted i low high) matched
  · exact library_enough is (filed _ b ends) listed (noted i low high) matched distant

#print axioms link_enough
end Scan.Loop
