import SectionNotes
import GotChange
import SlotStage
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What the scan notes for a relocation is enough: its instruction or field reaches its target if the tables hold what `Asked` and `Exports` list. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Imports Scan.Slots
open bald_reloc_scan_loop (FileCx)
open bald_reloc_records (Relocations)
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open SystemLink (Reloc Rule X86.rule Key Slot Atom Contribution)
open SystemLink.Stages.Slots (serves source bound absent indirect near reached stands addressed changeable simpler program)
open SystemLink.Stages (Slots)
open SystemLink.Meaning (Selection)

variable {σ : Type} [Foreign σ] [Calls σ]
variable {p : Selection} {s : Slots} {changes : SystemLink.Meaning.Section → Nat → Bool} {a : Atom} {n : Nat}

/-- How a relocation with this use of its symbol `k` reaches its target, apart from calls that go with the access before them. -/
def way (p : Selection) (s : Slots) (changed filled : Bool) (d : Contribution) (r : Reloc) (k : Key) : SystemLink.Value → Bool
  | .slotRelative .general => s.words.contains (.general,k) || changed && simpler d r && (program p && (!bound p k || absent p k) || s.words.contains (.threadOffset,k))
  | .slotRelative .module => s.words.contains (.module,0) || program p && changed && simpler d r
  | .slotRelative .threadOffset => s.words.contains (.threadOffset,k) || program p && (!bound p k || absent p k) && changed && simpler d r
  | .slotRelative .descriptor => s.words.contains (.descriptor,k) || changed && s.words.contains (.threadOffset,k) || program p && (!bound p k || absent p k) && changed && simpler d r
  | .templateOffset => !bound p k || absent p k
  | .threadOffset => filled || program p && (!bound p k || absent p k)
  | .slotRelative .address => s.words.contains (.address,k) || changed && changeable d r && addressed p s k
  | .slotOffset .address => s.words.contains (.address,k)
  | .address => filled || (if bound p k && !absent p k then !p.options.kind.pic && s.fixed.contains k
      else if indirect p k then !p.options.kind.pic && stands p s k else !p.plan.moves k)
  | .relative | .fromTable => if d.code && r.offset > 0 && r.addend == -4 && [0xe8,0xe9].contains (Relr.Elf.bytes d.data (r.offset-1))
      then reached p s k else addressed p s k
  | .branch | .branchFromTable => reached p s k
  | .tableRelative => true
  | .size => filled || !bound p k || absent p k
  | _ => false

private theorem serves_rule {rule : Rule} (is : X86.rule (source p a).relocs[n]!.code = some rule)
    (h : way p s (changes (a.file,a.data.index) n) (s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset)) (source p a) (source p a).relocs[n]!
      (p.link.key a.file (source p a).relocs[n]!.symbol) rule.value = true) : serves p s changes a n = true := by
  unfold serves
  simp only [is]
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  unfold way at h
  exact h

theorem serves_way {v : SystemLink.Value} (is : (X86.rule (source p a).relocs[n]!.code).map (·.value) = some v)
    (h : way p s (changes (a.file,a.data.index) n) (s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset)) (source p a) (source p a).relocs[n]!
      (p.link.key a.file (source p a).relocs[n]!.symbol) v = true) : serves p s changes a n = true := by
  obtain ⟨rule,is_,rfl⟩ := Option.map_eq_some_iff.mp is
  exact serves_rule is_ h

theorem serves_marker (h : (source p a).relocs[n]!.code = 35) : serves p s changes a n = true := by
  unfold serves
  simp only [h,show SystemLink.X86.marker 35 = true from rfl,Bool.true_or]

/-- The reference and Bald read the same relocation, and its section has the same bytes. -/
structure Same (p : Selection) (a : Atom) (n : Nat) (text : X86Section) (r : bald_elf_abi.Rela) : Prop where
  code : (source p a).relocs[n]!.code = (row r).code
  offset : (source p a).relocs[n]!.offset = (row r).offset
  addend : (row r).addend = minusFour → (source p a).relocs[n]!.addend = -4
  bytes : ∀ i, Relr.Elf.bytes (source p a).data i = (nats text.bytes)[i]?.getD 0
  size : (source p a).size = (nats text.bytes).length

private theorem window {d : Contribution} {l : List Nat} (bytes : ∀ i, Relr.Elf.bytes d.data i = l[i]?.getD 0) (q n : Nat) (fits : q + n ≤ l.length) :
    ((List.range n).map fun i => Relr.Elf.bytes d.data (q+i)) = (l.drop q).take n := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_map,List.length_range] at h1
    simp only [List.getElem_map,List.getElem_range,bytes,List.getElem_take,List.getElem_drop]
    rw [List.getElem?_eq_getElem (by omega)]; rfl

variable {text : X86Section} {r : bald_elf_abi.Rela}

/-- An access whose code Bald recognizes has one of the forms that linkers know. -/
theorem Same.known (same : Same p a n text r) (h : Single (nats text.bytes) (row r)) (other : (row r).code ≠ 35) :
    simpler (source p a) (source p a).relocs[n]! = true := by
  rcases h with ⟨h,_⟩ | ⟨_,inside,h⟩
  · exact absurd h other
  have size := same.size
  have before_ (k : Nat) : (if k ≤ (row r).offset then (if (row r).offset - k + k ≤ (source p a).size then
      (List.range k).map fun i => Relr.Elf.bytes (source p a).data ((row r).offset - k + i) else []) else []) = before (nats text.bytes) (row r).offset k := by
    unfold before
    split
    · rw [ite_eq_left (by omega),window same.bytes _ _ (by omega)]
    · rfl
  unfold SystemLink.Stages.Slots.simpler
  simp only [same.code,same.offset,before_]
  rcases h with ⟨c,h⟩ | ⟨c,h⟩ | ⟨c,h⟩ | ⟨c,h⟩ | ⟨c,h⟩ <;> rw [c] <;> exact h

/-- The code of such an access goes on behind its field. -/
theorem call_inside {l : List Nat} {obj : bald_input_types.ObjectFile} {x y : LinkCrel.Record} (h : Call l obj x y) : x.offset + 4 ≤ l.length := by
  obtain ⟨f,c,h,_⟩ := h
  have some_ : after l x.offset 15 ≠ [] := by
    intro none_
    rcases h with ⟨_,h⟩ | ⟨_,h⟩
    · unfold gd at h
      rw [none_] at h
      simp only [Option.filter_eq_some_iff] at h
      have := h.1
      simp [gdForm,largeCall] at this
    · unfold ld at h
      rw [none_] at h
      simp only [Option.filter_eq_some_iff] at h
      have := h.1
      simp [ldForm,largeCall] at this
  by_contra out
  exact some_ (by unfold after; rw [List.drop_eq_nil_of_le (by omega)]; rfl)

theorem Same.known_call (same : Same p a n text r) {obj : bald_input_types.ObjectFile} {y : LinkCrel.Record} (h : Call (nats text.bytes) obj (row r) y)
    (inside : (row r).offset + 4 ≤ (nats text.bytes).length) : simpler (source p a) (source p a).relocs[n]! = true := by
  obtain ⟨f,c,h,_⟩ := h
  have size := same.size
  have before_ (k : Nat) : (if k ≤ (row r).offset then (if (row r).offset - k + k ≤ (source p a).size then
      (List.range k).map fun i => Relr.Elf.bytes (source p a).data ((row r).offset - k + i) else []) else []) = before (nats text.bytes) (row r).offset k := by
    unfold before
    split
    · rw [ite_eq_left (by omega),window same.bytes _ _ (by omega)]
    · rfl
  have after_ : (if (row r).offset + 4 + min 15 ((source p a).size - ((row r).offset + 4)) ≤ (source p a).size then
      (List.range (min 15 ((source p a).size - ((row r).offset + 4)))).map fun i => Relr.Elf.bytes (source p a).data ((row r).offset + 4 + i) else []) =
        after (nats text.bytes) (row r).offset 15 := by
    unfold after
    rw [ite_eq_left (by omega),window same.bytes _ _ (by omega)]
    rw [List.take_eq_take_iff]
    simp only [List.length_drop]
    omega
  unfold SystemLink.Stages.Slots.simpler
  simp only [same.code,same.offset,before_,after_]
  rcases h with ⟨c,h⟩ | ⟨c,h⟩ <;> rw [c]
  · unfold gd at h
    simp only [Option.filter_eq_some_iff] at h
    simp only [h.1,Option.isSome_some]
  · unfold ld at h
    simp only [Option.filter_eq_some_iff] at h
    simp only [h.1,Option.isSome_some]

/-- An instruction that Bald changes is one that the reference lets a linker change. -/
theorem Same.changeable (same : Same p a n text r) {t : Std.U32} {f : bald_x86_got_relax.GotUse} {executable lld : Bool} (is : t.val = (row r).code)
    (use : bald_x86_got_relax.classify_gotpcrel_for t text.bytes r.r_offset r.r_addend executable lld = ok f) (used : f ≠ .Slot) :
    SystemLink.Stages.Slots.changeable (source p a) (source p a).relocs[n]! = true := by
  obtain ⟨four,two,op,m,ro,rm,h⟩ := Got.Change.changes use used
  have add : (source p a).relocs[n]!.addend = -4 := same.addend (by change r.r_addend.bv.toNat = _; rw [four]; decide)
  have off : (source p a).relocs[n]!.offset = r.r_offset.val := same.offset
  have byte {k : Nat} {b : Std.U8} (h : text.bytes.val[k]? = some b) : Relr.Elf.bytes (source p a).data k = b.val := by
    rw [same.bytes]; simp [nats,h]
  have small := m.hBounds
  have small : m.val < 256 := small
  unfold SystemLink.Stages.Slots.changeable
  simp only [add,off,same.code,← is,byte ro,byte rm,show 2 ≤ r.r_offset.val from two,show 1 ≤ r.r_offset.val from by omega,ite_true]
  unfold Got.Change.Changes Got.Change.Rip Got.Change.Alu at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨a,b | b,c | c⟩ | ⟨⟨x,y⟩,⟨c,a⟩ | ⟨c | c | c,a | ⟨a,b⟩ | a⟩⟩
  all_goals
    rw [c]
    first
      | simp [a,b]; done
      | (have e : m.val % 64 / 8 * 8 + 5 = m.val := by omega
         first | simp [a,b,e] | simp [a,e])

/-- The reference and Bald agree about the symbol `k` of the relocation: whether the loader binds it, and what it is. -/
structure Agree (p : Selection) (cx : FileCx) (r : bald_elf_abi.Rela) (k : Key) : Prop where
  pic : p.options.kind.pic = cx.common.pic
  home : Home cx (row r).symbol → bound p k = false
  shared : ∀ g, Names cx r g → Shared cx g → bound p k = true
  missing : ∀ g, Names cx r g → Missing cx g → p.plan.place k = .missing
  ifunc : indirect p k = true → cx.has_ifuncs = true ∧ (ifuncAt cx r).isSome = true

/-- The tables of the whole link hold what this relocation notes. Code can call a function through a PLT entry, or at its address if that is fixed, known apart from the load address, or zero. -/
structure Holds (p : Selection) (s : Slots) (k : Key) (filled : Bool) (r : bald_elf_abi.Rela) (uses : List (Id × ImportKind)) (new : List GotEntry) (named : List GotTarget) : Prop where
  calls : ∀ g, (g,.PltCall) ∈ uses → reached p s k = true
  fixed : ∀ g, (g,.Direct) ∈ uses → s.fixed.contains k = true
  /-- The loader fills a word with an address, unless the address is a constant. -/
  word : (row r).code = 1 → (∃ g, (g,.AbsRef) ∈ uses) ∨ p.plan.moves k = true ∨ indirect p k = true ∧ p.options.kind.pic = true →
    filled = true ∨ p.options.kind.pic = false ∧ s.fixed.contains k = true
  slots : ∀ e ∈ new, ∀ q, slotKind e = some q → s.words.contains (q,if q = .module then 0 else k) = true
  /-- An IFUNC has a PLT entry that is its address, the same one for all of its names in a program. -/
  ifuncs : named ≠ [] → stands p s k = true

theorem reached_by {k : Key} (h : s.calls.contains k = true ∨ s.fixed.contains k = true) : reached p s k = true := by
  unfold Slots.reached
  rcases h with h | h <;> simp [h]

private theorem ifunc_named {cx : FileCx} {k : Key} {filled : Bool} {uses : List (Id × ImportKind)} {new : List GotEntry} (agree : Agree p cx r k) (home : Home cx (row r).symbol)
    (holds : Holds p s k filled r uses new (if cx.has_ifuncs then ifuncsOf cx r else [])) (i : indirect p k = true) (free : (row r).code = 1 → cx.common.pic = false) :
    stands p s k = true := by
  obtain ⟨has,some_⟩ := agree.ifunc i
  refine holds.ifuncs ?_
  rw [ite_eq_left has]
  have other : preempted cx r = false := by
    unfold preempted
    cases at_ : globalAt cx (row r).symbol with
    | none => rfl
    | some g =>
      cases f : cx.global_flags.val[g.val]? with
      | none => simp only [f,Option.getD_none]; decide
      | some f' =>
        have small : (row r).symbol < 2^32 := by
          obtain ⟨u,_,vu⟩ := symbol r
          rw [← vu]; exact u.hBounds
        obtain ⟨si,vi⟩ : ∃ si : Std.Usize, si.val = (row r).symbol := ⟨Std.Usize.ofNat (row r).symbol (by scalar_tac),by simp⟩
        have even := home si g vi (by rw [global_exact,vi,at_]) f' f
        have all : ∀ b : BitVec 8, b.toNat % 2 = 0 → (b &&& 17#8 == 17#8) = false := by decide +kernel
        simp only [f,Option.getD_some]
        have := all f'.bv even
        simp only [beq_eq_false_iff_ne,ne_eq] at this ⊢
        exact fun e => this ((UScalar.eq_equiv_bv_eq _ _).mp e)
  unfold ifuncsOf
  rw [other]
  cases e : ifuncAt cx r with
  | none => rw [e] at some_; exact absurd some_ (by decide)
  | some t =>
    by_cases one : (row r).code = 1
    · simp [free one]
    · simp [one]

/-- In a library, a PLT entry of the function stands for it. -/
theorem stands_library {k : Key} (library : program p = false) (h : s.calls.contains k = true) : stands p s k = true := by
  unfold stands
  split <;> simp [library,h]

/-- An address of the image's own, or of its IFUNC, is within reach of an instruction. -/
private theorem within {cx : FileCx} {k : Key} (agree : Agree p cx r k) (home : Home cx (row r).symbol) (calls : indirect p k = true → stands p s k = true) :
    addressed p s k = true ∧ reached p s k = true := by
  have free := agree.home home
  unfold addressed reached near
  cases i : indirect p k
  · simp [free]
  · simp [calls i]

/-- Look the type up in the reference's table. -/
macro "value " f:term " at " h:term : tactic => `(tactic| first
  | refine $f .address (by rw [$h:term]; rfl) ?_ | refine $f .relative (by rw [$h:term]; rfl) ?_ | refine $f .fromTable (by rw [$h:term]; rfl) ?_
  | refine $f .branch (by rw [$h:term]; rfl) ?_ | refine $f .branchFromTable (by rw [$h:term]; rfl) ?_ | refine $f .tableRelative (by rw [$h:term]; rfl) ?_
  | refine $f .size (by rw [$h:term]; rfl) ?_ | refine $f .templateOffset (by rw [$h:term]; rfl) ?_ | refine $f .threadOffset (by rw [$h:term]; rfl) ?_
  | refine $f (.slotRelative .address) (by rw [$h:term]; rfl) ?_ | refine $f (.slotOffset .address) (by rw [$h:term]; rfl) ?_
  | refine $f (.slotRelative .general) (by rw [$h:term]; rfl) ?_ | refine $f (.slotRelative .module) (by rw [$h:term]; rfl) ?_
  | refine $f (.slotRelative .threadOffset) (by rw [$h:term]; rfl) ?_ | refine $f (.slotRelative .descriptor) (by rw [$h:term]; rfl) ?_)

/-- A reference through the GOT to a symbol of the image: the slot is there, or the linker can change the instruction. -/
private theorem load_served (same : Same p a n text r) {cx : FileCx} {pic : Bool} {z : Full} {t : GotTarget} {x : bald_elf_abi.Sym} {f : bald_x86_got_relax.GotUse}
    (agree : Agree p cx r (p.link.key a.file (source p a).relocs[n]!.symbol)) (home : Home cx (row r).symbol)
    (holds : Holds p s (p.link.key a.file (source p a).relocs[n]!.symbol) (s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset)) r []
      (gotSlots pic z x f t (row r).code) (if cx.has_ifuncs then ifuncsOf cx r else []))
    (changed : ∀ q, (X86.rule (row r).code).bind (·.value.slot) = some q → (∀ e ∈ gotSlots pic z x f t (row r).code, slotKind e ≠ some q) → changes (a.file,a.data.index) n = true)
    (read : Read cx r z t) (type_ : (row r).code ∈ kept ++ relaxed)
    (use : bald_x86_got_relax.classify_gotpcrel_for z.rtype text.bytes r.r_offset r.r_addend text.executable cx.common.lld = ok f) : serves p s changes a n = true := by
  have way_ (v : SystemLink.Value) (h : (X86.rule (row r).code).map (·.value) = some v) := serves_way (p := p) (s := s) (changes := changes) (a := a) (n := n) (v := v) (by rw [same.code]; exact h)
  generalize kv : p.link.key a.file (source p a).relocs[n]!.symbol = k at *
  generalize fv : s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset) = filled at *
  generalize hv : changes (a.file,a.data.index) n = ch at *
  have not1 : (row r).code ≠ 1 := by intro e; rw [e] at type_; exact absurd type_ (by decide)
  have near_ := (within (s := s) agree home fun i => ifunc_named agree home holds i fun e => absurd e not1).1
  have both : s.words.contains (.address,k) = true ∨ (row r).code ∈ relaxed ∧ ch = true ∧ changeable (source p a) (source p a).relocs[n]! = true := by
    by_cases none_ : gotSlots pic z x f t (row r).code = []
    · right
      have low : (row r).code ∉ kept := by intro h; simp [gotSlots,h] at none_
      have high := (List.mem_append.mp type_).resolve_left low
      refine ⟨high,?_,same.changeable read.code use ?_⟩
      · refine changed .address ?_ (by rw [none_]; exact fun e m => absurd m (List.not_mem_nil))
        have : ∀ n ∈ relaxed, (X86.rule n).bind (·.value.slot) = some .address := by decide
        exact this _ high
      · rintro rfl
        simp [gotSlots,low,loadSlots,Scan.Slots.reads] at none_
    · left
      refine holds.slots (.Addr t) ?_ .address rfl
      unfold gotSlots loadSlots at none_ ⊢
      split
      · simp
      · rename_i low
        split
        · rename_i free_
          exact absurd (by rw [ite_eq_right low,ite_eq_left free_]) none_
        · simp
  simp only [kept,relaxed,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_ both
  rcases type_ with h | h | h | h | h | h | h | h | h | h
  all_goals
    value way_ at h
    rcases both with w | ⟨w,on,c⟩
    · simp only [way,w,Bool.true_or]
    · first
        | (exfalso; omega)
        | simp only [way,on,c,near_,Bool.true_and,Bool.or_true]

/-- **A relocation of an executable reaches its target** if the tables hold what `Asked` says, and the linker changes each instruction that would load a
slot that is not noted. -/
theorem program_served (same : Same p a n text r) (is : program p = true) {cx : FileCx} {pie : Bool} {rows : Relocations} {i : Std.Usize} {uses new m}
    (agree : Agree p cx r (p.link.key a.file (source p a).relocs[n]!.symbol)) (image : pie = p.options.kind.pic)
    (holds : Holds p s (p.link.key a.file (source p a).relocs[n]!.symbol) (s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset)) r uses new
      (if cx.has_ifuncs then ifuncsOf cx r else []))
    (changed : ∀ q, (X86.rule (row r).code).bind (·.value.slot) = some q → (∀ e ∈ new, slotKind e ≠ some q) → changes (a.file,a.data.index) n = true)
    (wide : pie = true → (row r).code ∉ narrow) (some_ : (row r).code ≠ 0)
    (asked : Asked pie cx text rows i r uses new m) : serves p s changes a n = true := by
  have way_ (v : SystemLink.Value) (h : (X86.rule (row r).code).map (·.value) = some v) := serves_way (p := p) (s := s) (changes := changes) (a := a) (n := n) (v := v) (by rw [same.code]; exact h)
  have code := same.code
  generalize kv : p.link.key a.file (source p a).relocs[n]!.symbol = k at *
  generalize fv : s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset) = filled at *
  generalize hv : changes (a.file,a.data.index) n = ch at *
  cases asked with
  | own home _ h =>
    have free := agree.home home
    have named := ifunc_named agree home holds
    have near_ (h : (row r).code ≠ 1) := within (s := s) agree home fun i => named i fun e => absurd e h
    rcases h with h | h
    · simp only [plain,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact absurd h some_
      · -- a word
        value way_ at h
        have w := holds.word h
        cases i : indirect p k
        · cases mv : p.plan.moves k
          · simp [way,free,i,mv]
          · rcases w (.inr (.inl mv)) with w | ⟨w,_⟩
            · simp [way,w]
            · simp [SystemLink.Plan.moves,Selection.plan,w] at mv
        · cases pc : p.options.kind.pic
          · simp [way,free,i,pc,named i fun _ => by rw [← agree.pic]; exact pc]
          · rcases w (.inr (.inr ⟨i,pc⟩)) with w | ⟨w,_⟩
            · simp [way,w]
            · rw [pc] at w; exact absurd w (by decide)
      all_goals
        obtain ⟨n1,n2⟩ := near_ (by omega)
        first
          | (value way_ at h
             simp only [way,n1,n2,ite_self]; done)
          | (value way_ at h
             simp only [way,free,is,Bool.not_false,Bool.true_or,Bool.or_true,Bool.true_and]; done)
          | (have fixed_ : p.options.kind.pic = false := by
               cases pc : p.options.kind.pic with
               | false => rfl
               | true => exact absurd (by rw [h]; decide) (wide (by rw [image,pc]))
             value way_ at h
             have mv : p.plan.moves k = false := by simp [SystemLink.Plan.moves,Selection.plan,fixed_]
             cases i : indirect p k
             · simp [way,free,i,mv]
             · simp [way,free,i,fixed_,named i fun e => absurd e (by omega)])
    · by_cases mark : (row r).code = 35
      · exact serves_marker (by rw [same.code]; exact mark)
      have known := same.known h mark
      rcases h with ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
      · exact absurd h mark
      all_goals
        have on := changed _ (by rw [h]; rfl) (fun e m => absurd m (List.not_mem_nil))
        value way_ at h
        simp only [way,on,known,is,free,Bool.not_false,Bool.true_or,Bool.or_true,Bool.true_and]
  | own_call y home _ h =>
    have free := agree.home home
    have known := same.known_call h (call_inside ‹Call _ _ _ _›)
    obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := h
    all_goals
      have on := changed _ (by rw [h]; rfl) (fun e m => absurd m (List.not_mem_nil))
      value way_ at h
      simp only [way,on,known,is,free,Bool.not_false,Bool.true_or,Bool.or_true,Bool.true_and]
  | load home read at_ type_ use =>
    exact load_served same (by rw [kv]; exact agree) home (by rw [kv,fv]; exact holds) (by rw [hv]; exact changed) read type_ use
  | @address g fn names imported type_ _ =>
    have shared : Shared cx g := by
      obtain ⟨f,at_,b,_,_,c,d⟩ := imported.flags
      exact ⟨f,at_,b,c,d⟩
    have on := agree.shared g names shared
    simp only [addresses,List.mem_cons,List.not_mem_nil,or_false] at type_
    have direct (h : (row r).code ∈ [2,10,11,12,13,14,15,24,25]) : s.fixed.contains k = true := by
      refine holds.fixed g ?_
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [addressUses,asks,wants,Imports.slots,threads]
    have call (h : (row r).code ∈ [4,31]) : reached p s k = true := by
      refine holds.calls g ?_
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h <;> rw [h] <;> simp [addressUses,asks,wants,Imports.slots,threads]
    have noind : indirect p k = false := by simp [indirect,on]
    rcases type_ with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · value way_ at h
      rcases holds.word h (.inl ⟨g,by rw [h]; unfold addressUses asks wants; cases bars cx fn <;> cases text.writable <;> simp [Imports.slots,threads]⟩) with w | ⟨w,q⟩
      · simp [way,w]
      · cases q' : absent p k
        · simp [way,on,w,q,q']
        · have : p.plan.moves k = false := by simp [SystemLink.Plan.moves,Selection.plan,w]
          simp [way,on,w,q,q',noind,this]
    all_goals
      value way_ at h
      first
        | (simp only [way]; done)
        | (have q := call (by rw [h]; decide)
           simp only [way,q])
        | (have q := direct (by rw [h]; decide)
           have q' := reached_by (p := p) (.inr q)
           simp only [way,reached,addressed,noind,q,q',Bool.or_true,Bool.false_and,Bool.or_false,Bool.false_eq_true,ite_false,ite_self]; done)
        | (have q := direct (by rw [h]; decide)
           have fixed_ : p.options.kind.pic = false := by
             cases pc : p.options.kind.pic with
             | false => rfl
             | true => exact absurd (by rw [h]; decide) (wide (by rw [image,pc]))
           have mv : p.plan.moves k = false := by simp [SystemLink.Plan.moves,Selection.plan,fixed_]
           cases q' : absent p k <;> simp [way,on,fixed_,q,q',noind,mv])
  | @plt g names bound_ type_ =>
    have q := (holds.calls g (by simp))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with h | h
    all_goals
      value way_ at h
      simp only [way,q]
  | @missing g names bound_ type_ other _ =>
    have none_ := agree.missing g names bound_
    have on := agree.shared g names (by obtain ⟨f,at_,b,c,d,_⟩ := bound_; exact ⟨f,at_,b,c,d⟩)
    have gone : absent p k = true := by simp [absent,is,none_]
    have noind : indirect p k = false := by simp [indirect,on]
    have mv : p.plan.moves k = false := by simp [SystemLink.Plan.moves,none_]
    simp only [addresses,List.mem_cons,List.not_mem_nil,or_false] at type_ other
    rcases type_ with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (exfalso; omega)
      | (value way_ at h
         simp only [way]; done)
      | (value way_ at h
         simp [way,reached,addressed,gone,noind,mv])
  | @word g names bound_ h pic _ _ =>
    value way_ at h
    rcases holds.word h (.inl ⟨g,by simp⟩) with w | ⟨w,_⟩
    · simp [way,w]
    · rw [agree.pic,pic] at w; exact absurd w (by decide)
  | @slot g names bound_ type_ _ _ =>
    have have_ := holds.slots (slotOf g (row r).code) (by simp)
    simp only [Imports.slots,offsets,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      value way_ at h
      have q := have_ _ (by rw [h]; rfl)
      first
        | (simp [way] at q ⊢; simp [q])
  | @call g y names bound_ h _ _ same_ =>
    have known := same.known_call same_ (call_inside ‹Call _ _ _ _›)
    have on := changed .general (by rw [h]; rfl) (fun e m => by simp only [List.mem_singleton] at m; subst m; simp [slotKind])
    have q := holds.slots (.TpOff (.Global g)) (by simp) .threadOffset rfl
    value way_ at h
    simp at q
    simp [way,on,known,q]

/-- The call after a general-dynamic or local-dynamic access of a program goes with it. -/
theorem call_served (is : program p = true) (same : Same p a n text r) {obj : bald_input_types.ObjectFile} {y : LinkCrel.Record}
    (h : Call (nats text.bytes) obj (row r) y) (changed : changes (a.file,a.data.index) n = true)
    (name_ : p.link.name (p.link.key a.file (source p a).relocs[n+1]!.symbol) = "__tls_get_addr") : serves p s changes a (n+1) = true := by
  have known := same.known_call h (call_inside h)
  have which : (source p a).relocs[n]!.code = 19 ∨ (source p a).relocs[n]!.code = 20 := by
    rw [same.code]
    obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := h
    · exact .inl h
    · exact .inr h
  unfold serves
  simp only [Nat.add_sub_cancel,name_,changed,known,is]
  rcases which with h | h <;> simp [h]

/-- **A relocation of a shared library reaches its target** in the same way. The reference refuses a distance to a symbol that the loader binds (`no_distance`). -/
theorem library_served (same : Same p a n text r) {cx : FileCx} {uses new late}
    (agree : Agree p cx r (p.link.key a.file (source p a).relocs[n]!.symbol))
    (holds : Holds p s (p.link.key a.file (source p a).relocs[n]!.symbol) (s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset)) r uses new
      (if cx.has_ifuncs then ifuncsOf cx r else []))
    (changed : ∀ q, (X86.rule (row r).code).bind (·.value.slot) = some q → (∀ e ∈ new, slotKind e ≠ some q) → changes (a.file,a.data.index) n = true)
    (pic : cx.common.pic = true) (some_ : (row r).code ≠ 0)
    (near : bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = true → (row r).code ∉ distances)
    (asked : Exports cx text r uses new late) : serves p s changes a n = true := by
  have way_ (v : SystemLink.Value) (h : (X86.rule (row r).code).map (·.value) = some v) := serves_way (p := p) (s := s) (changes := changes) (a := a) (n := n) (v := v) (by rw [same.code]; exact h)
  generalize kv : p.link.key a.file (source p a).relocs[n]!.symbol = k at *
  generalize fv : s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset) = filled at *
  generalize hv : changes (a.file,a.data.index) n = ch at *
  have word_ (h : (row r).code = 1) (w : (∃ g, (g,ImportKind.AbsRef) ∈ uses) ∨ p.plan.moves k = true ∨ indirect p k = true ∧ p.options.kind.pic = true) : filled = true := by
    rcases holds.word h w with w | ⟨w,_⟩
    · exact w
    · rw [agree.pic,pic] at w; exact absurd w (by decide)
  have local_ (free : bound p k = false) (h : (row r).code = 1) : serves p s changes a n = true := by
    value way_ at h
    cases i : indirect p k
    · cases mv : p.plan.moves k
      · simp [way,free,i,mv]
      · simp [way,word_ h (.inr (.inl mv))]
    · simp [way,word_ h (.inr (.inr ⟨i,by rw [agree.pic]; exact pic⟩))]
  cases asked with
  | own home h =>
    have free := agree.home home
    simp only [ownTypes,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h
    · exact absurd h some_
    · exact local_ free h
    all_goals
      obtain ⟨n1,n2⟩ := within (s := s) agree home fun i => ifunc_named agree home holds i fun e => absurd e (by omega)
      value way_ at h
      simp only [way,n1,n2,ite_self]
  | @held t home _ type_ _ =>
    have have_ := holds.slots (ownSlot t (row r).code) (by simp)
    simp only [kept,offsets,descriptors,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      value way_ at h
      have q := have_ _ (by rw [h]; rfl)
      simp [way] at q ⊢
      simp [q]
  | load home read at_ type_ use =>
    exact load_served same (by rw [kv]; exact agree) home (by rw [kv,fv]; exact holds) (by rw [hv]; exact changed) read type_ use
  | @address g names bound_ type_ =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with h | h | h
    · value way_ at h
      simp [way,word_ h (.inl ⟨g,by simp [h]⟩)]
    all_goals
      have q := (holds.calls g (by simp [h]))
      value way_ at h
      simp only [way,q]
  | distance names bound_ _ _ h => exact absurd (by rw [h]; decide) (near (agree.shared _ names bound_))
  | @slot g names bound_ type_ _ _ =>
    have have_ := holds.slots (slotOf g (row r).code) (by simp)
    simp only [Imports.slots,offsets,descriptors,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      value way_ at h
      have q := have_ _ (by rw [h]; rfl)
      simp [way] at q ⊢
      simp [q]

/-- **A relocation that names an exported IFUNC reaches it** in the same way: the loader fills a word or a slot, and code calls the PLT entry. A distance needs an IFUNC that the
library binds itself (`near`). -/
theorem resolves_served (same : Same p a n text r) {x : X86} {cx : FileCx} {uses new late}
    (holds : Holds p s (p.link.key a.file (source p a).relocs[n]!.symbol) (s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset)) r uses new [])
    (calls : ∀ g, (g,ImportKind.PltCall) ∈ uses → s.calls.contains (p.link.key a.file (source p a).relocs[n]!.symbol) = true)
    (library : program p = false) (pic : p.options.kind.pic = true) (near : (row r).code ∈ distances → indirect p (p.link.key a.file (source p a).relocs[n]!.symbol) = true ∧ late = false)
    (asked : Resolves x cx text r uses new late) : serves p s changes a n = true := by
  have way_ (v : SystemLink.Value) (h : (X86.rule (row r).code).map (·.value) = some v) := serves_way (p := p) (s := s) (changes := changes) (a := a) (n := n) (v := v) (by rw [same.code]; exact h)
  generalize kv : p.link.key a.file (source p a).relocs[n]!.symbol = k at *
  generalize fv : s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset) = filled at *
  generalize hv : changes (a.file,a.data.index) n = ch at *
  have through (g) (h : (g,ImportKind.PltCall) ∈ uses) (i : indirect p k = true) : reached p s k = true ∧ addressed p s k = true := by
    have c := calls g h
    exact ⟨by simp [reached,c],by simp [addressed,i,stands_library library c]⟩
  cases asked with
  | @address g _ _ type_ =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with h | h | h
    · have w : filled = true := by
        rcases holds.word h (.inl ⟨g,by simp [h]⟩) with w | ⟨w,_⟩
        · exact w
        · rw [pic] at w; exact absurd w (by decide)
      value way_ at h
      simp [way,w]
    all_goals
      have q := reached_by (p := p) (.inl (calls g (by simp [h])))
      value way_ at h
      simp only [way,q]
  | @near g _ _ h =>
    obtain ⟨q1,q2⟩ := through g (by simp) (near (by rw [h]; decide)).1
    value way_ at h
    simp only [way,q1,q2,ite_self]
  | @wide g _ _ h =>
    obtain ⟨q1,q2⟩ := through g (by simp) (near (by rw [h]; decide)).1
    value way_ at h
    simp only [way,q1,q2,ite_self]
  | distance _ _ h => exact absurd (near (by rw [h]; decide)).2 (by decide)
  | @load g _ _ _ _ _ _ _ type_ =>
    have have_ := holds.slots (.Addr (.Global g)) (by simp) .address rfl
    simp only [show ¬(SystemLink.Slot.address = .module) by decide,ite_false] at have_
    simp only [kept,relaxed,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with h | h | h | h | h | h | h | h | h | h
    all_goals
      value way_ at h
      simp [way,have_]

/-- **A field with a size gets it**, if the loader writes those that the scan notes for it. A field in LLD mode that takes the size of a copy is not covered.
`own` is about a protected symbol of the image, and `zero` about a weak name without a definition in an executable. -/
theorem size_served (same : Same p a n text r) {cx : FileCx} {uses late} (agree : Agree p cx r (p.link.key a.file (source p a).relocs[n]!.symbol))
    (filled : late = true → s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset) = true) (copy : cx.common.lld = false ∨ cx.shared = true ∨ text.writable = true)
    (own : ∀ g f x, Names cx r g → cx.global_flags.val[g.val]? = some f → cx.common.resolution.globals.val[g.val]? = some x → f &&& 8#u8 = 0#u8 → x.visibility = 3#u8 → cx.common.lld = false →
      bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = false)
    (zero : ∀ g f, Names cx r g → cx.global_flags.val[g.val]? = some f → f &&& 32#u8 ≠ 0#u8 → cx.common.pic = false ∨ cx.shared = false →
      absent p (p.link.key a.file (source p a).relocs[n]!.symbol) = true)
    (asked : Sizes cx text r uses late) : serves p s changes a n = true := by
  have type_ : (row r).code ∈ sizes := by cases asked <;> assumption
  have value_ : (X86.rule (row r).code).map (·.value) = some .size := by
    simp only [sizes,List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with h | h <;> rw [h] <;> rfl
  refine serves_way (by rw [same.code]; exact value_) ?_
  unfold way
  cases asked with
  | own home => simp [agree.home home]
  | @bound g f x v names flags_ _ _ at_ see =>
    by_cases a1 : cx.common.lld = false ∧ f &&& 8#u8 = 0#u8 ∧ v = 3#u8
    · simp [own g f x names flags_ at_ a1.2.1 (see.trans a1.2.2) a1.1]
    by_cases a2 : f &&& 32#u8 ≠ 0#u8 ∧ (cx.common.pic = false ∨ cx.common.lld = false ∧ cx.shared = false)
    · simp [zero g f names flags_ a2.1 (a2.2.imp_right (·.2))]
    have a3 : ¬(cx.common.lld = true ∧ cx.shared = false ∧ text.writable = false ∧ f &&& 8#u8 ≠ 0#u8) := by
      rintro ⟨x,y,z,_⟩
      rcases copy with h | h | h
      · rw [x] at h; cases h
      · rw [y] at h; cases h
      · rw [z] at h; cases h
    have q := filled (by unfold sizeUses; rw [ite_eq_right a1,ite_eq_right a2,ite_eq_right a3])
    simp only [q,Bool.true_or]

#print axioms program_served
#print axioms call_served
#print axioms library_served
#print axioms resolves_served
#print axioms size_served
end Scan.Loop
