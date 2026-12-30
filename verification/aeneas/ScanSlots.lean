import ScanServes
import SlotTables
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! **From the tables of a link to the relocations of a file.** If the tables hold what the scan of a file notes, each of its relocations has a way to its target. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Imports Scan.Slots
open bald_reloc_scan_loop (FileCx)
open bald_reloc_records (Relocations)
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
open SystemLink (Reloc Rule X86.rule Key Slot Atom Contribution)
open SystemLink.Stages.Slots (serves source bound absent indirect near reached stands addressed changeable simpler program)
open SystemLink.Stages (Slots SlotTables Ifunc.Uses Ifunc.target Ifunc.needsAddress Ifunc.jumps)
open SystemLink.Meaning (Selection)

variable {σ : Type} [Foreign σ] [Calls σ]
variable {p : Selection} {changes : SystemLink.Meaning.Section → Nat → Bool} {a : Atom} {n : Nat}
variable {cx : FileCx} {text : X86Section} {r : bald_elf_abi.Rela}

/-! ## Whose slot it is -/

/-- The symbol that a slot is for. The word for the module of the file is for none. -/
def slotTarget : GotEntry → Option GotTarget
  | .Addr t | .TpOff t | .TlsDesc t | .TlsIndex t => some t
  | _ => none

theorem read_target {s : Full} {t : GotTarget} (read : Read cx r s t) : Target cx r t := by
  obtain ⟨⟨_,⟨u,ru,cu⟩,global,_⟩,rfl,rfl,target⟩ := read
  obtain ⟨u',ru',vu⟩ := symbol s.rela
  obtain rfl : u = u' := by simpa using ru.symm.trans ru'
  have si : s.si.val = (row s.rela).symbol := by
    rw [← vu,← cu,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have one (x : Std.Usize) (e : x.val = (row s.rela).symbol) : x = s.si := UScalar.eq_of_val_eq (e.trans si.symm)
  unfold Full.got_target at target
  cases g : s.gidx with
  | some g' =>
    simp only [ru,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,target_of,GotTarget.global,g,bind_ok,bind_tc_ok] at target
    refine .inl ⟨g',fun x e => by rw [one x e,global,g],?_⟩
    simpa using target.symm
  | none =>
    simp only [ru,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,target_of,GotTarget.local,g,bind_ok,bind_tc_ok] at target
    refine .inr ⟨fun x e => by rw [one x e,global,g],u,vu,?_⟩
    simpa using target.symm

/-- What a relocation notes is about its own symbol. -/
structure Own (cx : FileCx) (r : bald_elf_abi.Rela) (uses : List (Id × ImportKind)) (new : List GotEntry) : Prop where
  uses : ∀ y ∈ uses, Names cx r y.1
  new : ∀ e ∈ new, ∀ t, slotTarget e = some t → Target cx r t

private theorem loaded {pic : Bool} {s : Full} {x : bald_elf_abi.Sym} {f : bald_x86_got_relax.GotUse} {t : GotTarget} {c : Nat} {e : GotEntry} (mem : e ∈ gotSlots pic s x f t c) : e = .Addr t := by
  unfold gotSlots loadSlots at mem
  split at mem
  · simpa using mem
  · split at mem
    · exact absurd mem List.not_mem_nil
    · simpa using mem

private theorem global_slot {g : Id} {c : Nat} {t : GotTarget} (h : slotTarget (slotOf g c) = some t) : t = .Global g := by
  unfold slotOf threadSlot at h
  repeat' split at h
  all_goals first | exact (Option.some.inj h).symm | cases h

theorem Asked.own_ {pie : Bool} {rows : Relocations} {i : Std.Usize} {uses new m} (h : Asked pie cx text rows i r uses new m) : Own cx r uses new := by
  cases h with
  | own | own_call => exact ⟨by simp,by simp⟩
  | load home read => exact ⟨by simp,fun e m t is => by rw [loaded m] at is; cases is; exact read_target read⟩
  | address names | plt names | missing names | word names =>
    refine ⟨fun y m => ?_,by simp⟩
    first
      | (obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; exact names)
      | (rw [List.mem_singleton.mp m]; exact names)
  | slot names | call _ names =>
    refine ⟨fun y m => by rw [List.mem_singleton.mp m]; exact names,fun e m t is => ?_⟩
    rw [List.mem_singleton.mp m] at is
    first
      | exact .inl ⟨_,names,global_slot is⟩
      | (cases is; exact .inl ⟨_,names,rfl⟩)

theorem Exports.own_ {uses new late} (h : Exports cx text r uses new late) : Own cx r uses new := by
  cases h with
  | own => exact ⟨by simp,by simp⟩
  | held home target =>
    refine ⟨by simp,fun e m t is => ?_⟩
    rw [List.mem_singleton.mp m] at is
    unfold ownSlot at is
    repeat' split at is
    all_goals first | (cases is; exact target) | cases is
  | load home read => exact ⟨by simp,fun e m t is => by rw [loaded m] at is; cases is; exact read_target read⟩
  | address names | distance names => exact ⟨fun y m => by rw [List.mem_singleton.mp m]; exact names,by simp⟩
  | slot names =>
    exact ⟨fun y m => by rw [List.mem_singleton.mp m]; exact names,fun e m t is => by rw [List.mem_singleton.mp m] at is; exact .inl ⟨_,names,global_slot is⟩⟩

theorem Sizes.own_ {uses late} (h : Sizes cx text r uses late) : Own cx r uses [] := by
  cases h with
  | own => exact ⟨by simp,by simp⟩
  | bound names => exact ⟨fun y m => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; exact names,by simp⟩

theorem Resolves.own_ {x : X86} {uses new late} (h : Resolves x cx text r uses new late) : Own cx r uses new := by
  cases h with
  | address names | near names | wide names | distance names => exact ⟨fun y m => by rw [List.mem_singleton.mp m]; exact names,by simp⟩
  | load names => exact ⟨by simp,fun e m t is => by rw [List.mem_singleton.mp m] at is; cases is; exact .inl ⟨_,names,rfl⟩⟩

/-! ## The tables of the link -/

/-- The word that an entry of the GOT is for. `K` gives the claim's key of a symbol. -/
def wordOf (K : GotTarget → Key) (e : GotEntry) : Key := match slotTarget e with
  | some t => K t
  | none => 0

/-- **The tables of the link hold what a file notes.** `field` is the place of a relocation that waits for the loader, and `constant` says that its value is known when linking. -/
structure Filed (t : SlotTables) (p : Selection) (K : GotTarget → Key) (field : bald_input_types.SectionRelocationId → SystemLink.Meaning.Section × Nat)
    (constant : bald_input_types.SectionRelocationId → Prop) (b : Demands) : Prop where
  /-- A call needs no entry if it can go to the function itself, or if there is none. -/
  calls : ∀ g, (g,.PltCall) ∈ b.imports.val → K (.Global g) ∈ t.calls ∨ K (.Global g) ∈ t.fixed ∨ near p (K (.Global g)) = true ∨ absent p (K (.Global g)) = true
  fixed : ∀ g, (g,.Direct) ∈ b.imports.val → K (.Global g) ∈ t.fixed
  words : ∀ e ∈ b.got.val, ∀ q, slotKind e = some q → (q,wordOf K e) ∈ t.words
  /-- Each IFUNC has a slot, and those whose address something computes have a PLT entry that stands for it. -/
  ifuncs : ∀ x ∈ b.ifunc_targets.val, t.ifuncs.Allocated p.plan.place (K x) (x ∈ (b.canonical_ifuncs.map (·.val)).getD [])
  fields : ∀ id ∈ b.absolute.val, field id ∈ t.filled ∨ constant id

/-- The symbol of the relocation has the claim's key `k`. -/
def Keyed (K : GotTarget → Key) (cx : FileCx) (r : bald_elf_abi.Rela) (k : Key) : Prop := ∀ t, Target cx r t → K t = k

variable {t : SlotTables} {K : GotTarget → Key} {field : bald_input_types.SectionRelocationId → SystemLink.Meaning.Section × Nat}
  {constant : bald_input_types.SectionRelocationId → Prop} {b : Demands} {k : Key}

theorem ifunc_target {x : GotTarget} (h : ifuncAt cx r = some x) : Target cx r x := by
  unfold ifuncAt at h
  have global (si : Std.Usize) (e : si.val = (row r).symbol) : FileCx.global cx si = ok (globalAt cx (row r).symbol) := by rw [global_exact,e]
  obtain ⟨u,_,vu⟩ := symbol r
  split at h
  · rename_i g at_
    split at h
    · cases h
    · cases h; exact .inl ⟨g,fun si e => by rw [global si e,at_],rfl⟩
  · rename_i at_
    split at h
    · split at h
      · cases h
        refine .inr ⟨fun si e => by rw [global si e,at_],u,vu,?_⟩
        congr 1
        exact UScalar.eq_of_val_eq (by
          rw [← vu]
          change (BitVec.ofNat 32 u.val).toNat = _
          simp)
      · cases h
    · cases h

/-- **What `ScanServes` asks of the tables**, for a relocation that notes these uses and slots. -/
theorem holds_of (filed : Filed t p K field constant b) {uses new} {left : List bald_input_types.SectionRelocationId} {named stub : List GotTarget}
    (own : Own cx r uses new) (keyed : Keyed K cx r k) (noted : Recorded uses new left named stub b) {place : SystemLink.Meaning.Section × Nat}
    (word : (row r).code = 1 → (∃ g, (g,.AbsRef) ∈ uses) ∨ p.plan.moves k = true ∨ indirect p k = true ∧ p.options.kind.pic = true →
      ∃ id ∈ left, field id = place ∧ (constant id → p.options.kind.pic = false ∧ k ∈ t.fixed))
    (ifuncs : named ≠ [] → ∃ x ∈ named, x ∈ stub ∧ Target cx r x) : Holds p (t.slots p) k ((t.slots p).filled.contains place) r uses new named where
  calls g m := by
    have is := keyed _ (.inl ⟨g,own.uses _ m,rfl⟩)
    rcases filed.calls g (noted.uses _ m) with h | h | h | h
    · exact reached_by (.inl (SlotTables.call (is ▸ h)))
    · exact reached_by (.inr (SlotTables.fixed_ (is ▸ h)))
    · rw [is] at h; simp [reached,h]
    · rw [is] at h; simp [reached,h]
  fixed g m := by
    have is := keyed _ (.inl ⟨g,own.uses _ m,rfl⟩)
    exact SlotTables.fixed_ (is ▸ filed.fixed g (noted.uses _ m))
  word one h := by
    obtain ⟨id,m,rfl,free⟩ := word one h
    rcases filed.fields id (noted.left _ m) with h | h
    · exact .inl (SlotTables.field h)
    · exact .inr ((free h).imp_right SlotTables.fixed_)
  slots e m q is := by
    have h := SlotTables.word (p := p) (filed.words e (noted.new _ m) q is)
    have key : wordOf K e = if q = .module then 0 else k := by
      unfold wordOf
      cases e <;> simp only [slotKind,Option.some.injEq,reduceCtorEq] at is <;> subst is <;>
        first | rfl | exact keyed _ (own.new _ m _ rfl)
    rw [← key]; exact h
  ifuncs some_ := by
    obtain ⟨x,m,s,target⟩ := ifuncs some_
    have h := filed.ifuncs x (noted.named _ m)
    rw [keyed _ target] at h
    exact SlotTables.stub (h.imp_right fun ⟨i,e,a,b,c,d⟩ => ⟨i,e,a,b,c,fun _ => d (noted.stub _ s)⟩)


/-! ## One relocation -/

/-- The types whose way depends on the PLT entries of the link. -/
private def viaEntry : List Nat := [1,4,31] ++ direct ++ kept ++ relaxed

private theorem quiet {c : Nat} (no : c ∉ viaEntry) {rule : Rule} (is : X86.rule c = some rule) :
    match rule.value with | .slotRelative .address | .slotOffset .address | .address | .relative | .fromTable | .branch | .branchFromTable => False | _ => True := by
  have small : c < 64 := by
    by_contra big
    have : X86.rule c = none := by unfold X86.rule; split <;> first | omega | rfl
    rw [this] at is; cases is
  have all : ∀ c < 64, c ∉ viaEntry → ∀ rule, X86.rule c = some rule →
      (match rule.value with | .slotRelative .address | .slotOffset .address | .address | .relative | .fromTable | .branch | .branchFromTable => False | _ => True) := by
    intro c small no rule is
    interval_cases c <;> first
      | exact absurd (by decide) no
      | (cases is; trivial)
      | cases is
  exact all c small no rule is

/-- The other types do not care about the PLT entries. -/
private theorem apart {s u : Slots} (no : (source p a).relocs[n]!.code ∉ viaEntry) (words : u.words = s.words) (filled : u.filled = s.filled)
    (h : serves p u changes a n = true) : serves p s changes a n = true := by
  unfold serves at h ⊢
  rw [words,filled] at h
  cases is : X86.rule (source p a).relocs[n]!.code with
  | none => simpa only [is] using h
  | some rule =>
    have q := quiet no is
    simp only [is] at h ⊢
    generalize rule.value = v at h q
    revert h q
    split <;> simp_all


/-- The value of a word is known when linking: the word is for a symbol of a program at fixed addresses, or the address does not move with the image. An
IFUNC needs a PLT entry that stands for it (`stub`), and a library's symbol a copy or such an entry. -/
def Settled (t : SlotTables) (p : Selection) (k : Key) (stub : List GotTarget) : Prop :=
  if bound p k = true ∧ absent p k = false then p.options.kind.pic = false ∧ k ∈ t.fixed
  else if indirect p k = true then p.options.kind.pic = false ∧ stub ≠ [] else p.plan.moves k = false

/-- Bald and the reference see the same relocation, and agree about its symbol. -/
structure Agreed (p : Selection) (a : Atom) (n : Nat) (K : GotTarget → Key) (text : X86Section) (cx : FileCx) (r : bald_elf_abi.Rela) : Prop where
  same : Same p a n text r
  agree : Agree p cx r (p.link.key a.file (source p a).relocs[n]!.symbol)
  kind : (ifuncAt cx r).isSome = true → p.plan.kind (p.link.key a.file (source p a).relocs[n]!.symbol) = 10
  keyed : Keyed K cx r (p.link.key a.file (source p a).relocs[n]!.symbol)
  has : cx.has_ifuncs = cx.common.has_ifuncs

/-- The relocation, with the place where its word waits for the loader. -/
structure Rowed (t : SlotTables) (p : Selection) (a : Atom) (n : Nat) (K : GotTarget → Key) (field : bald_input_types.SectionRelocationId → SystemLink.Meaning.Section × Nat)
    (constant : bald_input_types.SectionRelocationId → Prop) (text : X86Section) (cx : FileCx) (head : bald_elf_abi.Shdr) (r : bald_elf_abi.Rela) (left : List bald_input_types.SectionRelocationId) : Prop
    extends Agreed p a n K text cx r where
  /-- A word is among those that wait for the loader, unless its value is known. -/
  word : (row r).code = 1 → ∃ id ∈ left, field id = ((a.file,a.data.index),(source p a).relocs[n]!.offset) ∧
    (constant id → Settled t p (p.link.key a.file (source p a).relocs[n]!.symbol) (if cx.has_ifuncs then stubsOf cx head r else []))

variable {head : bald_elf_abi.Shdr} {left : List bald_input_types.SectionRelocationId}

private theorem stubs_named {x : GotTarget} (h : x ∈ stubsOf cx head r) : x ∈ ifuncsOf cx r ∧ ifuncAt cx r = some x := by
  unfold stubsOf at h
  split at h
  · refine ⟨h,?_⟩
    unfold ifuncsOf at h
    split at h
    · cases h
    · simpa using h
  · cases h

/-- **A word reaches its target**: the loader fills it, or its value is known. -/
theorem word_served (filed : Filed t p K field constant b) (rowed : Rowed t p a n K field constant text cx head r left) {uses new}
    (noted : Recorded uses new left (if cx.has_ifuncs then ifuncsOf cx r else []) (if cx.has_ifuncs then stubsOf cx head r else []) b) (one : (row r).code = 1) :
    serves p (t.slots p) changes a n = true := by
  refine serves_way (v := .address) (by rw [rowed.same.code,one]; rfl) ?_
  obtain ⟨id,m,at_,settled⟩ := rowed.word one
  rcases filed.fields id (noted.left _ m) with h | h
  · rw [at_] at h
    have h := SlotTables.field (p := p) h
    simp only [way,h,Bool.true_or]
  have h := settled h
  unfold Settled at h
  unfold way
  split at h
  · rename_i c
    simp [c.1,c.2,h.1,SlotTables.fixed_ (p := p) h.2]
  · rename_i c
    split at h
    · rename_i i
      obtain ⟨pic,some_⟩ := h
      have st : stands p (t.slots p) (p.link.key a.file (source p a).relocs[n]!.symbol) = true := by
        obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ some_
        have on := (rowed.agree.ifunc i).1
        rw [ite_eq_left on] at m
        obtain ⟨m',is⟩ := stubs_named m
        have h := filed.ifuncs x (noted.named _ (by rw [ite_eq_left on]; exact m'))
        rw [rowed.keyed _ (ifunc_target is)] at h
        exact SlotTables.stub (h.imp_right fun ⟨i,e,a,b,c,d⟩ => ⟨i,e,a,b,c,fun _ => d (noted.stub _ (by rw [ite_eq_left on]; exact m))⟩)
      have free : bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = false := by simp [indirect] at i; exact i.2
      simp [free,i,pic,st]
    · rename_i i
      have : (bound p (p.link.key a.file (source p a).relocs[n]!.symbol) && !absent p (p.link.key a.file (source p a).relocs[n]!.symbol)) = false := by
        by_contra q
        exact c (by simpa using q)
      simp [this,i,h]

/-- A row with a slot for the address is served by it. -/
private theorem slot_served {s : Slots} (is : (source p a).relocs[n]!.code ∈ kept ++ relaxed) (w : s.words.contains (.address,p.link.key a.file (source p a).relocs[n]!.symbol) = true) :
    serves p s changes a n = true := by
  have way_ (v : SystemLink.Value) (h : (X86.rule (source p a).relocs[n]!.code).map (·.value) = some v) := serves_way (p := p) (s := s) (changes := changes) (a := a) (n := n) (v := v) h
  simp only [kept,relaxed,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at is
  rcases is with h | h | h | h | h | h | h | h | h | h
  all_goals
    value way_ at h
    simp only [way,w,Bool.true_or]

/-- The tables with a PLT entry for `k`. -/
private def withStub (p : Selection) (s : Slots) (k : Key) : Slots := { s with
  calls := s.calls.insert k, stub := match p.plan.place k with | .inside f n off => s.stub.insert ((f,n),off) k | _ => s.stub }

private theorem withStub_stands (p : Selection) (s : Slots) (k : Key) : stands p (withStub p s k) k = true := by
  unfold stands withStub
  split
  · rename_i f n off at_
    split
    · simp [at_]
    · simp
  · simp

/-- **A relocation that names an IFUNC of the image**, whatever the scan has noted for it: `rest` says it for tables where a PLT entry stands for the IFUNC. -/
theorem ifunc_served (filed : Filed t p K field constant b) (rowed : Rowed t p a n K field constant text cx head r left) {uses new}
    (noted : Recorded uses new left (if cx.has_ifuncs then ifuncsOf cx r else []) (if cx.has_ifuncs then stubsOf cx head r else []) b) (own : Own cx r uses new)
    (i : indirect p (p.link.key a.file (source p a).relocs[n]!.symbol) = true) (type_ : (row r).code ≠ 1)
    (load : (row r).code ∈ kept ++ relaxed → ∃ e ∈ new, slotKind e = some .address)
    (rest : ∀ s : Slots, Holds p s (p.link.key a.file (source p a).relocs[n]!.symbol) (s.filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset)) r uses new
      (if cx.has_ifuncs then ifuncsOf cx r else []) → serves p s changes a n = true) : serves p (t.slots p) changes a n = true := by
  obtain ⟨on,some_⟩ := rowed.agree.ifunc i
  obtain ⟨x,is⟩ := Option.isSome_iff_exists.mp some_
  have named : x ∈ ifuncsOf cx r := by simp [ifuncsOf,type_,is]
  have target := ifunc_target is
  have table := filed.ifuncs x (noted.named _ (by rw [ite_eq_left on]; exact named))
  rw [rowed.keyed _ target] at table
  have holds := fun h => holds_of (p := p) (place := ((a.file,a.data.index),(source p a).relocs[n]!.offset)) filed own rowed.keyed noted (fun e => absurd e type_) h
  by_cases d : (row r).code ∈ direct
  · refine rest _ (holds fun _ => ⟨x,by rw [ite_eq_left on]; exact named,?_,target⟩)
    rw [ite_eq_left on]
    unfold stubsOf
    rw [ite_eq_left (by simp [stubbed,d,type_])]
    exact named
  by_cases call : (row r).code ∈ [4,31]
  · have reach : reached p (t.slots p) (p.link.key a.file (source p a).relocs[n]!.symbol) = true := reached_by (.inl (SystemLink.Stages.Ifunc.Table.projected table).1)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at call
    have way_ (v : SystemLink.Value) (h : (X86.rule (row r).code).map (·.value) = some v) := serves_way (p := p) (s := t.slots p) (changes := changes) (a := a) (n := n) (v := v) (by rw [rowed.same.code]; exact h)
    rcases call with h | h
    all_goals
      value way_ at h
      simp only [way,reach]
  by_cases got : (row r).code ∈ kept ++ relaxed
  · obtain ⟨e,m,q⟩ := load got
    refine slot_served (by rw [rowed.same.code]; exact got) ?_
    have w := SlotTables.word (p := p) (filed.words e (noted.new _ m) _ q)
    have key : wordOf K e = p.link.key a.file (source p a).relocs[n]!.symbol := by
      unfold wordOf
      cases e <;> simp only [slotKind,Option.some.injEq,reduceCtorEq] at q
      exact rowed.keyed _ (own.new _ m _ rfl)
    rwa [key] at w
  refine apart (u := withStub p (t.slots p) (p.link.key a.file (source p a).relocs[n]!.symbol)) ?_ rfl rfl (rest _ ⟨fun g _ => reached_by (.inl (by simp [withStub])),fun g m => ?_,fun e => absurd e type_,fun e m q is => ?_,fun _ => withStub_stands ..⟩)
  · rw [rowed.same.code]
    simp only [viaEntry,List.mem_append,not_or] at *
    refine ⟨⟨⟨?_,d⟩,got.1⟩,got.2⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at call ⊢
    exact ⟨type_,call⟩
  · have is := rowed.keyed _ (.inl ⟨g,own.uses _ m,rfl⟩)
    exact SlotTables.fixed_ (is ▸ filed.fixed g (noted.uses _ m))
  · have h := SlotTables.word (p := p) (filed.words e (noted.new _ m) q is)
    have key : wordOf K e = if q = .module then 0 else p.link.key a.file (source p a).relocs[n]!.symbol := by
      unfold wordOf
      cases e <;> simp only [slotKind,Option.some.injEq,reduceCtorEq] at is <;> subst is <;>
        first | rfl | exact rowed.keyed _ (own.new _ m _ rfl)
    rw [← key]; exact h


/-- A load of the address of an IFUNC keeps its slot. -/
private theorem ifunc_load {s : Full} {u x : GotTarget} {y : bald_elf_abi.Sym} {f : bald_x86_got_relax.GotUse} {pic : Bool} {c : Nat} (read : Read cx r s u)
    (at_ : s.cx.obj.symbols.val[s.si.val]? = some y) (has : cx.common.has_ifuncs = true) (is : ifuncAt cx r = some x) : ∃ e ∈ gotSlots pic s y f u c, slotKind e = some .address := by
  refine ⟨.Addr u,?_,rfl⟩
  have stays : moves pic s y = false := by
    obtain ⟨⟨_,⟨u,ru,cu⟩,global,flags⟩,rfl,rfl,target⟩ := read
    obtain ⟨u',ru',vu⟩ := symbol s.rela
    obtain rfl : u = u' := by simpa using ru.symm.trans ru'
    have si : s.si.val = (row s.rela).symbol := by
      rw [← vu,← cu,UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have here : globalAt s.cx (row s.rela).symbol = s.gidx := by
      have := (global_exact s.cx s.si).symm.trans global
      rw [si] at this
      simpa using this
    unfold ifuncAt at is
    rw [here] at is
    unfold moves
    cases g : s.gidx with
    | none =>
      rw [g,← si,at_] at is
      simp only at is ⊢
      split at is
      · rename_i h; simp [has,h]
      · cases is
    | some g' =>
      rw [g] at is flags
      simp only at is ⊢
      have fl : s.cx.global_flags.val[g'.val]? = some s.flags := by
        have same : (UScalar.cast .Usize g' : Std.Usize).val = g'.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by have := g'.hBounds; have : g'.val < 2^32 := this; scalar_tac)
        simp only [core.option.Option.map_or,scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8.call_once,bald_input_types.GlobalId.index,lift,bind_ok,bind_tc_ok,
          Slice.index_usize,same] at flags
        split at flags
        · exact absurd flags (by simp)
        · rename_i v e
          have e : s.cx.global_flags.val[(UScalar.cast .Usize g' : Std.Usize).val]? = some v := e
          rw [← same,e]; simpa using flags
      rw [fl] at is
      simp only [Option.getD_some] at is
      split at is
      · cases is
      · rename_i h; simp [has,h]
  unfold gotSlots loadSlots
  simp [stays]


/-- No IFUNC of the image has a name that the loader binds. -/
private theorem unbound {g : Id} (agree : Agree p cx r k) (names : Names cx r g) (shared : Shared cx g) (i : indirect p k = true) : False := by
  have := agree.shared g names shared
  simp [indirect,this] at i

private theorem ordinary {uses new} (filed : Filed t p K field constant b) (rowed : Rowed t p a n K field constant text cx head r left)
    (noted : Recorded uses new left (if cx.has_ifuncs then ifuncsOf cx r else []) (if cx.has_ifuncs then stubsOf cx head r else []) b) (own : Own cx r uses new)
    (type_ : (row r).code ≠ 1) (free : (ifuncsOf cx r ≠ [] → bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = false))
    (i : indirect p (p.link.key a.file (source p a).relocs[n]!.symbol) = false) :
    Holds p (t.slots p) (p.link.key a.file (source p a).relocs[n]!.symbol) ((t.slots p).filled.contains ((a.file,a.data.index),(source p a).relocs[n]!.offset)) r uses new
      (if cx.has_ifuncs then ifuncsOf cx r else []) := by
  refine holds_of filed own rowed.keyed noted (fun e => absurd e type_) fun some_ => ?_
  exfalso
  split at some_
  · have ex : (ifuncAt cx r).isSome = true := by
      unfold ifuncsOf at some_
      split at some_
      · exact absurd rfl some_
      · cases h : ifuncAt cx r with
        | none => rw [h] at some_; exact absurd rfl some_
        | some _ => rfl
    simp [indirect,rowed.kind ex,free some_] at i
  · exact some_ rfl

/-- **A relocation of an executable reaches its target through the tables of the link**, if they hold the notes of its file. -/
theorem program_row (filed : Filed t p K field constant b) (rowed : Rowed t p a n K field constant text cx head r left) (is : program p = true)
    {pie : Bool} {rows : Relocations} {i : Std.Usize} {uses new m} (image : pie = p.options.kind.pic)
    (noted : Recorded uses new left (if cx.has_ifuncs then ifuncsOf cx r else []) (if cx.has_ifuncs then stubsOf cx head r else []) b)
    (free : ifuncsOf cx r ≠ [] → bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = false)
    (changed : ∀ q, (X86.rule (row r).code).bind (·.value.slot) = some q → (∀ e ∈ new, slotKind e ≠ some q) → changes (a.file,a.data.index) n = true)
    (wide : pie = true → (row r).code ∉ narrow) (some_ : (row r).code ≠ 0)
    (asked : Asked pie cx text rows i r uses new m) : serves p (t.slots p) changes a n = true := by
  by_cases one : (row r).code = 1
  · exact word_served filed rowed noted one
  cases ind : indirect p (p.link.key a.file (source p a).relocs[n]!.symbol) with
  | false => exact program_served rowed.same is rowed.agree image (ordinary filed rowed noted asked.own_ one free ind) changed wide some_ asked
  | true =>
    refine ifunc_served filed rowed noted asked.own_ ind one (fun got => ?_) fun s holds => program_served rowed.same is rowed.agree image holds changed wide some_ asked
    obtain ⟨on,ex⟩ := rowed.agree.ifunc ind
    obtain ⟨x,at_⟩ := Option.isSome_iff_exists.mp ex
    cases asked with
    | own _ _ h =>
      exfalso
      rcases h with h | h
      · have : ∀ c ∈ plain, c ∉ kept ++ relaxed := by decide
        exact this _ h got
      · obtain ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩ := h <;> rw [h] at got <;> exact absurd got (by decide)
    | own_call _ _ _ h =>
      obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := h <;> rw [h] at got <;> exact absurd got (by decide)
    | load _ read y => exact ifunc_load read y (rowed.has ▸ on) at_
    | address names imported => obtain ⟨f,a,b,_,_,c,d⟩ := imported.flags; exact (unbound rowed.agree names ⟨f,a,b,c,d⟩ ind).elim
    | missing names h => obtain ⟨f,a,b,c,d,_⟩ := h; exact (unbound rowed.agree names ⟨f,a,b,c,d⟩ ind).elim
    | plt names shared | word names shared | slot names shared | call _ names shared => exact (unbound rowed.agree names shared ind).elim


/-- **A relocation of a shared library reaches its target through the tables of the link** in the same way. -/
theorem library_row (filed : Filed t p K field constant b) (rowed : Rowed t p a n K field constant text cx head r left) {uses new late} (pic : cx.common.pic = true)
    (noted : Recorded uses new left (if cx.has_ifuncs then ifuncsOf cx r else []) (if cx.has_ifuncs then stubsOf cx head r else []) b)
    (free : ifuncsOf cx r ≠ [] → bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = false)
    (changed : ∀ q, (X86.rule (row r).code).bind (·.value.slot) = some q → (∀ e ∈ new, slotKind e ≠ some q) → changes (a.file,a.data.index) n = true)
    (some_ : (row r).code ≠ 0) (near : bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = true → (row r).code ∉ distances)
    (asked : Exports cx text r uses new late) : serves p (t.slots p) changes a n = true := by
  by_cases one : (row r).code = 1
  · exact word_served filed rowed noted one
  cases ind : indirect p (p.link.key a.file (source p a).relocs[n]!.symbol) with
  | false => exact library_served rowed.same rowed.agree (ordinary filed rowed noted asked.own_ one free ind) changed pic some_ near asked
  | true =>
    refine ifunc_served filed rowed noted asked.own_ ind one (fun got => ?_) fun s holds => library_served rowed.same rowed.agree holds changed pic some_ near asked
    obtain ⟨on,ex⟩ := rowed.agree.ifunc ind
    obtain ⟨x,at_⟩ := Option.isSome_iff_exists.mp ex
    cases asked with
    | own _ h =>
      have : ∀ c ∈ ownTypes, c ∉ kept ++ relaxed := by decide
      exact absurd got (this _ h)
    | held _ _ h =>
      refine ⟨_,List.mem_singleton.mpr rfl,?_⟩
      have : ∀ c ∈ kept ++ offsets ++ 19 :: 20 :: descriptors, c ∈ kept ++ relaxed → c ∈ kept := by decide
      have low := this _ h got
      simp only [kept,List.mem_cons,List.not_mem_nil,or_false] at low
      rcases low with h | h | h | h <;> rw [h] <;> rfl
    | load _ read y => exact ifunc_load read y (rowed.has ▸ on) at_
    | address names shared | distance names shared | slot names shared => exact (unbound rowed.agree names shared ind).elim

/-- **So does one that names an IFUNC which another module can define.** Libraries have no fixed addresses for calls (`plain_`). -/
theorem resolves_row (filed : Filed t p K field constant b) (rowed : Rowed t p a n K field constant text cx head r left) {x : X86} {uses new late}
    (noted : Recorded uses new left (if cx.has_ifuncs then ifuncsOf cx r else []) (if cx.has_ifuncs then stubsOf cx head r else []) b)
    (kind : p.plan.kind (p.link.key a.file (source p a).relocs[n]!.symbol) = 10) (plain_ : t.fixed = []) (library : program p = false) (pic : p.options.kind.pic = true)
    (near : (row r).code ∈ distances → indirect p (p.link.key a.file (source p a).relocs[n]!.symbol) = true ∧ late = false)
    (asked : Resolves x cx text r uses new late) : serves p (t.slots p) changes a n = true := by
  by_cases one : (row r).code = 1
  · exact word_served filed rowed noted one
  have own := asked.own_
  refine resolves_served rowed.same (holds_of filed own rowed.keyed (stub := []) ⟨noted.uses,noted.new,noted.left,by simp,by simp⟩ (fun e => absurd e one) (fun h => absurd rfl h)) (fun g m => ?_) library pic near asked
  have is := rowed.keyed _ (.inl ⟨g,own.uses _ m,rfl⟩)
  rcases filed.calls g (noted.uses _ m) with h | h | h | h
  · exact SlotTables.call (is ▸ h)
  · rw [plain_] at h; cases h
  · -- an IFUNC is never at a known address
    rw [is] at h
    simp [SystemLink.Stages.Slots.near,indirect,kind] at h
  · simp [absent,library] at h

/-- **A field with a size gets it** through the tables of the link. -/
theorem size_row (filed : Filed t p K field constant b) (rowed : Rowed t p a n K field constant text cx head r left) {uses late}
    (noted : Recorded uses [] left (if cx.has_ifuncs then ifuncsOf cx r else []) (if cx.has_ifuncs then stubsOf cx head r else []) b)
    (filled : late = true → ∃ id ∈ left, field id = ((a.file,a.data.index),(source p a).relocs[n]!.offset) ∧ ¬constant id)
    (copy : cx.common.lld = false ∨ cx.shared = true ∨ text.writable = true)
    (own : ∀ g f x, Names cx r g → cx.global_flags.val[g.val]? = some f → cx.common.resolution.globals.val[g.val]? = some x → f &&& 8#u8 = 0#u8 → x.visibility = 3#u8 → cx.common.lld = false →
      bound p (p.link.key a.file (source p a).relocs[n]!.symbol) = false)
    (zero : ∀ g f, Names cx r g → cx.global_flags.val[g.val]? = some f → f &&& 32#u8 ≠ 0#u8 → cx.common.pic = false ∨ cx.shared = false →
      absent p (p.link.key a.file (source p a).relocs[n]!.symbol) = true)
    (asked : Sizes cx text r uses late) : serves p (t.slots p) changes a n = true := by
  refine size_served rowed.same rowed.agree (fun e => ?_) copy own zero asked
  obtain ⟨id,m,at_,no⟩ := filled e
  have h := (filed.fields id (noted.left _ m)).resolve_right no
  rw [at_] at h
  exact SlotTables.field h

#print axioms program_row
#print axioms library_row
#print axioms resolves_row
#print axioms size_row
end Scan.Loop
