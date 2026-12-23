import SystemLinkTlsAccess

/-! Accesses in our own files that do not search for a name: offsets in the block of this file, or
from the thread pointer. The calls that find a block, and what else the inputs refer to, reach
their functions. -/
namespace SystemLink.Thread
open Relr Relr.Elf Relr.Store Relr.Dynamic
open Relr.Dynamic.Runtime (Call)
open Relr.Dynamic.Tls (Module Block Binding lookup)

variable {x : Image} {b : ByteArray} {v : View} {l : View.Loader} {t : Modules} {address : Key → Nat}

/-! ## Local dynamic -/

/-- The entry for this file itself leads to the start of its block. -/
theorem module_asks (k : Linked x b v) (placed : Placed x v t) {key : Key} {n : Nat} (mem : (Slot.module,key,n) ∈ x.plan.slots) :
    Asks v b t.program t.own.delta .general (x.word n) (.own 0) ∧ Quiet v b (x.word n) ∧ (Way.general = .general → Quiet v b (x.word n+8)) := by
  obtain ⟨_,words⟩ := k.facts.threads _ (Array.mem_toList_iff.mpr mem) (by simp) (by simp)
  simp only [Image.threadWords,List.zipIdx_cons,List.zipIdx_nil,List.forall_mem_cons] at words
  refine ⟨⟨?_,by rw [← word_next k]; exact words.2.1⟩,
    slot_quiet k (i := 0) mem (by simp) (by simp [Image.threadWords]),fun _ => ?_⟩
  · rw [show v.word b (x.word n) = _ from words.1]
    cases s : x.plan.shared <;> simp [Self,placed.program,s]
  · rw [← word_next k]
    exact slot_quiet k (i := 1) mem (by simp) (by simp [Image.threadWords])

/-- A field that holds an offset alone. -/
structure Offset (x : Image) (v : View) (f : Image.Field) (value : Value) (width : Nat) (fit : Fit) : Prop where
  mem : f ∈ x.fields
  rule : f.rule = .whole value width fit
  plain : f.reloc.base = none
  still : (x.plan.atoms[f.atom]!).data.writes = true → v.sites[f.addr]? = none

private theorem offset_value (k : Linked x b v) {f : Image.Field} {value : Value} {width : Nat} {fit : Fit} (o : Offset x v f value width fit)
    (some_ : width ≠ 0) (history : List Call) :
    (peek width (v.memory b l history) (l.bias+f.addr) : Int) = f.value % 2^(8*width) ∧ f.rule.holds f.value = true := by
  have eq : f.rule.width = width := by rw [o.rule]; rfl
  obtain ⟨p,_,same⟩ := file_peek (l := l) k.usual k.facts k.read o.mem (by rwa [eq]) o.still history
  obtain ⟨shows_,holds⟩ := field_loaded (l := l) k.usual k.facts k.read o.mem (by rwa [eq]) o.still history
  rw [eq] at same shows_
  have small := View.number_small b p width
  rw [← same] at small
  rw [o.rule] at shows_
  refine ⟨Rule.whole_shows ?_ shows_,holds⟩
  rwa [show (2:Nat)^(8*width) = 256^width by rw [Nat.pow_mul]]

/-- An offset in the block of this file, for use after a call that finds the block. -/
theorem block_offset (k : Linked x b v) (some_ : v.template.isSome = true) {f : Image.Field} {width : Nat} {fit : Fit}
    (o : Offset x v f .templateOffset width fit) (wide : width = 4 ∨ width = 8) (history : List Call) {off : Nat}
    (is : (off : Int) = (x.symbol (x.fieldKey f) : Int)+f.reloc.addend-x.layout.template) (small : off < 2^(8*width)) :
    peek width (v.memory b l history) (l.bias+f.addr) = off := by
  obtain ⟨tm,htm⟩ := Option.isSome_iff_exists.mp some_
  obtain ⟨one,_,two,_⟩ := k.facts.thread tm htm
  have block : x.layout.block = x.layout.template := by rw [two,one,k.machine]; rfl
  have value := (offset_value (l := l) k o (by omega) history).1
  have same : f.value % 2^64 = (off : Int) % 2^64 := by
    rw [value_exact k o.mem o.plain (by rw [o.rule]; simp [Rule.whole]),o.rule,is]
    simp only [Rule.whole,Value.compute,Image.meaning,block]
  rcases wide with rfl | rfl
  · simp only [Nat.reduceMul] at value small ⊢
    have : f.value % 2^32 = (off : Int) % 2^32 := by omega
    omega
  · simp only [Nat.reduceMul] at value small ⊢
    omega

/-- Local dynamic: a call finds the start of the block of this file, and the offset in any later
instruction leads from there to the variable. -/
theorem local_reaches (k : Linked x b v) (placed : Placed x v t) (answers : t.Answers v b l) {f g : Image.Field}
    (a : Access x v f .module) (o : Offset x v g .templateOffset 4 .signed) (some_ : v.template.isSome = true)
    {off : Nat} (is : (off : Int) = (x.symbol (x.fieldKey g) : Int)+g.reloc.addend-x.layout.template) (narrow : off < 2^32)
    (sizes : t.own.segment.filesz ≤ t.own.segment.memsz) (inside : off < t.own.segment.memsz) (history : List Call)
    (small : ∀ n, (Slot.module,0,n) ∈ x.plan.slots → l.bias+x.word n < 2^64)
    {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks) (live : t.own.block tp ∈ blocks) :
    Reaches blocks tp t.own off
      ((Way.general.find (v.memory b l history) (reach (v.memory b l history) (l.bias+f.addr)) blocks tp t.resolver).map
        (·+peek 4 (v.memory b l history) (l.bias+g.addr))) := by
  obtain ⟨n,mem,eq⟩ := access_entry (l := l) k a history
  have size := block_size (tp := tp) sizes
  have start := entry_finds k.usual k.read answers (module_asks k placed mem).1 (module_asks k placed mem).2 (m := t.own) (off := 0) ⟨rfl,rfl⟩ valid live
    (by omega) history
  rw [eq,Nat.mod_eq_of_lt (small n mem),start,block_offset k some_ o (.inl rfl) history is narrow]
  exact ⟨rfl,isolated_at valid live (by omega),starts valid live inside⟩

/-- `_TLS_MODULE_BASE_` is offset zero, so its descriptor finds the start of the block as well. -/
theorem base_variable {key : Key} (own : x.plan.dynamic key = false) (is : x.symbol key = x.layout.template) :
    variable_ x key = .own 0 := by
  simp [variable_,own,is]

/-- The same after a descriptor for the start of the block. -/
theorem descriptor_offset (k : Linked x b v) (placed : Placed x v t) (answers : t.Answers v b l) {f g : Image.Field}
    (a : Access x v f .descriptor) (own : x.plan.dynamic (x.fieldKey f) = false) (base : x.symbol (x.fieldKey f) = x.layout.template)
    (o : Offset x v g .templateOffset 4 .signed) (some_ : v.template.isSome = true)
    {off : Nat} (is : (off : Int) = (x.symbol (x.fieldKey g) : Int)+g.reloc.addend-x.layout.template) (narrow : off < 2^32)
    (sizes : t.own.segment.filesz ≤ t.own.segment.memsz) (inside : off < t.own.segment.memsz) (history : List Call)
    (small : ∀ n, (Slot.descriptor,x.fieldKey f,n) ∈ x.plan.slots → l.bias+x.word n < 2^64)
    {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks) (live : t.own.block tp ∈ blocks) :
    Reaches blocks tp t.own off
      ((Way.descriptor.find (v.memory b l history) (reach (v.memory b l history) (l.bias+f.addr)) blocks tp t.resolver).map
        (·+peek 4 (v.memory b l history) (l.bias+g.addr))) := by
  have start := (access_reaches k placed answers (w := .descriptor) a (fun _ => some_) (m := t.own) (off := 0)
    (by rw [base_variable own base]; exact ⟨rfl,rfl⟩) sizes (by omega) history small valid live).address
  have size := block_size (tp := tp) sizes
  rw [start,block_offset k some_ o (.inl rfl) history is narrow]
  exact ⟨rfl,isolated_at valid live (by omega),starts valid live inside⟩

/-! ## Local exec -/

/-- A program adds a stored offset to the thread pointer. The sum is the address of the variable. -/
theorem exec_reaches (k : Linked x b v) (placed : Placed x v t) (program : x.plan.shared = false) {f : Image.Field}
    (o : Offset x v f .threadOffset 4 .signed) (some_ : v.template.isSome = true)
    {off : Nat} (is : (off : Int) = (x.symbol (x.fieldKey f) : Int)+f.reloc.addend-x.layout.template)
    (sizes : t.own.segment.filesz ≤ t.own.segment.memsz) (inside : off < t.own.segment.memsz) (history : List Call)
    {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks) (live : t.own.block tp ∈ blocks) :
    let d := peek 4 (v.memory b l history) (l.bias+f.addr)
    Reaches blocks tp t.own off (some ((tp+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64)) := by
  intro d
  obtain ⟨value,holds⟩ := offset_value (l := l) k o (by omega) history
  have same : f.value % 2^64 = ((off : Int)+x.layout.template-x.layout.thread) % 2^64 := by
    rw [value_exact k o.mem o.plain (by rw [o.rule]; simp [Rule.whole]),o.rule,is]
    simp only [Rule.whole,Value.compute,Image.meaning]
    congr 1
    omega
  have delta := placed.delta program some_
  have bounds : -2^31 ≤ f.value ∧ f.value < 2^31 := by
    rw [o.rule] at holds
    simp only [Rule.whole,Rule.holds,Bool.and_eq_true] at holds
    have := holds.1
    simp [CoreLink.Patch.Fit.within] at this
    omega
  have size := block_size (tp := tp) sizes
  have fit : t.own.delta ≤ tp ∧ tp < 2^64 ∧ t.own.segment.memsz ≤ t.own.delta := by
    have valid := valid
    simp only [Tls.layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
    obtain ⟨_,_,_,_,_⟩ := (valid.2 _ live).1
    simp only [Module.block] at *
    omega
  refine ⟨congrArg some ?_,isolated_at valid live (by omega),starts valid live inside⟩
  change _ = tp-t.own.delta+off
  change (d : Int) = _ at value
  simp only [Nat.reduceMul] at value
  split <;> omega

/-! ## Calls -/

/-- The loader fills the word at `site` with the address of the symbol that the inputs name, with the
library and version that the link has chosen. -/
def Imports (x : Image) (b : ByteArray) (v : View) (key : Key) (site : Nat) : Prop :=
  ∃ row, x.tables.rowOf[key]? = some row ∧ v.word b site = some (.found row 0) ∧ v.symbol b row = some (x.wantedSymbol key)

theorem imports (k : Linked x b v) {key : Key} (d : x.plan.dynamic key = true) {site : Nat} (row : (x.tables.rowOf[key]?).isSome = true)
    (word : v.word b site = some (x.target key 0)) : Imports x b v key site := by
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp row
  exact ⟨i,hi,by simpa [Image.target,d,hi] using word,k.facts.symbols (key,i) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hi)⟩

/-- A direct call of a function that the loader finds, such as `__tls_get_addr`, leads to its PLT entry. -/
theorem call_entry (k : Linked x b v) {f : Image.Field} (o : Operand x v f .branch) (ends : f.reloc.addend = -4)
    (d : x.plan.dynamic (x.fieldKey f) = true) (history : List Call) :
    ∃ n, (x.fieldKey f,n) ∈ x.plan.calls.toList.zipIdx ∧
      reach (v.memory b l history) (l.bias+f.addr) = (l.bias+x.stub n) % 2^64 ∧
      Imports x b v (x.fieldKey f) (x.jumpSlot n) := by
  obtain ⟨lt,mem,known,eq⟩ := field_relocation o.mem
  obtain ⟨rule,known',serves⟩ := relocation_field k.planned lt mem (k.real o.mem)
  rw [known] at known'
  cases known'
  have listed := serves.2.call (by rw [o.rule]; rfl) d
  obtain ⟨n,hn,at_⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr listed)
  have pair : (x.fieldKey f,n) ∈ x.plan.calls.toList.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem hn]
    exact congrArg some at_
  refine ⟨n,pair,?_,?_⟩
  · have value : (f.value : Int) % 2^64 = ((x.stub n : Int)-(f.addr+4)) % 2^64 := by
      have branch : x.branch (x.fieldKey f) = x.stub n := by
        simp [Image.branch,(k.planned.callAt _ _).mpr pair,k.machine,Machine.stubCall]
      rw [value_exact k o.mem o.plain (by rw [o.rule]; simp [Rule.whole]),o.rule,ends]
      simp only [Rule.whole,Value.compute,Image.meaning,branch]
      omega
    have := operand_reach (l := l) k.usual k.facts k.read o (target := x.stub n) value history
    omega
  · obtain ⟨_,row,word⟩ := k.facts.jumps _ pair
    have near : x.plan.distant (x.fieldKey f) = false := by
      simp [Plan.distant,show x.plan.machine = .x86 from k.machine,Machine.distant]
    simp only [Image.bound,near,Bool.false_eq_true,ite_false] at word
    exact imports k d row word

/-- Such a call continues in the function that the loader has found, once that is bound. -/
theorem call_lands (k : Linked x b v) (ok : Bound x l.toChoice address) {f : Image.Field} (o : Operand x v f .branch)
    (ends : f.reloc.addend = -4) (d : x.plan.dynamic (x.fieldKey f) = true) (history : List Call)
    (ready : ∀ n, (x.fieldKey f,n) ∈ x.plan.calls.toList.zipIdx → View.Ready v l history (x.jumpSlot n))
    (small : ∀ n, (x.fieldKey f,n) ∈ x.plan.calls.toList.zipIdx → l.bias+x.jumpSlot n < 2^64 ∧ l.bias+x.stub n < 2^64) :
    Compare.Goes (v.memory b l history) (reach (v.memory b l history) (l.bias+f.addr)) (address (x.fieldKey f) % 2^64) := by
  obtain ⟨n,pair,eq,_⟩ := call_entry (l := l) k o ends d history
  rw [eq,Nat.mod_eq_of_lt (small n pair).2]
  exact call_goes k.facts k.read ok k.machine pair history (ready n pair) (small n pair).1

/-- A call or load through the GOT, as with `-fno-plt`, finds the address of its symbol there. -/
theorem indirect_loads (k : Linked x b v) (ok : Bound x l.toChoice address) {f : Image.Field} (a : Access x v f .address)
    (history : List Call) (ready : ∀ n, (Slot.address,x.fieldKey f,n) ∈ x.plan.slots → View.Ready v l history (x.word n))
    (small : ∀ n, (Slot.address,x.fieldKey f,n) ∈ x.plan.slots → l.bias+x.word n < 2^64) :
    peek 8 (v.memory b l history) (reach (v.memory b l history) (l.bias+f.addr)) = address (x.fieldKey f) % 2^64 := by
  obtain ⟨n,mem,eq⟩ := access_entry (l := l) k a history
  have mem : (Slot.address,x.fieldKey f,n) ∈ x.plan.slots := mem
  rw [eq,Nat.mod_eq_of_lt (small n mem)]
  exact slot_loaded k.usual k.facts k.read ok mem history (ready n mem)

/-- For a function that the loader finds, that word names the function and its version. -/
theorem indirect_imports (k : Linked x b v) {f : Image.Field} (a : Access x v f .address) (d : x.plan.dynamic (x.fieldKey f) = true)
    (plain : x.symbol (x.fieldKey f) = 0) (history : List Call) :
    ∃ n, (Slot.address,x.fieldKey f,n) ∈ x.plan.slots ∧
      reach (v.memory b l history) (l.bias+f.addr) = (l.bias+x.word n) % 2^64 ∧ Imports x b v (x.fieldKey f) (x.word n) := by
  obtain ⟨n,mem,eq⟩ := access_entry (l := l) k a history
  refine ⟨n,mem,eq,?_⟩
  rcases k.facts.slots _ (Array.mem_toList_iff.mpr mem) rfl with ⟨word,row⟩ | ⟨some_,_⟩
  · exact imports k d (row d) word
  · exact absurd plain some_

/-- A distance to a place in this file, as in `lea __dso_handle(%rip),%rdi`, gives the address of the place. -/
theorem place_reaches (k : Linked x b v) {f : Image.Field} (o : Operand x v f .relative) (history : List Call) :
    (reach (v.memory b l history) (l.bias+f.addr) : Int) = (l.bias+(x.symbol (x.fieldKey f)+f.reloc.addend+4)) % 2^64 := by
  refine operand_reach (l := l) k.usual k.facts k.read o ?_ history
  rw [value_exact k o.mem o.plain (by rw [o.rule]; simp [Rule.whole]),o.rule]
  simp only [Rule.whole,Value.compute,Image.meaning]
  congr 1
  omega

/-! ## Entries and code -/

private theorem any_two {α : Type} {R : α → α → Prop} {xs : List α} (h : xs.Pairwise R) {a c : α} (ha : a ∈ xs) (hc : c ∈ xs) :
    a = c ∨ R a c ∨ R c a := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
  have at_ := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with lt | same | lt
  · exact .inr (.inl (at_ i j hi hj lt))
  · subst same; exact .inl rfl
  · exact .inr (.inr (at_ j i hj hi lt))

/-- All accesses of one kind to one variable use one entry of the GOT. -/
theorem entry_shared (k : Linked x b v) {s : Slot} {key : Key} {n m : Nat} (one : (s,key,n) ∈ x.plan.slots)
    (two : (s,key,m) ∈ x.plan.slots) : n = m := by
  have tidy := k.planned.scanned.tidy.slots
  exact Option.some.inj (((tidy _ _ _).mpr one).symm.trans ((tidy _ _ _).mpr two))

/-- Different entries share no byte, even those for one variable in two ways. -/
theorem entries_apart (k : Linked x b v) {c d : Slot × Key × Nat} (hc : c ∈ x.plan.slots) (hd : d ∈ x.plan.slots) (ne : c ≠ d) :
    x.word c.2.2+8*c.1.words ≤ x.word d.2.2 ∨ x.word d.2.2+8*d.1.words ≤ x.word c.2.2 := by
  have eight : x.machine.slot = 8 := k.facts.machine ▸ View.slot_eight k.usual
  have := (any_two k.planned.scanned.tidy.apart (Array.mem_toList_iff.mpr hc) (Array.mem_toList_iff.mpr hd)).resolve_left ne
  simp only [Image.word,eight]
  omega

/-- The loader writes no byte for two relocations, so an ordinary one cannot change a word of a
thread-local entry. This includes functions that are bound late. -/
theorem relocations_apart (r : v.Read b) {d e : Entry} (hd : d ∈ v.entries) (he : e ∈ v.entries) (ne : d ≠ e) :
    d.site+v.written b d ≤ e.site ∨ e.site+v.written b e ≤ d.site := by
  have h : v.entries.Pairwise fun d e => d.site+v.written b d ≤ e.site ∨ e.site+v.written b e ≤ d.site :=
    List.pairwise_map.mp (List.pairwise_append.mp r.apart).1
  rcases any_two h hd he with same | h | h
  · exact absurd same ne
  · exact h
  · exact h.symm

/-- The rest of an instruction, and all code around it, comes from the input. -/
theorem code_kept (k : Linked x b v) {i : Nat} (hi : i < x.plan.atoms.size) (stored : (x.plan.atoms[i]!).data.zero = false)
    (fixed : (x.plan.atoms[i]!).data.writes = false) (whole : (x.plan.atoms[i]!).data.size = (x.plan.atoms[i]!).data.data.size)
    {from_ n : Nat} (inside : from_+n ≤ (x.plan.atoms[i]!).data.size)
    (out : ∀ j < n, ¬Relocated x.machine (x.plan.atoms[i]!).data.relocs.toList (from_+j)) (history : List Call) :
    read (v.memory b l history) (l.bias+x.layout.atoms[i]!+from_) n = read (bytes (x.plan.atoms[i]!).data.data) from_ n := by
  apply List.map_congr_left
  intro j hj
  have lt := List.mem_range.mp hj
  have here : from_+j < (x.plan.atoms[i]!).data.data.data.size := by
    have : (x.plan.atoms[i]!).data.data.data.size = (x.plan.atoms[i]!).data.data.size := rfl
    omega
  have byte := Array.getElem?_eq_getElem here
  rw [bytes_get byte,← section_loaded (l := l) k.usual k.facts k.read hi stored fixed (by omega) (out j lt) byte history]
  simp only [Nat.add_assoc]

/-! ## The initial image -/

/-- The module of this file has the image that the program headers name. -/
structure Imaged (b : ByteArray) (v : View) (t : Modules) (start : Nat) : Prop where
  file : t.own.file = b
  template : ∃ align, v.template = some (start,t.own.segment.filesz,t.own.segment.memsz,align)
  mapped : t.own.segment.filesz = 0 ∨ v.offset b start t.own.segment.filesz = some t.own.segment.offset

/-- The first value of a byte in the block of this file. -/
def Modules.initial (t : Modules) (off : Nat) : Nat :=
  if off < t.own.segment.filesz then bytes t.own.file (t.own.segment.offset+off) else 0

/-- An initialized variable starts with the bytes of its input section, at the place that its symbol names.
Its alignment holds as well, because the block has the alignment of the template. -/
theorem data_starts (k : Linked x b v) (im : Imaged b v t x.layout.template) {i : Nat} (hi : i < x.plan.atoms.size)
    (tls : (x.plan.atoms[i]!).data.tls = true) (stored : (x.plan.atoms[i]!).data.zero = false) {j : Nat}
    (lt : j < (x.plan.atoms[i]!).data.size) (out : ¬Relocated x.machine (x.plan.atoms[i]!).data.relocs.toList j)
    {y : UInt8} (input : (x.plan.atoms[i]!).data.data.data[j]? = some y) :
    x.layout.atoms[i]! % (x.plan.atoms[i]!).data.align = 0 ∧ x.layout.template ≤ x.layout.atoms[i]! ∧
      t.initial (x.layout.atoms[i]!-x.layout.template+j) = y.toNat := by
  obtain ⟨align,ht⟩ := im.template
  obtain ⟨_,places⟩ := k.facts.threadLocal i (List.mem_range.mpr hi) tls (by omega)
  have inside := places _ ht
  simp only [stored,Bool.false_eq_true,ite_false] at inside
  obtain ⟨p,at_,same⟩ := byte_exact k.facts hi stored (by omega) out
  refine ⟨(k.facts.access i (List.mem_range.mpr hi)).1,inside.1,?_⟩
  have offset := im.mapped.resolve_left (by omega)
  have part := Mapping.mapRange_subrange k.read.layout offset (x.layout.atoms[i]!-x.layout.template) (x.plan.atoms[i]!).data.size
    (by omega) (by omega)
  rw [show x.layout.template+(x.layout.atoms[i]!-x.layout.template) = x.layout.atoms[i]! by omega] at part
  have : p = t.own.segment.offset+(x.layout.atoms[i]!-x.layout.template) := Option.some.inj (at_.symm.trans part)
  rw [Modules.initial,ite_eq_left (by omega),im.file]
  apply bytes_get
  have fits := (Mapping.mapRange_sound at_).2
  rw [input,ByteArray.data_extract,Array.getElem?_extract] at same
  split at same
  · rw [← Nat.add_assoc,← this]; exact same
  · cases same

/-- Zero-filled thread-local storage starts as zero, whatever the file has after the template. -/
theorem zero_starts (k : Linked x b v) (im : Imaged b v t x.layout.template) {i : Nat} (hi : i < x.plan.atoms.size)
    (tls : (x.plan.atoms[i]!).data.tls = true) (zero : (x.plan.atoms[i]!).data.zero = true) {j : Nat}
    (lt : j < (x.plan.atoms[i]!).data.size) :
    x.layout.atoms[i]! % (x.plan.atoms[i]!).data.align = 0 ∧ x.layout.template ≤ x.layout.atoms[i]! ∧
      x.layout.atoms[i]!-x.layout.template+j < t.own.segment.memsz ∧ t.initial (x.layout.atoms[i]!-x.layout.template+j) = 0 := by
  obtain ⟨align,ht⟩ := im.template
  obtain ⟨_,places⟩ := k.facts.threadLocal i (List.mem_range.mpr hi) tls (by omega)
  have inside := places _ ht
  have copied := k.facts.copied i (List.mem_range.mpr hi)
  simp only [tls,zero,Bool.and_self,ite_true] at copied inside
  obtain ⟨tm,htm,low,high⟩ := copied
  rw [ht] at htm
  cases htm
  simp only at low high
  refine ⟨(k.facts.access i (List.mem_range.mpr hi)).1,inside.1,by omega,?_⟩
  rw [Modules.initial,ite_eq_right (by omega)]

/-- A thread-local symbol of the inputs stands for its place in its own section. -/
theorem symbol_place (k : Linked x b v) {key : Key} {i off : Nat} (hi : i < x.plan.atoms.size)
    (tls : (x.plan.atoms[i]!).data.tls = true) (some_ : (x.plan.atoms[i]!).data.size ≠ 0)
    (place : x.plan.place key = .inside (x.plan.atoms[i]!).file (x.plan.atoms[i]!).data.index off) :
    x.defined key = (x.layout.atoms[i]!+off) % 2^64 := by
  have located := (k.facts.threadLocal i (List.mem_range.mpr hi) tls some_).1
  have space : x.machine.space = 2^64 := by rw [k.machine]; rfl
  simp only [Image.defined,place,located,Option.getD_some,space]

/-- Other modules see an exported variable by its offset in the block. -/
theorem symbol_published (k : Linked x b v) {key : Key} {row : Nat} (listed : x.tables.rowOf[key]? = some row)
    (kind : x.plan.kind key = 6) {f n off : Nat} (place : x.plan.place key = .inside f n off) :
    ∃ s, v.symbol b row = some s ∧ s.defined = true ∧ s.value = x.defined key-x.layout.template ∧
      s.name = letters (splitVersion (x.plan.label key)).1 := by
  refine ⟨_,k.facts.symbols (key,row) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr listed),?_⟩
  simp [Image.wantedSymbol,Image.published,place,kind]

/-! ## Which definition a name finds -/

private theorem lookup_append (xs ys : List Module) (n : NameBytes) :
    lookup (xs ++ ys) n = (lookup xs n).orElse fun _ => lookup ys n := by
  simp [lookup,Tls.exports,List.find?_append]

private theorem lookup_own {m : Module} {d : DynSym} (once : (m.defs.map (·.name)).Nodup) (mem : d ∈ m.defs) (rest : List Module) :
    lookup (m::rest) d.name = some ⟨d.name,m.id,m.delta,d.value⟩ := by
  have single : ∀ ds : List DynSym, (ds.map (·.name)).Nodup → d ∈ ds →
      (ds.map fun s => (⟨s.name,m.id,m.delta,s.value⟩ : Binding)).find? (fun x => x.name == d.name) = some ⟨d.name,m.id,m.delta,d.value⟩ := by
    intro ds
    induction ds with
    | nil => intro _ h; cases h
    | cons e ds ih =>
      intro once mem
      obtain ⟨fresh,once⟩ := List.nodup_cons.mp once
      rw [List.map_cons,List.find?_cons]
      rcases List.mem_cons.mp mem with rfl | mem
      · simp
      · have : (e.name == d.name) = false := beq_eq_false_iff_ne.mpr fun eq => fresh (List.mem_map.mpr ⟨d,mem,eq.symm⟩)
        simp only [this]
        exact ih once mem
  simp only [lookup,Tls.exports,List.flatMap_cons,List.find?_append]
  rw [single m.defs once mem]
  rfl

/-- A public variable of this file is the one that its name finds, unless a module before this one defines the
name too. -/
theorem name_finds {earlier later : List Module} (order : t.scope = earlier ++ t.own::later)
    (once : (t.own.defs.map (·.name)).Nodup) {d : DynSym} (mem : d ∈ t.own.defs) :
    lookup t.scope d.name = (lookup earlier d.name).orElse fun _ => some ⟨d.name,t.own.id,t.own.delta,d.value⟩ := by
  rw [order,lookup_append,lookup_own once mem]

theorem own_home {earlier later : List Module} (order : t.scope = earlier ++ t.own::later)
    (once : (t.own.defs.map (·.name)).Nodup) {d : DynSym} (mem : d ∈ t.own.defs) (first : lookup earlier d.name = none)
    {row : Nat} {s : View.Symbol} (sym : v.symbol b row = some s) (name : s.name = d.name) :
    Home v b t (.named row 0) t.own (d.value % 2^64) := by
  refine ⟨s,d,sym,by simp [order],mem,name.symm,rfl,?_⟩
  rw [name,name_finds order once mem,first]
  rfl

/-- If a module before this one has the name, then its variable is used, also by the code of this file. -/
theorem preempted {earlier later : List Module} (order : t.scope = earlier ++ t.own::later)
    (other : t.own.id ∉ earlier.map (·.id)) {n : NameBytes} {w : Binding} (found : lookup earlier n = some w) :
    lookup t.scope n = some w ∧ w.id ≠ t.own.id := by
  obtain ⟨m,hm,_,_,_,id,_⟩ := (Tls.selected found).2.2
  refine ⟨by rw [order,lookup_append,found]; rfl,fun e => other ?_⟩
  rw [← e,← id]
  exact List.mem_map_of_mem hm

end SystemLink.Thread
