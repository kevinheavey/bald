import SystemLinkTls

/-! Thread-local accesses in our own files, on x86-64. The code of an input section reaches its GOT
entry, the entry asks for the right variable, and the call finds the function that the inputs name.
So every access reaches its variable in each thread. -/
namespace SystemLink.Thread
open Relr Relr.Elf Relr.Store Relr.Dynamic
open Relr.Dynamic.Runtime (Call)
open Relr.Dynamic.Tls (Module Block Binding lookup)

variable {x : Image} {b : ByteArray} {v : View} {l : View.Loader} {t : Modules} {address : Key → Nat}

/-! ## Fields of the inputs -/

private theorem forIn_yields {α β : Type} {xs : List α} {b : β} {f : α → β → Id (ForInStep β)} {g : β → α → β}
    (h : ∀ x b, f x b = pure (.yield (g b x))) : (forIn xs b f : Id β) = xs.foldl g b := by
  have : f = fun x b => pure (.yield (g b x)) := funext fun x => funext (h x)
  rw [this,List.forIn_pure_yield_eq_foldl]
  rfl

theorem fields_eq (x : Image) : x.fields.toList = (List.range x.plan.atoms.size).flatMap fun i =>
    (x.plan.atoms[i]!).data.relocs.toList.filterMap fun r => (x.machine.rule r.code).map (x.fieldOf i r) := by
  have inner : ∀ (i : Nat) (rs : List Reloc) (out : Array Image.Field),
      (rs.foldl (fun out r => match x.machine.rule r.code with
        | some rule => out.push (x.fieldOf i r rule)
        | none => out) out).toList = out.toList ++ rs.filterMap fun r => (x.machine.rule r.code).map (x.fieldOf i r) := by
    intro i rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      intro out
      rw [List.foldl_cons,ih]
      cases h : x.machine.rule r.code <;> simp [h]
  have outer : ∀ (is : List Nat) (out : Array Image.Field),
      (is.foldl (fun out i => (x.plan.atoms[i]!).data.relocs.toList.foldl (fun out r => match x.machine.rule r.code with
        | some rule => out.push (x.fieldOf i r rule)
        | none => out) out) out).toList = out.toList ++ is.flatMap fun i =>
          (x.plan.atoms[i]!).data.relocs.toList.filterMap fun r => (x.machine.rule r.code).map (x.fieldOf i r) := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih => intro out; rw [List.foldl_cons,ih,inner]; simp
  have same : x.fields = (forIn [:x.plan.atoms.size] #[] fun i out => (do
      let out ← forIn (x.plan.atoms[i]!).data.relocs out fun r out => match x.machine.rule r.code with
        | some rule => pure (ForInStep.yield (out.push (x.fieldOf i r rule)))
        | _ => pure (ForInStep.yield out)
      pure (ForInStep.yield out)) : Id (Array Image.Field)) := rfl
  rw [same,Std.Legacy.Range.forIn_eq_forIn_range']
  rw [List.range_eq_range',show [:x.plan.atoms.size].size = x.plan.atoms.size by simp [Std.Legacy.Range.size]]
  refine (congrArg Array.toList (forIn_yields fun i out => ?_)).trans ((outer (List.range' 0 x.plan.atoms.size) #[]).trans (List.nil_append _))
  rw [← Array.forIn_toList,forIn_yields (g := fun out r => match x.machine.rule r.code with
        | some rule => out.push (x.fieldOf i r rule)
        | none => out) fun r out => by cases x.machine.rule r.code <;> rfl]
  rfl

/-- Every relocation of an input is a field of the output, in the same order, unless it is only a note
about an instruction. -/
theorem relocation_field (planned : x.Planned) {i : Nat} (lt : i < x.plan.atoms.size) {r : Reloc}
    (mem : r ∈ (x.plan.atoms[i]!).data.relocs) (real : x.machine.marker r.code = false) :
    ∃ rule, x.machine.rule r.code = some rule ∧ x.fieldOf i r rule ∈ x.fields ∧ x.plan.Serves x.plan.atoms[i]! r rule := by
  obtain ⟨rule,known,serves⟩ := planned.scanned.serves x.plan.atoms[i]! (by rw [getElem!_pos _ i lt]; exact Array.getElem_mem lt) r mem real
  refine ⟨rule,known,?_,serves⟩
  rw [← Array.mem_toList_iff,fields_eq]
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,List.mem_filterMap.mpr ⟨r,Array.mem_toList_iff.mpr mem,by
    change (x.plan.machine.rule r.code).map _ = _
    rw [known]; rfl⟩⟩

theorem field_relocation {f : Image.Field} (mem : f ∈ x.fields) : f.atom < x.plan.atoms.size ∧
    f.reloc ∈ (x.plan.atoms[f.atom]!).data.relocs ∧ x.machine.rule f.reloc.code = some f.rule ∧ f = x.fieldOf f.atom f.reloc f.rule := by
  rw [← Array.mem_toList_iff,fields_eq] at mem
  obtain ⟨i,lt,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨rule,known,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨List.mem_range.mp lt,Array.mem_toList_iff.mp hr,known,rfl⟩

/-- A finished x86-64 file of this linker, as the loader sees it. -/
structure Linked (x : Image) (b : ByteArray) (v : View) : Prop where
  planned : x.Planned
  facts : Facts x b v
  read : v.Read b
  machine : x.machine = .x86

theorem Linked.usual (k : Linked x b v) : v.Usual := by
  rw [View.Usual,k.facts.machine,k.machine]
  rfl

theorem Linked.real (k : Linked x b v) {f : Image.Field} (mem : f ∈ x.fields) : x.machine.marker f.reloc.code = false := by
  have known := (field_relocation mem).2.2.1
  rw [k.machine] at known ⊢
  cases h : Machine.marker .x86 f.reloc.code with
  | false => rfl
  | true =>
    have : f.reloc.code = 35 := by simpa [Machine.marker,X86.marker] using h
    simp [this,Machine.rule,X86.rule] at known

/-- The linker's own check of a finished file establishes all of this. -/
theorem linked {p : Plan} (scanned : p.Scanned) (built : Image.build p = .ok x) (ok : x.emit = .ok b) (machine : x.machine = .x86) :
    ∃ v, View.read b x.machine x.startup = .ok v ∧ Linked x b v := by
  obtain ⟨v,read,facts⟩ := link_sound ok
  exact ⟨v,read,(Image.build_planned scanned built).1,facts,(View.read_sound read).1,machine⟩

/-- What a field holds, by the formula of its relocation. -/
theorem value_exact (k : Linked x b v) {f : Image.Field} (mem : f ∈ x.fields) (plain : f.reloc.base = none)
    (one : f.rule.value ≠ .difference ∧ ∀ s, f.rule.value ≠ .slotFrom s) :
    f.value % 2^64 = f.rule.value.compute (x.meaning (x.fieldKey f)) f.reloc.addend f.addr % 2^64 := by
  have eight : Machine.x86.word = 8 := rfl
  have place : Machine.x86.inPlace = false := rfl
  obtain ⟨_,_,_,eq⟩ := field_relocation mem
  generalize f.rule = rule at *
  rw [eq] at plain ⊢
  simp only [Image.fieldOf] at plain ⊢
  simp only [plain,Option.getD_none,k.machine,eight,place,Bool.false_and,Bool.false_eq_true,ite_false]
  rw [reduce_exact rule.fit _ 8]
  cases h : rule.value <;> first | rfl | exact absurd h one.1 | exact absurd h (one.2 _)

/-- The four-byte operand of an x86-64 instruction, relative to the next one. -/
structure Operand (x : Image) (v : View) (f : Image.Field) (value : Value) : Prop where
  mem : f ∈ x.fields
  rule : f.rule = .whole value 4 .signed
  plain : f.reloc.base = none
  /-- The loader does not write there, as in all code. -/
  still : (x.plan.atoms[f.atom]!).data.writes = true → v.sites[f.addr]? = none

/-- The address that the operand at `p` names, which ends its instruction. -/
def reach (m : File) (p : Nat) : Nat :=
  let d := peek 4 m p
  (p+4+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64

theorem file_peek (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {f : Image.Field} (mem : f ∈ x.fields)
    (some_ : f.rule.width ≠ 0) (still : (x.plan.atoms[f.atom]!).data.writes = true → v.sites[f.addr]? = none) (history : List Call) :
    ∃ p, v.offset b f.addr f.rule.width = some p ∧
      peek f.rule.width (v.memory b l history) (l.bias+f.addr) = number b p f.rule.width := by
  have mem := Array.mem_toList_iff.mpr mem
  obtain ⟨_,p,at_,_⟩ := h.fields f mem
  refine ⟨p,at_,?_⟩
  obtain ⟨lt,stored,low,high⟩ := h.inside f mem
  have away : ∀ w ∈ v.writes b, w.1+w.2 ≤ f.addr ∨ f.addr+f.rule.width ≤ w.1 := by
    cases w : (x.plan.atoms[f.atom]!).data.writes with
    | false =>
      have := h.constant (x.layout.atoms[f.atom]!,(x.plan.atoms[f.atom]!).data.size)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨f.atom,List.mem_range.mpr lt,by
          have : (x.plan.atoms[f.atom]!).data.size ≠ 0 := by omega
          simp [w,stored,this]⟩)))
      intro w hw
      have := this w hw
      simp only at this
      omega
    | true =>
      exact h.quiet (f.addr,f.rule.width) (List.mem_append_left _ (List.mem_filterMap.mpr ⟨f,mem,by simp [w,some_]⟩)) (still w)
  unfold peek number
  congr 1
  apply List.map_congr_left
  intro i hi
  exact View.memory_loads usual r.layout history _ _ p i at_ (List.mem_range.mp hi) fun w hw => by
    have := away w hw; have := List.mem_range.mp hi; omega

/-- The operand holds its ABI value while the program runs, so it leads to the address of the formula. -/
theorem operand_reach (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {f : Image.Field} {value : Value} (o : Operand x v f value)
    {target : Int} (means : (f.value : Int) % 2^64 = (target-(f.addr+4)) % 2^64) (history : List Call) :
    (reach (v.memory b l history) (l.bias+f.addr) : Int) = (l.bias+target) % 2^64 := by
  have width : f.rule.width = 4 := by rw [o.rule]; rfl
  obtain ⟨p,_,eq⟩ := file_peek (l := l) usual h r o.mem (by rw [width]; decide) o.still history
  obtain ⟨shows_,holds⟩ := field_loaded (l := l) usual h r o.mem (by rw [width]; decide) o.still history
  rw [width] at eq shows_
  have small := View.number_small b p 4
  rw [← eq] at small
  rw [o.rule] at shows_ holds
  have value := Rule.whole_shows (by simpa using small) shows_
  have bounds : -2^31 ≤ f.value ∧ f.value < 2^31 := by
    simp only [Rule.whole,Rule.holds,Bool.and_eq_true] at holds
    have := holds.1
    simp [CoreLink.Patch.Fit.within] at this
    omega
  unfold reach
  generalize peek 4 (v.memory b l history) (l.bias+f.addr) = d at *
  simp only
  split <;> omega

/-! ## The entry of an access -/

/-- An operand that leads to an entry of the GOT, as every compiler writes it. -/
structure Access (x : Image) (v : View) (f : Image.Field) (s : Slot) : Prop extends Operand x v f (.slotRelative s) where
  ends : f.reloc.addend = -4

/-- The address of the entry in the running program. -/
theorem access_entry (k : Linked x b v) {f : Image.Field} {s : Slot} (a : Access x v f s) (history : List Call) :
    ∃ n, (s,Plan.slotKey s (x.fieldKey f),n) ∈ x.plan.slots ∧
      reach (v.memory b l history) (l.bias+f.addr) = (l.bias+x.word n) % 2^64 := by
  obtain ⟨lt,mem,known,eq⟩ := field_relocation a.mem
  obtain ⟨rule,known',_,serves⟩ := relocation_field k.planned lt mem (k.real a.mem)
  rw [known] at known'
  cases known'
  obtain ⟨n,hn⟩ := serves.slot s (by rw [a.rule]; rfl)
  refine ⟨n,(k.planned.scanned.tidy.slots _ _ _).mp hn,?_⟩
  have value : (f.value : Int) % 2^64 = ((x.word n : Int)-(f.addr+4)) % 2^64 := by
    rw [value_exact k a.mem a.plain (by rw [a.rule]; simp [Rule.whole]),a.rule,a.ends]
    simp only [Rule.whole,Value.compute,Image.meaning]
    change x.plan.slotAt[(s,if (s == .module) = true then 0 else x.fieldKey f)]? = some n at hn
    rw [hn,Option.getD_some]
    omega
  have := operand_reach (l := l) k.usual k.facts k.read a.toOperand (target := x.word n) value history
  omega

/-! ## What the entry asks for -/

/-- The variable that a thread-local symbol of the inputs stands for. -/
def variable_ (x : Image) (k : Key) : Variable :=
  if x.plan.dynamic k then .named ((x.tables.rowOf[k]?).getD 0) 0 else .own (((x.symbol k : Int)-x.layout.template) % 2^64).toNat

/-- The modules of a running program fit this image. The variables of a program lie where the ABI
puts them next to the thread pointer. -/
structure Placed (x : Image) (v : View) (t : Modules) : Prop where
  program : t.program = !x.plan.shared
  delta : x.plan.shared = false → v.template.isSome = true → (t.own.delta : Int) = x.layout.thread-x.layout.template

theorem slot_quiet (k : Linked x b v) {key : Key} {s : Slot} {n i : Nat} (mem : (s,key,n) ∈ x.plan.slots)
    (word : s ≠ .address) (inside : i < (x.threadWords s key).length) (none_ : v.sites[x.word (n+i)]? = none) :
    ∀ s ∈ v.writes b, s.1+s.2 ≤ x.word (n+i) ∨ x.word (n+i)+8 ≤ s.1 := by
  have eight : x.machine.word = 8 := k.facts.machine ▸ View.written_eight k.usual
  apply k.facts.quiet (x.word (n+i),8) _ none_
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr mem,?_⟩)
  simp only [beq_iff_eq,word,ite_false,List.mem_map,List.mem_range]
  exact ⟨i,inside,by rw [eight]⟩

theorem word_next (k : Linked x b v) (n : Nat) : x.word (n+1) = x.word n+8 := by
  have eight : x.machine.slot = 8 := k.facts.machine ▸ View.slot_eight k.usual
  simp only [Image.word,eight]
  omega

def Way.slot : Way → Slot
  | .general => .general
  | .initial => .threadOffset
  | .descriptor => .descriptor

/-- Each thread-local entry of the GOT asks the loader for the variable that the inputs name, or has
its place already. -/
theorem slot_asks (k : Linked x b v) (placed : Placed x v t) {w : Way} {key : Key} {n : Nat} (mem : (w.slot,key,n) ∈ x.plan.slots)
    (own : x.plan.dynamic key = false → v.template.isSome = true) :
    Asks v b t.program t.own.delta w (x.word n) (variable_ x key) := by
  have space : x.machine.space = 2^64 := by rw [k.machine]; rfl
  have listed := Array.mem_toList_iff.mpr mem
  have nonzero : ∀ row, x.tables.rowOf[key]? = some row → row ≠ 0 := fun row h =>
    k.facts.numbered (key,row) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
  have block : v.template.isSome = true → x.layout.block = x.layout.template := by
    intro h
    obtain ⟨tm,htm⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨one,_,two,_⟩ := k.facts.thread tm htm
    rw [two,one,k.machine]; rfl
  unfold variable_
  cases d : x.plan.dynamic key with
  | true =>
    simp only [ite_true]
    cases w with
    | general =>
      obtain ⟨row,words⟩ := k.facts.threads _ listed (by simp [Way.slot]) (by simp [Way.slot])
      obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (row (by simp [Way.slot]) d)
      simp only [Way.slot,Image.threadWords,d,ite_true,hi,Option.getD_some,List.zipIdx_cons,List.zipIdx_nil,List.forall_mem_cons] at words
      rw [hi,Option.getD_some]
      exact ⟨nonzero i hi,words.1,by rw [← word_next k]; exact words.2.1⟩
    | initial =>
      obtain ⟨row,words⟩ := k.facts.threads _ listed (by simp [Way.slot]) (by simp [Way.slot])
      obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (row (by simp [Way.slot]) d)
      simp only [Way.slot,Image.threadWords,d,ite_true,hi,Option.getD_some,List.zipIdx_cons,List.zipIdx_nil,List.forall_mem_cons] at words
      rw [hi,Option.getD_some]
      exact ⟨nonzero i hi,words.1⟩
    | descriptor =>
      obtain ⟨row,site⟩ := k.facts.descriptors _ listed rfl
      obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (row d)
      simp only [Image.descriptor,d,ite_true,hi,Option.getD_some] at site
      rw [hi,Option.getD_some]
      exact ⟨nonzero i hi,_,site,by rw [k.facts.machine,k.machine]; rfl,rfl,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have own := own d
    cases w with
    | general =>
      obtain ⟨_,words⟩ := k.facts.threads _ listed (by simp [Way.slot]) (by simp [Way.slot])
      simp only [Way.slot,Image.threadWords,d,Bool.false_eq_true,ite_false,List.zipIdx_cons,List.zipIdx_nil,List.forall_mem_cons,
        block own,space] at words
      refine ⟨?_,by rw [← word_next k]; exact words.2.1⟩
      rw [show v.word b (x.word n) = _ from words.1]
      cases s : x.plan.shared <;> simp [Self,placed.program,s]
    | initial =>
      obtain ⟨_,words⟩ := k.facts.threads _ listed (by simp [Way.slot]) (by simp [Way.slot])
      simp only [Way.slot,Image.threadWords,d,Bool.false_eq_true,ite_false,List.zipIdx_cons,List.zipIdx_nil,List.forall_mem_cons,
        space] at words
      cases s : x.plan.shared with
      | true => exact .inl (by simpa [s] using words.1)
      | false =>
        have word := words.1
        simp only [s,Bool.false_eq_true,ite_false,Nat.add_zero] at word
        refine .inr ⟨by simp [placed.program,s],_,by rw [word]; rfl,?_⟩
        have := placed.delta s own
        omega
    | descriptor =>
      obtain ⟨_,site⟩ := k.facts.descriptors _ listed rfl
      simp only [Image.descriptor,d,Bool.false_eq_true,ite_false,space] at site
      exact ⟨_,site,by rw [k.facts.machine,k.machine]; rfl,rfl,rfl⟩

/-- The loader writes these words as a whole, or not at all. -/
theorem slot_still (k : Linked x b v) {w : Way} {key : Key} {n : Nat} (mem : (w.slot,key,n) ∈ x.plan.slots) :
    Quiet v b (x.word n) ∧ (w = .general → Quiet v b (x.word n+8)) := by
  cases w with
  | descriptor =>
    have site := (k.facts.descriptors _ (Array.mem_toList_iff.mpr mem) rfl).2
    simp only at site
    exact ⟨fun none_ => (by rw [none_] at site; cases site),fun h => (by cases h)⟩
  | initial => exact ⟨slot_quiet k (i := 0) mem (by simp [Way.slot]) (by simp [Way.slot,Image.threadWords]),fun h => (by cases h)⟩
  | general =>
    have size : (x.threadWords .general key).length = 2 := by cases d : x.plan.dynamic key <;> simp [Image.threadWords,d]
    refine ⟨slot_quiet k (i := 0) mem (by simp [Way.slot]) (by simp [Way.slot,size]),fun _ => ?_⟩
    rw [← word_next k]
    exact slot_quiet k (i := 1) mem (by simp [Way.slot]) (by simp [Way.slot,size])

/-- Every thread-local access that uses the GOT reaches its variable in every thread: the first
definition that the loader finds, or the one in this file. This holds after any calls, wherever the file is. -/
theorem access_reaches (k : Linked x b v) (placed : Placed x v t) (answers : t.Answers v b l) {f : Image.Field} {w : Way}
    (a : Access x v f w.slot) (own : x.plan.dynamic (x.fieldKey f) = false → v.template.isSome = true)
    {m : Module} {off : Nat} (home : Home v b t (variable_ x (x.fieldKey f)) m off)
    (sizes : m.segment.filesz ≤ m.segment.memsz) (inside : off < m.segment.memsz) (history : List Call)
    (small : ∀ n, (w.slot,x.fieldKey f,n) ∈ x.plan.slots → l.bias+x.word n < 2^64)
    {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks) (live : m.block tp ∈ blocks) :
    Reaches blocks tp m off
      (w.find (v.memory b l history) (reach (v.memory b l history) (l.bias+f.addr)) blocks tp t.resolver) := by
  obtain ⟨n,mem,eq⟩ := access_entry (l := l) k a history
  have same : Plan.slotKey w.slot (x.fieldKey f) = x.fieldKey f := by cases w <;> rfl
  rw [same] at mem
  rw [eq,Nat.mod_eq_of_lt (small n mem)]
  exact entry_reaches k.usual k.read answers (slot_asks k placed mem own) (slot_still k mem) home sizes inside valid live history

end SystemLink.Thread
