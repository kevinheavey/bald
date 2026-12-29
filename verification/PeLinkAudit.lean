import PeLinkWrite
import PeLinkImageRuntime
import PeLinkRead

/-! What a finished file has to be, given the inputs and the plan. The check
reads the file from its headers on, as Windows does, and sees nothing of the
writer's work but the bytes. -/
namespace PeLink
deriving instance DecidableEq for Comdat
deriving instance DecidableEq for Section
deriving instance DecidableEq for Export
end PeLink

namespace PeLink.Link
open CoreLink CoreLink.Patch Relr

/-- The section of the inputs that a piece names. -/
def sectionOf (r : Resolved) (p : Piece) : Option Section :=
  match r.files[p.1]? with
  | some (.object o) => o.sections[p.2]?
  | _ => none

def Plan.Field.span (f : Plan.Field) : Nat × Nat := (f.offset,f.width)

/-- `d` is the contents of a part after relocation: each field has its new
value and every other byte is that of the input. -/
structure Relocated (x : Plan) (p : Part) (d : ByteArray) : Prop where
  size : d.size = p.section_.data.size
  fields : ∃ fs, x.fields p = .ok fs ∧
    (wipe d (fs.map (·.span))).data = (wipe p.section_.data (fs.map (·.span))).data ∧
    (∀ f ∈ fs, f.offset+f.width ≤ d.size ∧ Elf.number d f.offset f.width = f.value) ∧
    (fs.map (·.span)).Pairwise Apart ∧ ∀ f ∈ fs, f.rebase.isSome = true → x.job.fixed = true ∨ f.width = x.job.target.width

/-- What a section of the image must allow, by the flags of an input section. -/
def allows (flags : Nat) (r : Region) : Bool :=
  r.read && (flags &&& 0x20000000 == 0 || r.execute) && (flags &&& 0x80000000 == 0 || r.write)

/-- The bytes from `p` up to `q` are zero. -/
def Zeros (b : ByteArray) (p q : Nat) : Prop := (b.extract p q).data.all (· == 0) = true

instance (b : ByteArray) (p q : Nat) : Decidable (Zeros b p q) := inferInstanceAs (Decidable (_ = true))

/-- The region at a part's address holds the part. -/
structure HeldIn (x : Plan) (b : ByteArray) (v : View) (p : Part) (r : Region) : Prop where
  region : (v.mapped b).region p.address p.section_.size = some r
  access : allows p.section_.flags r = true
  /-- The file stores all the contents that the input stores. -/
  stored : p.section_.data.size = 0 ∨ p.address-r.address+p.section_.data.size ≤ r.stored
  contents : Relocated x p (b.extract (r.offset+(p.address-r.address)) (r.offset+(p.address-r.address)+p.section_.data.size))
  /-- Whatever the file stores beyond that is zero. -/
  zeros : Zeros b (r.offset+(p.address-r.address)+p.section_.data.size) (r.offset+min (p.address-r.address+p.section_.size) r.stored)

/-- The slots that an input import table asks to be filled. -/
def SlotsFilled (b : ByteArray) (v : View) (p : Part) : Prop :=
  let w := v.machine.width
  ∀ i ∈ List.range (p.section_.size/w), (v.mapped b).number (p.address+w*i) w ≠ 0 → p.address+w*i ∈ v.slots false

instance (b : ByteArray) (v : View) (p : Part) : Decidable (SlotsFilled b v p) :=
  inferInstanceAs (Decidable (∀ i ∈ List.range _, _ → _))

/-- Whether the loader's view imports what a short record asks for, in the
slot that `__imp_` names. -/
def imports (x : Plan) (v : View) (r : Record) : Bool :=
  (x.index[(r.file,slotSection)]?).any fun a => v.imports.toList.any fun m =>
    m.library == r.source.library && m.delayed == x.job.delays r.source.library && m.slots.toList.contains (a,r.source.source)

/-- Two parts of one output section are in order of their names. -/
def Sorted (j : Job) (p q : Part) : Prop :=
  p.group < q.group ∨ p.group = q.group ∧ orderName j p.section_ ≤ orderName j q.section_

instance (j : Job) (p q : Part) : Decidable (Sorted j p q) := inferInstanceAs (Decidable (_ ∨ _))

/-- What the headers have to say. -/
structure Headed (x : Plan) (v : View) : Prop where
  machine : v.machine = x.job.target
  library : v.library = x.job.library
  base : v.base = x.job.base
  entry : v.entry = x.entry
  subsystem : some v.subsystem = x.job.subsystem
  protections : v.protections = x.job.protections
  fixed : v.fixed = x.job.fixed
  stack : v.stack = x.job.stack
  heap : v.heap = x.job.heap

instance (x : Plan) (v : View) : Decidable (Headed x v) :=
  decidable_of_iff (v.machine = x.job.target ∧ v.library = x.job.library ∧ v.base = x.job.base ∧ v.entry = x.entry ∧
      some v.subsystem = x.job.subsystem ∧ v.protections = x.job.protections ∧ v.fixed = x.job.fixed ∧
      v.stack = x.job.stack ∧ v.heap = x.job.heap)
    ⟨fun ⟨a,b,c,d,e,f,g,h,i⟩ => ⟨a,b,c,d,e,f,g,h,i⟩,fun ⟨a,b,c,d,e,f,g,h,i⟩ => ⟨a,b,c,d,e,f,g,h,i⟩⟩

/-- Every thread's copy of the template has the input at a good address. The
word that marks the end of the template comes after it. -/
def TlsHeld (v : View) (p : Part) : Prop :=
  isTls p.section_.name = true → p.section_.size ≠ 0 →
    v.tls.any fun t => decide (t.start ≤ p.address ∧ (p.stop ≤ t.stop ∨ p.address = t.stop) ∧ p.section_.align.getD 16 ≤ t.align) = true

instance (v : View) (p : Part) : Decidable (TlsHeld v p) := inferInstanceAs (Decidable (_ → _ → _))

/-- The export directory offers exactly what was asked for. -/
def Offers (x : Plan) (v : View) : Prop :=
  if x.job.exports.isEmpty then v.exportName = none else v.exportName = some x.job.title ∧ x.offers = .ok v.exports.toList

/-- The slots of imports, which the loader writes. -/
def Part.isSlots (p : Part) : Bool := p.section_.name.startsWith ".idata$5"

/-- Each function of an object that is in the image kept its exception row. No
relocation refers to a row, so nothing else would notice that one is gone. A
row starts with the address of its function. -/
def RowsKept (x : Plan) (f : Nat) (o : ObjectFile) (n : Nat) (s : Section) : Prop :=
  isRows x.job s.name = true → ∀ q ∈ s.fixups.toList, q.offset%x.job.target.unwindStride = 0 → ∀ t ∈ o.symbols[q.target]?,
    match t.location with
    | .inside m => (x.index[(f,m)]?).isSome → (x.index[(f,n)]?).isSome
    | _ => True

instance (x : Plan) (f : Nat) (o : ObjectFile) (n : Nat) (s : Section) : Decidable (RowsKept x f o n s) := by
  unfold RowsKept
  have (t : Symbol) : Decidable (match t.location with
      | .inside m => (x.index[(f,m)]?).isSome → (x.index[(f,n)]?).isSome
      | _ => True) := by split <;> infer_instance
  infer_instance

/-- The symbols of a finished file, as debuggers and backtraces read them. -/
def symbolsOf (b : ByteArray) : Result (List Plan.Row) := do
  let table := Elf.number b (signature b+12) 4
  if table = 0 then return []
  let h : Header := ⟨none,0,0,table,Elf.number b (signature b+16) 4,18⟩
  return ((← rowsFrom b h 0 (Array.mkEmpty h.rows)).map fun r => ⟨r.name,r.sect.toNat,r.value,r.type/16%16 == 2,r.storage⟩).toList

/-- The list that the runtime finds between two addresses. It is empty or
starts with the words 0, 0 and 1. -/
def correctionsIn (mem : Nat → Nat) (start stop : Nat) : Option (List Plan.Correction) :=
  let word := fun a => value (Store.read mem a 4)
  let row := fun i => (⟨word (start+12*i),word (start+12*i+4),word (start+12*i+8)/8⟩ : Plan.Correction)
  if start = stop then some [] else
  if word start ≠ 0 ∨ word (start+4) ≠ 0 ∨ word (start+8) ≠ 1 ∨ stop < start ∨ (stop-start)%12 ≠ 0 then none
  else some ((List.range ((stop-start)/12-1)).map fun i => row (i+1))

/-- What the runtime's list has to be. -/
structure Corrected (x : Plan) (b : ByteArray) (v : View) (start stop : Nat) (cs : List Plan.Correction) : Prop where
  planned : x.corrections = .ok cs
  /-- The list has these fields, in some order. -/
  listed : ∃ l, correctionsIn (v.mapped b).byte start stop = some l ∧
    (l.mergeSort fun a b => decide (a.field ≤ b.field)) = cs
  apart : Layout.separate 0 (cs.map fun c => (c.field,c.width)) = true
  /-- Neither the loader nor a correction changes the list. -/
  quiet : (∀ a ∈ v.startupWrites, Apart (a,v.machine.width) (start,stop-start)) ∧ ∀ c ∈ cs, Apart (c.field,c.width) (start,stop-start)
  /-- The loader fills each slot, and no correction changes one. -/
  filled : ∀ c ∈ cs, c.slot ∈ v.slots false
  slots : ∀ p ∈ x.parts.toList, p.isSlots = true → ∀ q ∈ p.section_.fixups.toList,
    x.resolved.isAutomatic p.piece.1 q.target = false

/-- The range of the runtime's list. Only MinGW links have one. -/
def Plan.list (x : Plan) : Nat × Nat :=
  let at_ := fun name => (x.named (x.job.target.decorate name)).getD 0
  (at_ "__RUNTIME_PSEUDO_RELOC_LIST__",at_ "__RUNTIME_PSEUDO_RELOC_LIST_END__")

/-- What a successful link means for its output. `PeLinkProofs` draws
conclusions about the running program. -/
structure Facts (x : Plan) (b : ByteArray) (v : View) (r : Runtime) : Prop where
  /-- The file is well formed, and `v` and `r` are what Windows finds in it. -/
  sound : Sound b v
  runtime : RuntimeFacts (v.memory b) r
  unwind : v.unwind = r.functions
  tls : v.tls = r.tls
  headed : Headed x v
  /-- Every section that belongs in the image has a place. -/
  kept : ∀ y ∈ livePieces x.job x.resolved, (x.index[y.1]?).isSome
  /-- A part is a section of the inputs, at the address that symbols and
  relocations use. -/
  own : ∀ p ∈ x.parts.toList, sectionOf x.resolved p.piece = some p.section_ ∧ x.index[p.piece]? = some p.address
  /-- The addresses that symbols and relocations use are those of parts. -/
  indexed : ∀ y a, x.index[y]? = some a → ∃ p ∈ x.parts.toList, p.piece = y ∧ p.address = a
  sized : ∀ p ∈ x.parts.toList, p.section_.data.size ≤ p.section_.size ∧ (p.section_.size = 0 → p.section_.fixups.size = 0)
  apart : Layout.separate 0 (x.parts.toList.map fun p => (p.address,p.section_.size)) = true
  aligned : ∀ p ∈ x.parts.toList, alignOf x.job p.section_ ∣ p.address
  held : ∀ p ∈ x.parts.toList, p.section_.size ≠ 0 → x.isTable p = false → ∃ r, HeldIn x b v p r
  names : x.names.toList.Nodup ∧ ∀ p ∈ x.parts.toList, x.names[p.group]? = some (outputName x.job p.section_.name)
  sorted : Ascending (Sorted x.job) x.parts.toList
  /-- Exactly the pointers of the inputs follow the image when it moves. -/
  rebased : if x.job.fixed then v.relocations.toList = [] else x.rebases = .ok v.relocations.toList
  /-- The exception directory has exactly the rows of the inputs. -/
  rows : x.rows = .ok v.unwind.toList
  guarded : ∀ f o, x.resolved.files[f]? = some (.object o) → ∀ n s, o.sections[n]? = some s → RowsKept x f o n s
  /-- Tables that are sorted have the relocated contents of the inputs. -/
  tables : ∀ p ∈ x.parts.toList, x.isTable p = true → ∃ d, x.contents p = .ok d ∧ Relocated x p d
  /-- Windows finds exactly the handlers that the inputs register, if the
  load configuration names any. -/
  handlers : ∃ hs, x.handlers = .ok hs ∧ (hs = [] ∨ ∀ c ∈ r.config, c.handlers = #[] ∨ c.handlers.toList = hs)
  slots : ∀ p ∈ x.parts.toList, p.isSlots = true → SlotsFilled b v p
  /-- Imports are written nowhere else. -/
  slotted : ∀ a ∈ v.slots false, ∃ p ∈ x.parts.toList, p.isSlots = true ∧ p.address ≤ a ∧ a+v.machine.width ≤ p.stop
  imported : ∀ i ∈ x.records.toList, imports x v i = true
  /-- Only the DLLs that the job asks for are loaded late. -/
  delayed : ∀ m ∈ v.imports.toList, m.delayed = true → x.job.delays m.library = true
  /-- The directory that the C runtime defines is the one that Windows uses. -/
  threads : v.directory 9 = x.threads
  /-- If no loaded file has the directory, the program can't use thread-local variables. -/
  template : x.threads ≠ (0,0) → ∀ p ∈ x.parts.toList, TlsHeld v p
  exports : Offers x v
  /-- The symbol table names the places that the inputs name. -/
  symbols : symbolsOf b = .ok x.rowsOfSymbols
  /-- The runtime corrects exactly the uses of data that is imported automatically. -/
  corrected : ∃ cs, Corrected x b v x.list.1 x.list.2 cs

/-- Check something for each element. -/
def every {P : α → Prop} (check : (a : α) → Result (PLift (P a))) : (l : List α) → Result (PLift (∀ a ∈ l, P a))
  | [] => .ok ⟨by simp⟩
  | a::l => do
    let one ← check a
    let rest ← every check l
    return ⟨by simpa using ⟨one.down,rest.down⟩⟩

private def relocated (x : Plan) (p : Part) (d : ByteArray) : Result (PLift (Relocated x p d)) := do
  let size ← rule (d.size = p.section_.data.size) "contents have the wrong size"
  match h : x.fields p with
  | .error e => throw e
  | .ok fs =>
    let copied ← rule ((wipe d (fs.map (·.span))).data = (wipe p.section_.data (fs.map (·.span))).data) "contents were changed"
    let values ← rule (∀ f ∈ fs, f.offset+f.width ≤ d.size ∧ Elf.number d f.offset f.width = f.value) "wrong relocated field"
    let far ← apart _ "relocated fields overlap"
    let wide ← rule _ "the loader cannot move an address this narrow"
    return ⟨size.down,fs,h,copied.down,values.down,far.down,wide.down⟩

private def heldIn (x : Plan) (b : ByteArray) (v : View) (p : Part) : Result (PLift (∃ r, HeldIn x b v p r)) :=
  match h : (v.mapped b).region p.address p.section_.size with
  | none => .error "outside every section"
  | some r => do
    let access ← rule (allows p.section_.flags r = true) "wrong memory protection"
    let stored ← rule _ "contents are not in the file"
    let contents ← relocated x p _
    let zeros ← rule _ "zeros were changed"
    return ⟨r,h,access.down,stored.down,contents.down,zeros.down⟩

private def tablePart (x : Plan) (p : Part) :
    Result (PLift (x.isTable p = true → ∃ d, x.contents p = .ok d ∧ Relocated x p d)) := do
  if u : x.isTable p = true then
    let some ⟨d,h⟩ := (match _h : x.contents p with
      | .ok d => some ⟨d,rfl⟩
      | .error _ => none : Option {d // x.contents p = .ok d}) | throw "bad table"
    let ok ← relocated x p d
    return ⟨fun _ => ⟨d,h,ok.down⟩⟩
  else return ⟨fun a => absurd a u⟩

private def corrected (x : Plan) (b : ByteArray) (v : View) (start stop : Nat) :
    Result (PLift (∃ cs, Corrected x b v start stop cs)) :=
  match h : x.corrections with
  | .error e => throw e
  | .ok cs => do
    let some ⟨l,hl⟩ := (match _h : correctionsIn (v.mapped b).byte start stop with
      | some l => some ⟨l,rfl⟩
      | none => none : Option {l // correctionsIn (v.mapped b).byte start stop = some l}) | throw "bad list of runtime corrections"
    let same ← rule ((l.mergeSort fun a b => decide (a.field ≤ b.field)) = cs) "the runtime corrects the wrong fields"
    let far ← rule (Layout.separate 0 (cs.map fun c => (c.field,c.width)) = true) "runtime corrections overlap"
    let quiet ← rule ((∀ a ∈ v.startupWrites, a+v.machine.width ≤ start ∨ start+(stop-start) ≤ a) ∧
      ∀ c ∈ cs, c.field+c.width ≤ start ∨ start+(stop-start) ≤ c.field) "the list of runtime corrections is changed"
    let known := Std.HashSet.ofList (v.slots false)
    let filled ← rule (∀ c ∈ cs, known.contains c.slot = true) "automatic import without a slot"
    let slots ← rule (∀ p ∈ x.parts.toList, p.isSlots = true → ∀ q ∈ p.section_.fixups.toList,
      x.resolved.isAutomatic p.piece.1 q.target = false) "an import table is imported"
    return ⟨cs,h,⟨l,hl,same.down⟩,far.down,quiet.down,
      fun c hc => by simpa [known] using filled.down c hc,slots.down⟩

private def named (x : Plan) (p : Part) (r : Result α) : Result α := label (x.describe p none) r

private def indexed (x : Plan) :
    Result (PLift (∀ y a, x.index[y]? = some a → ∃ p ∈ x.parts.toList, p.piece = y ∧ p.address = a)) := do
  let known := Std.HashSet.ofList (x.parts.toList.map fun p => (p.piece,p.address))
  let ok ← rule (∀ e ∈ x.index.toList, known.contains e = true) "an address belongs to no section"
  return ⟨fun y a h => by
    have := ok.down (y,a) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    simp only [known,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_map,Prod.mk.injEq] at this
    exact this⟩

/-- Check something for each element of an array, with its position. -/
private def everyAt {P : Nat → α → Prop} (check : (i : Nat) → (a : α) → Result (PLift (P i a))) (xs : Array α) :
    Result (PLift (∀ i a, xs[i]? = some a → P i a)) := do
  let ok ← every (P := fun y : α × Nat => P y.2 y.1) (fun y => check y.2 y.1) xs.zipIdx.toList
  return ⟨fun i a h => ok.down (a,i) (Array.mem_toList_iff.mpr (Array.mem_zipIdx_iff_getElem?.mpr h))⟩

private def guarded (x : Plan) :
    Result (PLift (∀ f o, x.resolved.files[f]? = some (.object o) → ∀ n s, o.sections[n]? = some s → RowsKept x f o n s)) := do
  let ok ← everyAt (P := fun f l => ∀ o, l = .object o → ∀ n s, o.sections[n]? = some s → RowsKept x f o n s)
    (fun f l => match l with
      | .import _ => .ok ⟨fun _ e => by cases e⟩
      | .object o => do
        let one ← everyAt (fun n s => rule (RowsKept x f o n s) s!"{o.path}: a function lost its exception row") o.sections
        return ⟨fun _ e => by cases e; exact one.down⟩) x.resolved.files
  return ⟨fun f o h => ok.down f _ h o rfl⟩

/-- Read the finished file back and check it. -/
def audit (x : Plan) (b : ByteArray) : Result {y : View × Runtime // Facts x b y.1 y.2} := do
  let ⟨(v,r),sound,runtime,unwind,tls⟩ ← examine b
  let headed ← rule (Headed x v) "the headers do not say what was asked for"
  let kept ← rule (∀ y ∈ livePieces x.job x.resolved, (x.index[y.1]?).isSome) "a section was left out"
  let own ← every (fun p => named x p (rule (sectionOf x.resolved p.piece = some p.section_ ∧ x.index[p.piece]? = some p.address)
    "wrong contents or address")) x.parts.toList
  let indexed ← indexed x
  let sized ← rule (∀ p ∈ x.parts.toList, p.section_.data.size ≤ p.section_.size ∧
    (p.section_.size = 0 → p.section_.fixups.size = 0)) "a section is shorter than its contents"
  let apart ← rule (Layout.separate 0 (x.parts.toList.map fun p => (p.address,p.section_.size)) = true) "sections overlap"
  let aligned ← every (fun p => named x p (rule (alignOf x.job p.section_ ∣ p.address) "misaligned"))
    x.parts.toList
  let held ← every (fun p => if h : p.section_.size ≠ 0 ∧ x.isTable p = false then do
      let ok ← named x p (heldIn x b v p)
      return ⟨fun _ _ => ok.down⟩
    else .ok ⟨fun a c => absurd ⟨a,c⟩ h⟩) x.parts.toList
  let names ← rule (x.names.toList.Nodup ∧ ∀ p ∈ x.parts.toList, x.names[p.group]? = some (outputName x.job p.section_.name))
    "output sections are mixed up"
  let sorted ← rule (Ascending (Sorted x.job) x.parts.toList) "sections are out of order"
  let rebased ← rule (if x.job.fixed then v.relocations.toList = [] else x.rebases.toOption = some v.relocations.toList)
    "wrong base relocations"
  let tables ← every (fun p => named x p (tablePart x p)) x.parts.toList
  let all ← rule (x.rows.toOption = some v.unwind.toList) "wrong exception directory"
  let guarded ← guarded x
  let hs ← x.handlers
  let handlers ← rule (x.handlers.toOption = some hs ∧ (hs = [] ∨ ∀ c ∈ r.config, c.handlers = #[] ∨ c.handlers.toList = hs))
    "wrong list of exception handlers"
  let slots ← rule (∀ p ∈ x.parts.toList, p.isSlots = true → SlotsFilled b v p)
    "the loader misses an import"
  let filled := x.parts.toList.filter (·.isSlots)
  let slotted ← rule (∀ a ∈ v.slots false, filled.any (fun p => decide (p.address ≤ a ∧ a+v.machine.width ≤ p.stop)) = true)
    "an import is written outside the import tables"
  let imported ← rule (∀ i ∈ x.records.toList, imports x v i = true) "an import has the wrong slot"
  let delayed ← rule (∀ m ∈ v.imports.toList, m.delayed = true → x.job.delays m.library = true) "a DLL is loaded late"
  let threads ← rule (v.directory 9 = x.threads) "wrong thread-local directory"
  let template ← every (fun p => named x p (rule (x.threads ≠ (0,0) → TlsHeld v p) "outside the thread-local template")) x.parts.toList
  let exported ← rule (if x.job.exports.isEmpty then v.exportName = none else
    v.exportName = some x.job.title ∧ x.offers.toOption = some v.exports.toList) "wrong export directory"
  let symbols ← rule ((symbolsOf b).toOption = some x.rowsOfSymbols) "wrong symbol table"
  let corrected ← corrected x b v x.list.1 x.list.2
  have exact {α : Type} {y : Result α} {a : α} (h : y.toOption = some a) : y = .ok a := by
    cases y <;> simp_all [Except.toOption]
  return ⟨(v,r),sound,runtime,unwind,tls,headed.down,kept.down,own.down,indexed.down,sized.down,apart.down,aligned.down,held.down,names.down,
    sorted.down,by
      have h := rebased.down
      split at h
      · rename_i f; simp only [f,ite_true]; exact h
      · rename_i f; simp only [f]; exact exact h,
    exact all.down,guarded.down,tables.down,⟨hs,exact handlers.down.1,handlers.down.2⟩,slots.down,fun a h => by
      obtain ⟨p,hp,le⟩ := List.any_eq_true.mp (slotted.down a h)
      exact ⟨p,(List.mem_filter.mp hp).1,(List.mem_filter.mp hp).2,of_decide_eq_true le⟩,imported.down,delayed.down,threads.down,(fun h p mem => template.down p mem h),by
      have h := exported.down
      unfold Offers
      split at h
      · rename_i f; simp only [f,ite_true]; exact h
      · rename_i f; simp only [f]; exact ⟨h.1,exact h.2⟩,exact symbols.down,corrected.down⟩

/-- Only bytes that pass the audit leave the linker. -/
def Plan.emit (x : Plan) : Result {y : ByteArray × View × Runtime // Facts x y.1 y.2.1 y.2.2} := do
  let b ← x.write
  let ⟨y,h⟩ ← label "internal error" (audit x b)
  return ⟨(b,y),h⟩

end PeLink.Link
