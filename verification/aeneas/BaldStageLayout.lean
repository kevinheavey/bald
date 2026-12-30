import BaldStageNames

/-! Stages 83 to 85: where the selected parts go. Before addresses are
known, the place of a part is an output section and an offset in it. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open Tls.Audit (Template)
variable {σ : Type} [Foreign σ]

/-! ## The choices that a linker makes -/

/-- How Bald's layout uses the freedom that the reference leaves. -/
structure Plan where
  /-- Zero-filled parts that the file stores. -/
  stored : List Nat
  /-- Parts that get the permissions of others with the same name. -/
  joined : List Nat
  /-- Entries of divided sections. -/
  entries : List Entities.Entry
  /-- Entries whose bytes another entry supplies. -/
  aliases : List Sharing.Alias
  /-- The output section and offset of each part. -/
  place : Nat → Nat × Nat

/-- The file stores zeros only next to other data, so in an output section
that takes inputs of any type. -/
def Mixes (t : Target) (stored : List Nat) : Prop :=
  ∀ p ∈ t.job.parts, p.block.id ∈ stored → p.zeroFill = true → Named.mixed p.name = true

def Plan.cut (g : Plan) (t : Target) : LinkObjects.Job := Frames.Audit.cut (Named.store t.job g.stored) g.entries

/-- The thread-local parts. -/
def Plan.tls (g : Plan) (t : Target) : List Part :=
  match t.runtime with
  | none => []
  | some x => Frames.Audit.moved x g.stored g.entries

/-- The code and data of the image once the thread pointer is known. -/
def Plan.code (g : Plan) (t : Target) (block : Template) : LinkObjects.Job :=
  match t.runtime with
  | none => g.cut t
  | some _ => Frames.Audit.adjusted (g.cut t) block

/-- The program with its thread-local parts, whose fields apply too. -/
def Plan.whole (g : Plan) (t : Target) (block : Template) : LinkObjects.Job :=
  match t.runtime with
  | none => g.cut t
  | some _ => Tls.Audit.withParts (g.cut t) ((g.cut t).parts ++ g.tls t) block

def Plan.parts (g : Plan) (t : Target) : List Part := (g.cut t).parts ++ g.tls t

/-- The part is an entry of a divided section. -/
def Plan.divided (g : Plan) (id : Nat) : Prop := ∃ e ∈ g.entries, e.id = id

/-- Bald's tables give this place to a part. -/
inductive Spot (s : Sections) (m : Match) (b : Binding σ) (i : Input) (es : List Entities.Entry) :
    Nat → Nat × Nat → Prop
  | whole {file sec p o} : file < m.slots.length → s.placements file sec = some p →
      p.out_sec.output_section = .ok (some o) → Spot s m b i es (m.section file sec) (o.val,p.offset.val)
  /-- Merged sections have a table with the place of each entry. -/
  | entry {e file sec p n fr f} : e ∈ es → file < m.slots.length → e.owner = m.section file sec →
      s.placements file sec = some p → p.checked_merge_map = .ok (some n) → s.merges[n.val]? = some fr →
      f ∈ fr.entries → f.in_off.val ≤ e.span.start → e.span.stop ≤ f.in_off.val + f.len.val →
      Spot s m b i es e.id (fr.output.val,f.out_off.val + (e.span.start - f.in_off.val))
  | common {n off k v spelt t} : (n,k,off) ∈ s.commons → b.globals[n.val]? = some v →
      bald_resolve_types.Global.impl.name v = .ok spelt → oracle i (key (spelt.val.map (·.val))) = some t →
      Spot s m b i es t.sectionId (k,off)
  /-- The note is the only section of its object. -/
  | note {n k} : m.note = some n → s.note = some k → Spot s m b i es (1 + LinkIndex.stride * n) (k,0)

/-- The permissions of an output section, as in a program header. -/
def access (flags : Nat) : Nat := 4 + (if flags &&& 4 == 4 then 1 else 0) + (if flags &&& 1 == 1 then 2 else 0)

/-- The output section takes memory, and is thread-local if the part is. -/
def Lodges (o : bald_layout_merge_types.OutputSection) (p : Part) : Prop := o.flags.val.testBit 1 = true ∧ isTls o.flags.val = isTls p.flags

/-- The part fits in its output section. -/
structure Fits (s : Sections) (g : Plan) (all : List Part) (p : Part) : Prop where
  inside : ∃ o, s.outputs[(g.place p.block.id).1]? = some o ∧ (g.place p.block.id).2 + p.size ≤ o.size.val ∧
    (g.place p.block.id).2 % max 1 p.alignment = 0 ∧ max 1 p.alignment ∣ max 1 o.align.val ∧
    (0 < p.size → partPermissions (Named.joined all g.joined p) = access o.flags.val ∧
      (p.zeroFill = true ↔ o.sh_type.val = 8))
  /-- Even an empty part makes its output section take memory, and Bald refuses to mix thread-local data with other data. -/
  memory : ∀ o, s.outputs[(g.place p.block.id).1]? = some o → Lodges o p

/-- The bytes do not overlap. -/
def Clear (x : Nat × Nat) (n : Nat) (y : Nat × Nat) (k : Nat) : Prop :=
  x.1 = y.1 → x.2 + n ≤ y.2 ∨ y.2 + k ≤ x.2

/-- One part lies before the other in an output section. -/
def Ahead (g : Plan) (p q : Part) : Prop :=
  (g.place p.block.id).1 = (g.place q.block.id).1 ∧ (g.place p.block.id).2 + p.size ≤ (g.place q.block.id).2

/-- Nothing lies between the two. -/
def Next (g : Plan) (ps : List Part) (p q : Part) : Prop :=
  Ahead g p q ∧ ∀ r ∈ ps, 0 < r.size → ¬(Ahead g p r ∧ Ahead g r q)

/-! ## Stage 83: output sections and input order -/

/-- Stage 83. Every part that is not an entry has room of its own, and
the parts whose order matters are in order. -/
structure Arranged (d : Demand) (sizes : List Nat) (s : Sections) (m : Match) (b : Binding σ) (t : Target)
    (g : Plan) : Prop where
  spots : ∀ p ∈ g.parts t, ¬g.divided p.block.id → Spot s m b t.job.source.input g.entries p.block.id (g.place p.block.id)
  fits : ∀ p ∈ g.parts t, ¬g.divided p.block.id → Fits s g (g.cut t).parts p
  apart : ∀ p ∈ (g.cut t).parts, ∀ q ∈ (g.cut t).parts, p.block.id ≠ q.block.id →
    ¬g.divided p.block.id → ¬g.divided q.block.id →
      Clear (g.place p.block.id) p.size (g.place q.block.id) q.size
  /-- Merged entries have ranges of their own. -/
  pools : ∀ p ∈ (g.cut t).parts, ¬g.divided p.block.id → ∀ k, ∀ r ∈ s.pools k,
    Clear (g.place p.block.id) p.size (k,r.1) r.2
  /-- Output sections with rewritten contents hold no other part. -/
  generated : ∀ p ∈ g.parts t, 0 < p.size →
    (g.place p.block.id).1 ∉ s.frames ∧ (g.place p.block.id).1 ∉ s.metadata ∧
      (s.note = some (g.place p.block.id).1 → ∃ n, m.note = some n ∧ p.block.id = 1 + LinkIndex.stride * n)
  notes : ∀ k ∈ s.frames, s.note ≠ some k ∧ k ∉ s.metadata
  /-- Rewritten unwind records need this much room. -/
  rooms : List.Forall₂ (fun k n => ∃ o, s.outputs[k]? = some o ∧ o.size.val = n) s.frames sizes
  threads : ∀ p ∈ g.tls t, isTls p.flags = true
  /-- Thread-local parts go to thread-local output sections, apart from each other. -/
  lanes : (∀ p ∈ g.tls t, 0 < p.size → ∀ o, s.outputs[(g.place p.block.id).1]? = some o → isTls o.flags.val = true) ∧
    (g.tls t).Pairwise fun p q => 0 < p.size → 0 < q.size → Clear (g.place p.block.id) p.size (g.place q.block.id) q.size
  /-- Constructors run in order of priority, then of the input. -/
  arrays : (∀ p ∈ (g.cut t).parts, Order.numbered p.name = true) → ∀ p ∈ (g.cut t).parts, (LinkArrays.family p.name).isSome →
    ∀ q ∈ (g.cut t).parts, LinkArrays.family q.name = LinkArrays.family p.name → Order.first d.named p q →
      p.size = 0 ∨ q.size = 0 ∨ Ahead g p q
  /-- The pieces of .init and .fini follow each other. -/
  routines : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, ∃ qs : List Part,
    qs.Perm (((g.cut t).parts.filter fun p => startup p.name p.flags && p.name == n).filter (0 < ·.size)) ∧
    qs.Pairwise (fun p q => ¬Order.before d.named q p) ∧ ∀ x ∈ qs.zip qs.tail, Next g (g.cut t).parts x.1 x.2

/-! ## Stage 84: merged strings and constants -/

/-- Bald reads the place of this part from a table. -/
def HasTable (s : Sections) (m : Match) (id : Nat) (fr : Fragments) : Prop :=
  ∃ file sec p n, file < m.slots.length ∧ id = m.section file sec ∧ s.placements file sec = some p ∧
    p.checked_merge_map = .ok (some n) ∧ s.merges[n.val]? = some fr

/-- A field uses an address before or behind a merged section. No string is there, so no plan with
divided sections can say what it means. The reference and GNU ld link this, and Bald and LLD refuse it. -/
def Strays (s : Sections) (m : Match) (t : Target) : Prop :=
  ∃ q ∈ t.job.parts ++ t.tls, ∃ a ∈ q.block.sites, ∃ d, a.key.bind (oracle t.job.source.input) = some d ∧ a.kind.isSize = false ∧
    ∃ p ∈ t.job.parts, p.block.id = d.sectionId ∧ (∃ fr, HasTable s m p.block.id fr) ∧ ¬∃ n ≤ p.size, Entities.offset a d = some n

/-- The same byte at the same place. -/
def SameByte (g : Plan) (ps : List Part) (a c : Site) : Prop :=
  a = c ∨ ((∃ p ∈ ps, 0 < p.size ∧ p.block.id = a.owner) ∧ (∃ q ∈ ps, 0 < q.size ∧ q.block.id = c.owner) ∧
    a.kind = .literal ∧ c.kind = .literal ∧ a.key = none ∧ c.key = none ∧ a.addend = c.addend ∧
    (g.place a.owner).1 = (g.place c.owner).1 ∧ (g.place a.owner).2 + a.offset = (g.place c.owner).2 + c.offset)

/-- Stage 84. Bald divides the sections that it merges, and each entry
finds its bytes in a range for merged entries. Entries can share bytes
only as the reference allows. -/
structure Merged (s : Sections) (m : Match) (b : Binding σ) (t : Target) (g : Plan) : Prop where
  divides : g.entries = [] ∨ Entities.Divides (Named.store t.job g.stored) g.entries
  /-- The sections with a table are the divided ones. -/
  tabled : ∀ file sec p n, file < m.slots.length → s.placements file sec = some p → p.checked_merge_map = .ok (some n) →
    ∀ q ∈ g.parts t, q.block.id = m.section file sec → g.divided q.block.id
  /-- No new entry has the number of the note for a build ID. -/
  fresh : ∀ e ∈ g.entries, ∀ n, m.note = some n → e.serial ≠ 1 + LinkIndex.stride * n
  follows : ∀ x, t.runtime = some x → g.entries = [] ∨ Frames.Audit.Follows x (Named.store x.job g.stored) g.entries
  spots : ∀ p ∈ g.parts t, g.divided p.block.id → Spot s m b t.job.source.input g.entries p.block.id (g.place p.block.id)
  fits : ∀ p ∈ g.parts t, g.divided p.block.id → Fits s g (g.cut t).parts p
  pooled : ∀ p ∈ (g.cut t).parts, g.divided p.block.id →
    ∃ r ∈ s.pools (g.place p.block.id).1, r.1 ≤ (g.place p.block.id).2 ∧ (g.place p.block.id).2 + p.size ≤ r.1 + r.2
  /-- Offsets stand for addresses here. Both programs compare only
  differences of addresses and remainders below the alignment. -/
  apart : ∀ j, (j = g.cut t ∨ ∃ block, j = g.code t block) → ∀ p ∈ j.parts, ∀ q ∈ j.parts, p.block.id ≠ q.block.id →
    g.divided p.block.id → g.divided q.block.id →
      Clear (g.place p.block.id) p.size (g.place q.block.id) q.size ∨
      ((g.place p.block.id).1 = (g.place q.block.id).1 ∧
        Sharing.sharedAt (p,⟨p.block.id,(g.place p.block.id).2,(g.place p.block.id).2⟩)
          (q,⟨q.block.id,(g.place q.block.id).2,(g.place q.block.id).2⟩) = true)
  /-- Only a part that is left out shares its bytes. -/
  hosts : ∀ p ∈ (g.cut t).parts, ∀ q ∈ (g.cut t).parts, p.block.id ≠ q.block.id →
    g.divided p.block.id → g.divided q.block.id → (∀ x ∈ g.aliases, x.part.block.id ≠ p.block.id) →
      (∀ x ∈ g.aliases, x.part.block.id ≠ q.block.id) → Clear (g.place p.block.id) p.size (g.place q.block.id) q.size
  /-- A part that is left out has a copy of every byte. -/
  copies : ∀ block, ∀ a ∈ sites (g.code t block).source (oracle (g.code t block).source.input),
    ∃ c ∈ sites (Sharing.physical (g.code t block) g.aliases).source (oracle (g.code t block).source.input),
      SameByte g (g.cut t).parts a c
  distinct : ((g.parts t).map (·.block.id) ++ (g.cut t).absoluteIds).Nodup
  /-- Dividing a section keeps the target of each field. -/
  covered : ∀ block, ∀ j ∈ [g.code t block,g.whole t block],
    covers j.source (blank (g.cut t) (g.parts t)) (oracle j.source.input) = true

/-! ## Stage 85: addresses -/

/-- The address and file offset of a part. -/
def Plan.base (g : Plan) (a : Addresses) (p : Part) : Base :=
  match a.outputs[(g.place p.block.id).1]? with
  | some o => ⟨p.block.id,o.addr.val + (g.place p.block.id).2,coordinate p (o.offset.val + (g.place p.block.id).2)⟩
  | none => ⟨p.block.id,0,0⟩

def Plan.layout (g : Plan) (a : Addresses) (t : Target) : Layout :=
  (g.parts t).map (g.base a) ++ (g.cut t).absoluteBases

/-- The alignment that the program header of a segment states. An ordinary program is not moved, so
its loader ignores all but the page. A segment without bytes in the file that does not start on a
wider boundary asks for the page only. -/
def Addresses.step (a : Addresses) (s : bald_layout_placement.Segment) : Nat :=
  if a.page = 1 then max 1 s.align.val else
    if s.filesz.val = 0 ∧ ¬max a.page s.align.val ∣ s.vaddr.val then a.page else max a.page s.align.val

/-- The file offset that the program header of a segment states. A segment
without bytes in the file can share a page with the bytes of an earlier one. The loader
maps the same page of the file for both, whatever alignment a section asks for. Otherwise it has the lowest offset
that fits its address. -/
def Addresses.start (a : Addresses) (s : bald_layout_placement.Segment) : Nat :=
  if s.filesz.val ≠ 0 then s.offset.val else
    match (a.segments.filter fun t => decide (t.filesz.val ≠ 0 ∧ t.vaddr.val < s.vaddr.val ∧
        s.vaddr.val / a.page * a.page < t.vaddr.val + t.filesz.val)).getLast? with
    | some t => t.offset.val + (s.vaddr.val - t.vaddr.val)
    | none => s.vaddr.val % a.step s

/-- The program header of a segment. -/
def Addresses.program (a : Addresses) (s : bald_layout_placement.Segment) : LinkReference.Program :=
  ⟨⟨1,a.start s,s.vaddr.val,s.filesz.val,s.memsz.val⟩,s.flags.val,a.step s,s.paddr.val⟩

/-- The PT_LOAD headers of the file. -/
def Addresses.loads (a : Addresses) : List LinkReference.Program := a.segments.map a.program

/-- The initial thread-local block. -/
def Addresses.block (a : Addresses) : Template :=
  a.tls.map fun s => ⟨s.vaddr.val,s.paddr.val,s.offset.val,s.filesz.val,s.memsz.val,s.align.val⟩

/-- A byte of the file that belongs to this output section. -/
def Zone (a : Addresses) (k i : Nat) : Prop :=
  ∃ o, a.outputs[k]? = some o ∧ o.sh_type.val ≠ 8 ∧ o.flags.val &&& 2 ≠ 0 ∧
    o.offset.val ≤ i ∧ i < o.offset.val + o.size.val

/-- The segment loads the whole output section. -/
structure Carries (o : bald_layout_merge_types.OutputSection) (h : LinkReference.Program) : Prop where
  flags : h.flags = access o.flags.val
  start : h.segment.vaddr ≤ o.addr.val
  stored : o.sh_type.val ≠ 8 → o.addr.val + o.size.val ≤ h.segment.vaddr + h.segment.filesz ∧
    o.offset.val = h.segment.offset + (o.addr.val - h.segment.vaddr)
  zero : o.sh_type.val = 8 → h.segment.vaddr + h.segment.filesz ≤ o.addr.val ∧
    o.addr.val + o.size.val ≤ h.segment.vaddr + h.segment.memsz ∧
    (h.flags = 6 ∨ h.segment.filesz = 0 ∨ up (h.segment.vaddr + h.segment.filesz) ≤ o.addr.val)

/-- A segment that a loader accepts. -/
structure Sound (h : LinkReference.Program) : Prop where
  room : h.segment.filesz ≤ h.segment.memsz
  low : h.segment.vaddr + h.segment.memsz < 2^47
  page : h.segment.offset % page = h.segment.vaddr % page
  flags : h.flags = 4 ∨ h.flags = 5 ∨ h.flags = 6
  power : h.align &&& (h.align-1) = 0
  align : h.segment.offset % max 1 h.align = h.segment.vaddr % max 1 h.align
  /-- Only a script can choose another load address. -/
  physical : h.physical = h.segment.vaddr

/-- The address of a definition. In a divided section it lies in the
entry that contains it, or at the end of the last one. -/
def Plan.address (g : Plan) (l : Layout) (t : Defn) : Option Nat :=
  if Entities.divided g.entries t.sectionId then
    ((Entities.find g.entries t.sectionId t.value).or
      (g.entries.find? fun e => e.owner == t.sectionId && e.span.stop == t.value)).map fun e =>
        (atId l e.id).address + (t.value - e.span.start)
  else if l.any (·.id == t.sectionId) then some (target l t) else none

/-- A field of the image uses this name. The reference gives other names a
value that need not mean anything. -/
def Target.Uses (t : Target) (n : List Nat) : Prop :=
  ∃ p ∈ t.job.parts ++ t.tls, ∃ x ∈ p.block.sites, x.key = some (key n)

/-- The program headers of a finished file. -/
structure Table (a : Addresses) (b : ByteArray) : Prop where
  loaded : (loads b).filter (·.segment.kind == 1) = a.loads
  tls : Tls.Audit.headerRows b = a.block.toList.map (fun h => (4,h))
  /-- PT_GNU_EH_FRAME leads to the index of the unwind records, which is read-only. -/
  index : ((loads b).filter (·.segment.kind == 0x6474e550)).map (fun h => (h.segment,h.flags)) =
    a.index.toList.map fun s => (⟨0x6474e550,s.offset.val,s.vaddr.val,s.filesz.val,s.memsz.val⟩,4)

/-- The unwind records and their index have bytes of the file in loads of their own permissions, apart from each other. The
program header names the whole index. If `shared`, the load can be that of the code (`LinkOptions.sharedCode`). -/
structure Framed (s : Sections) (a : Addresses) (p : bald_layout_placement.Segment)
    (o e : bald_layout_merge_types.OutputSection) (shared : Bool := false) : Prop where
  sections : ∃ i j, s.frames = [i,j] ∧ a.outputs[i]? = some o ∧ a.outputs[j]? = some e
  /-- They are neither writable nor executable. -/
  kinds : ∀ q ∈ [o,e], q.sh_type.val ≠ 8 ∧ access q.flags.val = 4 ∧ ∃ h ∈ roles shared a.loads, Carries q h
  header : p.vaddr = e.addr ∧ p.offset = e.offset ∧ p.filesz = e.size ∧ p.memsz = e.size
  apart : o.addr.val + o.size.val ≤ e.addr.val ∨ e.addr.val + e.size.val ≤ o.addr.val

theorem Framed.weaken {s : Sections} {a : Addresses} {p : bald_layout_placement.Segment} {o e : bald_layout_merge_types.OutputSection}
    (f : Framed s a p o e) (shared : Bool) : Framed s a p o e shared where
  sections := f.sections
  kinds q mq := by
    obtain ⟨x,y,h,mh,c⟩ := f.kinds q mq
    exact ⟨x,y,h,mem_roles (by simpa using mh),c⟩
  header := f.header
  apart := f.apart

/-- Stage 85. Addresses keep the output sections apart, inside segments
that a loader accepts, and symbols get the values of their definitions. -/
structure Addressed (d : Demand) (raw : List ByteArray) (m : Match) (s : Sections) (a : Addresses)
    (t : Target) (g : Plan) : Prop where
  /-- Bald pads `.bss` to a whole word, and the first thread-local section gets the alignment of its whole block. -/
  same : a.outputs.length = s.outputs.length ∧ ∀ (k : Nat) o o', s.outputs[k]? = some o → a.outputs[k]? = some o' →
    o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ max 1 o.align.val ∣ max 1 o'.align.val
  aligned : ∀ p ∈ (g.cut t).parts, ∀ o, a.outputs[(g.place p.block.id).1]? = some o →
    o.addr.val % max 1 o.align.val = 0 ∧ o.addr.val + o.size.val < 2^47
  /-- Read-only data can lie in the load of the code if an option asks for it. -/
  carried : ∀ p ∈ (g.cut t).parts, 0 < p.size → ∀ o, a.outputs[(g.place p.block.id).1]? = some o →
    ∃ h ∈ roles t.job.options.sharedCode a.loads, Carries o h
  apart : ∀ p ∈ (g.cut t).parts, ∀ q ∈ (g.cut t).parts, (g.place p.block.id).1 ≠ (g.place q.block.id).1 →
    ∀ o o', a.outputs[(g.place p.block.id).1]? = some o → a.outputs[(g.place q.block.id).1]? = some o' →
      o.addr.val + o.size.val ≤ o'.addr.val ∨ o'.addr.val + o'.size.val ≤ o.addr.val
  files : ∀ k i, Zone a k i → a.headers ≤ i ∧ i < a.finish ∧ ∀ n, n ≠ k → ¬Zone a n i
  segments : ∀ h ∈ a.loads, Sound h
  extent : ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ a.finish
  framed : ∀ p, a.index = some p → ∃ o e, Framed s a p o e t.job.options.sharedCode
  /-- Only a script can choose another load address. -/
  thread : ∀ h ∈ a.tls, h.paddr = h.vaddr
  order : a.loads.Pairwise NextLoad
  placed : t.placed (g.layout a t) a.loads
  /-- Ordinary links have no thread-local storage. -/
  ordinary : t.runtime = none → a.tls = none
  /-- Room for every thread-local part, which need not be the smallest. -/
  template : ∀ x, t.runtime = some x → ∀ b, Table a b → a.finish ≤ b.size → b.size ≤ Relr.Mapping.limit →
    Tls.Audit.Serves b (Frames.Audit.initial x g.stored) (g.layout a t) a.block
  /-- Records follow the order of the sections that they describe. -/
  linked : Order.Linked (g.cut t) (g.layout a t)
  /-- Locals stand for places in their own file. -/
  values : ∀ file sym v, SameUse d raw m file sym v → ∀ c,
    (if v.binding = 0 then c.sectionId = v.sect + LinkIndex.stride * m.slots.getD file 0 ∧ c.value = v.value
      else t.Uses v.name ∧ oracle t.job.source.input (key v.name) = some c) →
    ∀ n, g.address (g.layout a t) c = some n → a.values file sym = n
  /-- Live fields can use a weak name without a definition. -/
  missing : ∀ file sym v, SameUse d raw m file sym v → v.binding ≠ 0 → t.Uses v.name →
      oracle t.job.source.input (key v.name) = none → a.values file sym = 0
  entry : a.entry = target (g.layout a t) (g.cut t).start
  /-- Bald wastes no more room than any linker. -/
  compact : Equivalence.Compact d (g.whole t a.block) (g.layout a t) a.loads a.block

end BaldStage
