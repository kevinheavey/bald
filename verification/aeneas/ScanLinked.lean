import ScanHeld
import ScannedRows
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
/-! Bald scans every file of a link that the reference reads without an error. -/
namespace Scan.Reads
open Scan.Forms Scan.Static BaldStage bald_reloc_records bald_reloc_scan_loop bald_layout_placement
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the scan needs to know about a parsed object beyond the claim of stage 79. -/
structure Scannable.Object (u : Parsed σ) (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop where
  beside : Beside u
  /-- The object keeps no decompressed content. -/
  raw : u.file.decompressed = none
  /-- It names section 0 as such, and not through the table for large section numbers. -/
  extended : ∀ (n : Nat) y s, u.file.symbols.val[n]? = some y → f.symbols[n]? = some s → y.st_shndx.val = 0xffff → s.sect ≠ 0
  few : ∀ i < f.sections.size, (u.rows i).length < 2^32
  room : b.size + 32 ≤ Std.Usize.max ∧ f.sections.size ≤ 2^32

omit [Calls σ] in
private theorem parsed_read {raw : List ByteArray} {us : List (Parsed σ)} {k : Nat}
    {u : Parsed σ} {old : ByteArray} {f : Relr.Elf.Objects.FileInfo}
    (reads : SameReading us raw) (parsed : us[k]? = some u) (holds : Holds raw k old f) : BaldStage.Reads u old f := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp parsed
  obtain ⟨lt',eq⟩ := List.getElem?_eq_some_iff.mp holds.1
  have read := (List.forall₂_iff_get.mp reads).2 k lt lt'
  simp only [List.get_eq_getElem,eq] at read
  exact read f holds.2

/-- **Bald's scan of a file ends without an error and asks for no GOT slot**, if the reference reads the link with this file.
For a static link at fixed addresses without IFUNCs. What is assumed about the file's sections is `Sent`. -/
theorem linked_scanned {settings : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt : LinkObjects.LinkOptions}
    {i ps} (h : Linking settings d raw us m b opt i ps) {file : Nat} {u : Parsed σ} {old : ByteArray} {f : Relr.Elf.Objects.FileInfo}
    (holds : Holds raw file old f) (parsed : us[file]? = some u) (object : Scannable.Object u old f)
    (x : X86) (first_ : x.options.initial_exec = none) (symbols absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false false symbols false absolute = ok x.classes)
    (cx : FileCx) (is : cx.obj = u.file) (closed : Closed cx) (pic : cx.common.pic = false) (still : cx.has_ifuncs = false) (once : cx.common.all_errors = false)
    (places : ScanTargets) (first last : Std.Usize) (all : core.ops.range.Range Std.Usize)
    (indices : ScanTargets.indices places = ok all) (range : first.val ≤ last.val ∧ last.val ≤ all.end.val) (few : last.val ≤ f.sections.size)
    (sent : ∀ i : Std.Usize, i.val < last.val → Sent x cx places (loads u f) old f i)
    (out : demands.Demands) (space : out.absolute.val.length + ((List.range last.val).map (loads u f)).sum ≤ Std.Usize.max)
    (space' : noted out + ((List.range last.val).map (loads u f)).sum ≤ Std.Usize.max) :
    ∃ d, scan_sections (target (σ := σ)) x cx places ⟨first,last⟩ out = ok (.Ok (),x,d) ∧ d.got = out.got := by
  have read := parsed_read h.reads parsed holds
  obtain ⟨rows,text,held,many⟩ := held_of read object.beside object.raw object.extended object.few object.room.1 x cx is
  have sum : total rows last.val = ((List.range last.val).map (loads u f)).sum := by unfold total; simp only [many]
  refine file_scanned x first_ symbols absolute table cx closed pic still once held (good := BaldStage.Plain) (fun n h => ?_) (h.scannable file old f holds) places first last all
    indices range ⟨few,object.room.2⟩ (fun i lt => ?_) out (by rw [sum]; exact space) (by rw [sum]; exact space')
  · rcases h with rfl | h
    · decide
    · exact (by decide : ∀ n ∈ LinkObjects.ordinaryCodes, n ∈ plain) n h
  · simp only [many]
    exact sent i lt

#print axioms linked_scanned

section
open LinkReference

omit [Calls σ] in
/-- Every ID in the file's slice names a resolved global. The slice length
comes from FileCx construction. Validity of its contents follows from
stage 81 applied to the corresponding symbol of the edited file. -/
theorem ids_of_binding {settings : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)}
    {m : Match} {b : Binding σ} {opt : LinkObjects.LinkOptions} {i ps}
    (h : Linking settings d raw us m b opt i ps) {k : Nat} {u : Parsed σ} {old : ByteArray} {f : Relr.Elf.Objects.FileInfo}
    (holds : Holds raw k old f) (parsed : us[k]? = some u) {ids : List bald_input_types.GlobalId}
    (slice : b.files[k]? = some ids) (length : ids.length ≤ u.file.symbols.val.length - u.file.first_global.val) :
    ∀ id ∈ ids, ∃ g, b.globals[id.val]? = some g := by
  intro id mem
  obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨ms,xs,members,made⟩ := h.decoded.read
  obtain ⟨idx,new,g,v,there,c,chosen⟩ := h.file members made holds
  obtain rfl := Option.some.inj (parsed.symm.trans c.parsed)
  let sym := u.file.first_global.val + n
  have small : sym < f.symbols.size := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    have := c.reads.symbols.1
    unfold sym
    omega
  have row := Array.getElem?_eq_getElem small
  obtain ⟨z,place,copy⟩ := c.moved.symbols sym _ row
  have sorted := (c.moved.follows rfl).sorted (Nat.zero_lt_of_lt small)
    ((Sources.selected_sorted (reading_plain d) made there chosen c.read).1 _ (Array.getElem?_eq_some_iff.mp place).choose)
  have low : ¬sym < u.file.first_global.val := by unfold sym; omega
  have loud : z.binding ≠ 0 := by
    have info : z.info = f.symbols[sym].info := by
      rcases copy with h | ⟨no,_⟩
      · exact h.1
      · rw [Edited.untouched] at no; cases no
    unfold Relr.Elf.Objects.Symbol.binding
    rw [info]
    exact fun equal => low ((c.reads.globals sorted sym _ row).mp equal)
  have use : SameUse d raw m k sym z :=
    ⟨_,old,new,f,g,idx,⟨ms,members,rfl⟩,holds.1,c.slot,there,holds.2,c.read,small,place⟩
  obtain ⟨global,bound,_⟩ := h.bound.names k sym z use loud
  have offset : sym - u.file.first_global.val = n := by unfold sym; omega
  exact ⟨global,by simpa [Binding.of,parsed,low,slice,offset,at_] using bound⟩
end

/-- The inputs to scan_file on the fixed-address path. The scan targets
cover the file. Nonempty loaded relocation tables are on stored content.
The global flags are in resolution order. -/
structure Setup (b : Binding σ) (k : Nat) (j : Job σ) (u : Parsed σ) (old : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop where
  object : Scannable.Object u old f
  obj : j.cx.obj = u.file
  wide : u.file.elf32 = false
  program : j.cx.shared = false
  direct : j.cx.common.gnu_hidden_calls = false
  slice : b.files[k]? = some j.cx.globals.val
  length : j.cx.globals.val.length ≤ u.file.symbols.val.length - u.file.first_global.val
  resolution : j.cx.common.resolution.globals.val = b.globals
  flags : List.Forall₂ StaticFlag j.cx.common.resolution.globals.val j.cx.global_flags.val
  pic : j.cx.common.pic = false
  still : j.cx.has_ifuncs = false
  once : j.cx.common.all_errors = false
  first : j.x.options.initial_exec = none
  classes : ∃ absolute, bald_reloc_scan_x86_64_classes.build_rclass false false false false absolute = ok j.x.classes
  indices : ScanTargets.indices j.x.placements = ok ⟨0#usize,j.stop⟩
  size : j.stop.val = f.sections.size
  route : ∀ i : Std.Usize, i.val < j.stop.val → Routed j.cx j.x.placements i
  empty : j.fresh.absolute.val.length = 0 ∧ noted j.fresh = 0
  space : ((List.range f.sections.size).map (loads u f)).sum ≤ Std.Usize.max

/-- Inputs together with the classification of loaded sections with rows. -/
structure Scheduled (b : Binding σ) (k : Nat) (j : Job σ) (u : Parsed σ) (old : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop
    extends Setup b k j u old f where
  rows : ∀ n < f.sections.size, StoredRows old f (loads u f) n

theorem scheduled_file {us : List (Parsed σ)} {raw : List ByteArray} {settings : Settings} {d : Demand}
    {m : Match} {binding : Binding σ} {opt : LinkObjects.LinkOptions} {i ps}
    (h : Linking settings d raw us m binding opt i ps)
    {k : Nat} {u : Parsed σ} {old : ByteArray} {f : Relr.Elf.Objects.FileInfo} {j : Job σ}
    (holds : Holds raw k old f) (parsed : us[k]? = some u) (s : Scheduled binding k j u old f) :
    ∃ outs, j.collect = some outs ∧ j.Done outs := by
  apply Job.collected
  intro a b ab le
  obtain ⟨absolute,table⟩ := s.classes
  have closed := closed_of_flags s.program (by rw [s.obj]; exact s.wide) s.direct
    (by rw [s.resolution]; exact ids_of_binding h holds parsed s.slice s.length) s.flags
  have few := le.trans s.size.le
  have room := prefix_room (loads u f) few s.space
  refine linked_scanned h holds parsed s.object j.x s.first false absolute table j.cx s.obj closed s.pic s.still s.once
    j.x.placements a b ⟨0#usize,j.stop⟩ s.indices ⟨ab,le⟩ few (fun i lt => ?_) j.fresh ?_ ?_
  · exact sent_of_route (s.route i (lt.trans_le le)) (s.rows _ (lt.trans_le few))
  · rw [s.empty.1,Nat.zero_add]; exact room
  · rw [s.empty.2,Nat.zero_add]; exact room

/-- Each file of the parser has a job and the corresponding ELF input. -/
def ScheduledAll (binding : Binding σ) (jobs : Nat → Job σ) (us : List (Parsed σ)) (raw : List ByteArray) : Prop :=
  ∀ k u, us[k]? = some u → ∀ old f, Holds raw k old f → Scheduled binding k (jobs k) u old f

theorem scheduled_all {us : List (Parsed σ)} {raw : List ByteArray} {settings : Settings} {d : Demand}
    {m : Match} {binding : Binding σ} {opt : LinkObjects.LinkOptions} {i ps}
    (h : Linking settings d raw us m binding opt i ps)
    {jobs : Nat → Job σ} (schedule : ScheduledAll binding jobs us raw) :
    ∃ results, batch jobs us.length = some results ∧
      List.Forall₂ (fun k outs => (jobs k).Done outs) (List.range us.length) results := by
  apply batch_done
  intro k lt
  obtain ⟨ms,xs,members,made⟩ := h.decoded.read
  obtain ⟨idx,old,new,f,g,u,_,copy⟩ := h.copied members made lt
  exact scheduled_file h copy.holds copy.parsed (schedule k u copy.parsed old f copy.holds)

/-- The remaining driver boundary is an equation, including the failure
case. The final count can depend on all of the collected demands. -/
theorem scans_of_schedule {s : Stages σ}
    (jobs : BaldStage.Program σ → Nat → Job σ)
    (finish : BaldStage.Program σ → List (List demands.Demands) → Nat)
    (driver : ∀ p, s.scan p = (batch (jobs p) p.files.length).map (finish p))
    (inputs : ∀ files args d xs raw m p, Understood s files args d xs raw m p →
      p.settings.finish.wrap.isEmpty = true ∧ ScheduledAll p.binding (jobs p) p.files raw) : Scans s := by
  intro files args d xs raw m p h _
  obtain ⟨unwrapped,schedule⟩ := inputs files args d xs raw m p h
  obtain ⟨i,ps,decoded⟩ := h.readable
  have both := h.bound _ i ps .plain decoded
  have link : Linking p.settings d raw p.files m p.binding _ i ps := ⟨both.1,h.read,unwrapped,decoded,both.2⟩
  obtain ⟨results,done,_⟩ := scheduled_all link schedule
  rw [driver,done]
  rfl

#print axioms ids_of_binding
#print axioms scheduled_file
#print axioms scheduled_all
#print axioms scans_of_schedule

/-- A common static input format. Relocation tables for loaded sections
target plain nonempty PROGBITS, in particular neither unwind data nor
excluded content. Sections without a table need not be PROGBITS. -/
def CodeTables (old : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop :=
  ∀ s ∈ f.sections.toList, s.flags &&& 2 ≠ 0 →
    s.flags &&& 0x800 = 0 ∧ ∀ t ∈ f.sections.toList, t.relocations = true → t.info = s.index →
      s.index ≠ 0 ∧ s.kind = 1 ∧ s.size ≠ 0 ∧ s.flags &&& 0x80000000 = 0 ∧
      LinkReference.Edited.unwinds old f s = false

omit [Calls σ] in
/-- Without a table the parsed row list of a loaded section must be
empty by stage 79. This derives Scheduled.rows without inspecting any
of the scan's decisions or assuming a classification of parsed rows. -/
theorem stored_of_tables {u : Parsed σ} {old : ByteArray} {f : Relr.Elf.Objects.FileInfo}
    (read : BaldStage.Reads u old f) (tables : CodeTables old f) :
    ∀ n < f.sections.size, StoredRows old f (loads u f) n := by
  intro n _ s at_ nonempty
  have index := (LinkReference.Edited.read_shape read.read).1 _ _ at_
  have mem : s ∈ f.sections.toList := by
    rw [← Array.getElem?_toList] at at_
    exact List.mem_of_getElem? at_
  have loaded : s.flags &&& 2 ≠ 0 := by
    intro zero
    exact nonempty (by simp [loads,at_,zero])
  obtain ⟨raw,target⟩ := tables s mem loaded
  cases eq : LinkObjects.tablesFor f s with
  | nil =>
    have no : LinkReference.Edited.rowsFor old f s = some [] := by
      unfold LinkReference.Edited.rowsFor
      rw [eq]
      rfl
    have empty := read.relocations s mem loaded raw [] no
    rw [index,List.map_eq_nil_iff] at empty
    exact absurd (by simp [loads,at_,empty]) nonempty
  | cons t ts =>
    have inList : t ∈ LinkObjects.tablesFor f s := by rw [eq]; simp
    obtain ⟨mt,aim⟩ := List.mem_filter.mp inList
    rw [Bool.and_eq_true] at aim
    obtain ⟨info,rel⟩ := aim
    obtain ⟨named,kind,filled,keep,plain⟩ := target t mt rel (beq_iff_eq.mp info)
    refine ⟨loaded,filled,by omega,by omega,raw,keep,?_,plain,fun h => absurd h (by omega)⟩
    simp [LinkReference.Edited.lasting,named,kind,Relr.Elf.Objects.Section.relocations,LinkEdit.hint,Relr.Elf.Objects.crelKind]

#print axioms stored_of_tables

/-- The driver can give the shape of the ELF tables instead of a fact about
each parsed list. Stage 79 supplies that fact for every file in the run. -/
theorem scans_of_tables {s : Stages σ}
    (jobs : BaldStage.Program σ → Nat → Job σ)
    (finish : BaldStage.Program σ → List (List demands.Demands) → Nat)
    (driver : ∀ p, s.scan p = (batch (jobs p) p.files.length).map (finish p))
    (inputs : ∀ files args d xs raw m p, Understood s files args d xs raw m p →
      p.settings.finish.wrap.isEmpty = true ∧
      ∀ k u, p.files[k]? = some u → ∀ old f, Holds raw k old f →
        Setup p.binding k (jobs p k) u old f ∧ CodeTables old f) : Scans s := by
  apply scans_of_schedule jobs finish driver
  intro files args d xs raw m p h
  obtain ⟨plain,each⟩ := inputs files args d xs raw m p h
  refine ⟨plain,?_⟩
  intro k u parsed old f holds
  obtain ⟨setup,tables⟩ := each k u parsed old f holds
  refine ⟨setup,stored_of_tables ?_ tables⟩
  exact parsed_read h.read parsed holds

#print axioms scans_of_tables
end Scan.Reads
