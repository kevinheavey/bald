import LinkReferenceBytes

/-! GNU retention is a root after archive and COMDAT selection. The
reference linker may leave mergeable constants unshared. Relocated units
keep their fields. Other bytes come directly from the input. -/
namespace LinkReference
open LinkResolve LinkLayout LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects Relr.Mapping
set_option maxRecDepth 4096

variable {r : Request} {j : Job} {p : Part} {idx : Nat} {b : ByteArray} {f : FileInfo} {s : Section}

structure Attributes (p : Part) (idx : Nat) (b : ByteArray) (f : FileInfo) (s : Section) : Prop where
  retain : p.block.retain = (retainedFlag s || (LinkArrays.legacy p.name).isSome ||
    (startup p.name s.flags && number b 18 2 == 62))
  note : p.note = (s.kind == 7)
  order : p.block.linkOrder = orderedOwner idx s
  flags : flagsOk .reference b f s
  stride : p.stride = s.stride
  unwind : p.block.unwind = isUnwind p.name
  frame : p.block.unwind → Cfi.valid b f s (rowOffsets f s) ∨ Cfi.terminator b s (tablesFor f s)
  markers : (markerPositions b f s).mapM (readMarker idx b f) = .ok p.block.markers

theorem attributes {inputs} (src : Origin inputs p idx b f s) : Attributes p idx b f s := by
  obtain ⟨_,_,cs,q,read,rfl⟩ := src.2.2.2.2.2.2.2.1
  unfold readPart partFrom at read
  split at read
  · simp [pure,Except.pure] at read
  obtain ⟨name,_,next⟩ := bind_read read
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,types,more⟩ := bind_read next
  obtain ⟨⟨_,_⟩,_,rest⟩ := bind_read more
  obtain ⟨_,markers,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨first,last⟩ := (Bool.and_eq_true _ _).mp (checked types)
  refine ⟨rfl,rfl,rfl,((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp first).1).2,rfl,rfl,?_,markers⟩
  intro frame
  change isUnwind name = true at frame
  simpa only [rowOffsets,frame,Bool.not_true,Bool.false_or,show (ReadMode.reference == .reference) = true from rfl,
    show (ReadMode.reference == .picRuntime) = false from rfl,Bool.false_and,Bool.or_false,
    Bool.true_or,Bool.true_and,Bool.or_eq_true] using last

/-- No retained part can come from an input section marked SHF_EXCLUDE.
In particular a GNU retain bit or an array type cannot override it. -/
theorem excluded_absent {inputs} (skip : excluded s) : ¬ Origin inputs p idx b f s := by
  intro src
  obtain ⟨_,_,cs,q,read,rfl⟩ := src.2.2.2.2.2.2.2.1
  simp [readPart,partFrom,skip,show (ReadMode.reference != .certificate) = true by rfl,pure,Except.pure] at read

private theorem kept_marked (ok : prepare r = .ok j)
    (chosen : p.block ∈ selected j.source) (marked : p.block.retain) :
    p.block ∈ kept j.source (oracle j.source.input) := by
  obtain ⟨_,_,source⟩ := prepared_inputs ok
  have plan := parsed_plan source
  have root : p.block.id ∈ j.source.roots := by
    obtain ⟨_,decoded⟩ := plan.inputs
    have roots := (plan.roots decoded).1
    rw [roots]
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨chosen,marked⟩)))
  simp only [kept,List.mem_filter,reachable,Bool.or_eq_true,List.contains_iff_mem,live_exact]
  exact ⟨chosen,.inr (.root root)⟩

/-- GC retains every selected fragment, even an anonymous epilogue
without an incoming relocation. Archive and group selection still apply. -/
theorem startup_kept {inputs} (ok : prepare r = .ok j) (src : Origin inputs p idx b f s)
    (arch : number b 18 2 = 62) (code : startup p.name s.flags)
    (chosen : p.block ∈ selected j.source) :
    p.block ∈ kept j.source (oracle j.source.input) :=
  kept_marked ok chosen (by simp [(attributes src).retain,code,arch])

theorem retained_root (ok : prepare r = .ok j) {ms} (archive : r.members = .ok ms)
    (slot : (r.regular ++ ms)[idx]? = some b) (read : readInfoAs 8 1 b = .ok f)
    (selectedFile : some idx ∈ (select j.source.input).map Object.fileSlot)
    (sec : s ∈ f.sections.toList) (nonempty : 0 < s.size) (alloc : s.flags &&& 2 ≠ 0)
    (included : excluded s = false) (flag : retainedFlag s)
    (payload : s.kind ≠ 7 ∨ s.flags ≠ 2 ∨ specialNote b f s = false) :
    ∃ p, Origin (r.regular ++ ms) p idx b f s ∧ p.block ∈ j.source.blocks ∧
      (p ∈ j.parts ↔ p.block.object ∈ select j.source.input ∧ p.block.id ∉ discarded j.source.input ∧
        p.block.id ∉ j.source.excluded) := by
  obtain ⟨_,members,source⟩ := prepared_inputs ok
  rw [archive] at members
  cases members
  obtain ⟨_,decoded,complete⟩ := (parse_origin source).2.1 idx b slot
  rw [read] at decoded
  cases decoded
  obtain ⟨p,src,block,retained⟩ := complete selectedFile s sec nonempty alloc included payload
  have marked : p.block.retain := by simp [(attributes src).retain,flag]
  refine ⟨p,src,block,?_⟩
  rw [retained]
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2
  · intro h
    have chosen : p.block ∈ selected j.source :=
      List.mem_filter.mpr ⟨block,decide_eq_true h⟩
    exact kept_marked ok chosen marked

theorem retained_input (ok : prepare r = .ok j) {ms} (archive : r.members = .ok ms)
    (slot : (r.regular ++ ms)[idx]? = some b) (read : readInfoAs 8 1 b = .ok f)
    (selectedFile : some idx ∈ (select j.source.input).map Object.fileSlot)
    (sec : s ∈ f.sections.toList) (nonempty : 0 < s.size) (alloc : s.flags &&& 2 ≠ 0)
    (included : excluded s = false) (flag : s.flags &&& 0x200000 ≠ 0) :
    ∃ p, Origin (r.regular ++ ms) p idx b f s ∧ p.block ∈ j.source.blocks ∧
      (p ∈ j.parts ↔ p.block.object ∈ select j.source.input ∧ p.block.id ∉ discarded j.source.input ∧
        p.block.id ∉ j.source.excluded) :=
  retained_root ok archive slot read selectedFile sec nonempty alloc included
    (by simp [retainedFlag,flag]) (.inr (.inl (by intro eq; rw [eq] at flag; contradiction)))

/-- A mergeable or string section that has storage in the file is loaded
like any other. Permission to pool never changes what a use reads. -/
theorem merge_bytes_of_load (ok : prepare r = .ok j) {out : ByteArray} {l : Layout}
    (read : ReadsFields j l out) {inputs} (src : Origin inputs p idx b f s) (mem : p ∈ j.parts)
    (stored : s.kind ≠ 8) : Initialized j l out p idx b f s := by
  have init : p.zeroFill = false := by
    have type := src.2.2.2.2.2.2.1
    cases h : p.zeroFill <;> simp_all
  obtain ⟨_,_,parts,_,_⟩ := prepared ok
  have live := List.mem_map_of_mem (f := Part.block) mem
  rw [parts] at live
  exact initialized_of_load read live src init

/-- In particular, every byte of a constant with no active RELA row
still comes from the original input file, including all string units. -/
theorem Initialized.literal {out l} (payload : Initialized j l out p idx b f s)
    (empty : activeRows b s (rowOffsets f s) = []) {i : Nat} (lt : i < p.size) :
    loadedByte (segments out) (bytes out) ((atId l p.block.id).address+i) =
      some (bytes b (s.start+i)) := by
  obtain ⟨_,_,rs,rows,_,read⟩ := payload
  have no : rs = [] := List.length_eq_zero_iff.mp (by simpa [empty] using rows.2.1)
  obtain ⟨v,stored,equal⟩ := read i lt
  rw [no] at equal
  exact stored.trans (congrArg some equal)

/-- Every string keeps its terminating unit. No section flag matters,
only the absence of relocations. -/
theorem string_bytes (ok : prepare r = .ok j) {out l} (read : ReadsFields j l out)
    {inputs} (src : Origin inputs p idx b f s) (mem : p ∈ j.parts) (stored : s.kind ≠ 8)
    (plain : tablesFor f s = []) :
    ∀ i < p.size, loadedByte (segments out) (bytes out) ((atId l p.block.id).address+i) =
      some (bytes b (s.start+i)) :=
  fun _ lt => (merge_bytes_of_load ok read src mem stored).literal
    (by simp [rowOffsets,plain,offsetsOf,activeRows]) lt

theorem merge_bytes (ok : prepare r = .ok j) {out l} (file : Implements j l out)
    {inputs} (src : Origin inputs p idx b f s) (mem : p ∈ j.parts)
    (stored : s.kind ≠ 8) : Initialized j l out p idx b f s :=
  merge_bytes_of_load ok (fun _ m => (loaded file (supported ok) m).2) src mem stored

end LinkReference
