import WasmLinkFinish

/-! What a file made of framed sections decodes to, whoever wrote it. `Tables.encode` writes one form of
each module. Bald pads the sizes of sections that an edit may grow, and has a place of its own for custom sections. So this
starts from the frames, and asks only that each size reads as the size of the contents. -/
namespace WasmLink.Tables
open CoreLink

/-- A section as it stands in a file. `size` is the size field, in any spelling. -/
structure Frame where
  id : UInt8
  size : ByteArray
  contents : ByteArray

namespace Frame

def bytes (f : Frame) : ByteArray := single f.id ++ (f.size ++ f.contents)

/-- The size field reads as the size of the contents. -/
def Good (f : Frame) : Prop := Reads Codec.u32.get f.size f.contents.size

def part (f : Frame) : Part := (f.id, f.contents)

/-- A section with the shortest size field. -/
def plain (id : UInt8) (contents : ByteArray) : Frame := ⟨id, putUnsigned contents.size, contents⟩

/-- A section whose size field takes five bytes. -/
def wide (id : UInt8) (contents : ByteArray) : Frame := ⟨id, (padded 5 contents.size).toByteArray, contents⟩

theorem plain_good {id contents} (h : contents.size < 2^32) : (plain id contents).Good := reads_unsigned 32 _ h

theorem plain_bytes {id contents} : (plain id contents).bytes = single id ++ Codec.blob.put contents := rfl

theorem spelled_at {b : ByteArray} {p : Nat} {s : List UInt8} (h : At b p s.toByteArray) : Spelled b p s := by
  induction s generalizing p with
  | nil => trivial
  | cons c cs ih =>
    have split : (c :: cs).toByteArray = single c ++ cs.toByteArray := by
      apply ByteArray.ext; simp [single]
    rw [split] at h
    refine ⟨?_, by simpa using ih h.right⟩
    have bound := h.left.bound
    simp only [size_single] at bound
    refine ⟨by omega, ?_⟩
    have := h.first
    rw [getElem?_pos _ _ (by omega)] at this
    exact Option.some.inj this

theorem wide_good {id contents} (h : contents.size < 2^32) : (wide id contents).Good := by
  intro b p a
  refine (getUnsigned_iff 32 (by decide) b p contents.size _).mpr
    ⟨h, 5, by decide, by decide, by simp [wide], Nat.lt_trans h (by decide), spelled_at a⟩

theorem reads {f : Frame} (good : f.Good) : Reads (Codec.pair .byte .blob).get f.bytes f.part :=
  (Reads.byte f.id).bind (Reads.bind' (g := Codec.blob.get) (good.bind (.bytes f.contents)) (.pure f.part))

theorem bytes_pos (f : Frame) : 0 < f.bytes.size := by simp only [bytes, ByteArray.size_append, size_single]; omega

end Frame

/-- A file of these sections. -/
def file (fs : List Frame) : ByteArray := header ++ putAll Frame.bytes fs

private theorem fill_frames {b : ByteArray} (fs : List Frame) (good : ∀ f ∈ fs, f.Good) (found : Array Part) (n p : Nat)
    (a : At b p (putAll Frame.bytes fs)) (stop : p+(putAll Frame.bytes fs).size = b.size) (fuel : b.size ≤ p+n) :
    (Codec.pair .byte .blob).get.fill n found b p = .ok (found ++ (fs.map Frame.part).toArray, b.size) := by
  induction fs generalizing found n p with
  | nil =>
    have : p = b.size := by simpa using stop
    cases n <;> simp [Get.fill, this]
  | cons f fs ih =>
    simp only [List.mem_cons, forall_eq_or_imp, putAll_cons, ByteArray.size_append] at good stop a
    have := f.bytes_pos
    have : p ≠ b.size := by omega
    cases n with
    | zero => omega
    | succ n =>
      simp only [Get.fill, this, ite_false, Bind.bind, Frame.reads good.1 b p a.left]
      rw [ih good.2 _ _ _ a.right (by omega) (by omega)]
      simp

theorem frames_file {fs : List Frame} (good : ∀ f ∈ fs, f.Good) :
    frames.get (putAll Frame.bytes fs) = .ok (fs.map Frame.part).toArray := by
  unfold frames Codec.all
  dsimp only
  rw [fill_frames fs good #[] _ 0 (.whole _) (by simp) (by simp)]
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The sections of a file, apart from custom ones, hold the tables of a module. `customs` are its custom sections. -/
structure Holds (parts : List Part) (customs : Array Custom) (m : Module) : Prop where
  order : (parts.map (·.1)).isSublist order = true
  types : typeSection.find "type section" (parts.lookup 1) = .ok m.types
  imports : importSection.find "import section" (parts.lookup 2) = .ok m.imports
  signatures : functionSection.find "function section" (parts.lookup 3) = .ok (m.functions.map (·.type))
  tables : tableSection.find "table section" (parts.lookup 4) = .ok m.tables
  memories : memorySection.find "memory section" (parts.lookup 5) = .ok m.memories
  tags : tagSection.find "tag section" (parts.lookup 13) = .ok m.tags
  globals : globalSection.find "global section" (parts.lookup 6) = .ok m.globals
  exports : exportSection.find "export section" (parts.lookup 7) = .ok m.exports
  start : startSection.findMaybe "start section" (parts.lookup 8) = .ok m.start
  elements : elementSection.find "element section" (parts.lookup 9) = .ok m.elements
  count : ∃ n, countSection.findMaybe "data count section" (parts.lookup 12) = .ok n ∧ n.all (· == m.data.size) = true
  bodies : codeSection.find "code section" (parts.lookup 10) = .ok (m.functions.map (·.body))
  data : dataSection.find "data section" (parts.lookup 11) = .ok m.data
  customs : m.customs = customs

theorem Holds.tables_ok {parts customs m} (h : Holds parts customs m) : Tables.tables parts customs = .ok m := by
  obtain ⟨n, hn, count⟩ := h.count
  obtain rfl := h.customs
  simp [Tables.tables, getParts, h.order, h.types, h.imports, h.signatures, h.tables, h.memories, h.tags, h.globals, h.exports, h.start,
    h.elements, hn, count, h.bodies, h.data, functions_exact, require, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- **A file whose sections hold the tables of a module decodes to it.** -/
theorem decode_file {fs : List Frame} {m : Module} (good : ∀ f ∈ fs, f.Good) {customs : List Custom}
    (named : ((fs.map Frame.part).filter (·.1 == 0)).mapM (fun p => customSection.get p.2) = .ok customs)
    (h : Holds ((fs.map Frame.part).filter (·.1 != 0)) customs.toArray m) : decode (file fs) = .ok m := by
  unfold decode file
  rw [ByteArray.extract_append_eq_left rfl, ByteArray.extract_append_eq_right rfl (by simp)]
  simp only [ByteArray.size_append, Nat.le_add_right, decide_true, beq_self_eq_true, Bool.and_self, frames_file good, require,
    ite_true, Bind.bind, Except.bind, named, h.tables_ok]

/-- The sections with their places, from `p` on. -/
def laid (p : Nat) : List Frame → List Section
  | [] => []
  | f :: fs => ⟨f.id, p, p+f.bytes.size, f.contents⟩ :: laid (p+f.bytes.size) fs

private theorem sections_laid {b : ByteArray} (fs : List Frame) (good : ∀ f ∈ fs, f.Good) (found : Array Section) (n p : Nat)
    (a : At b p (putAll Frame.bytes fs)) (stop : p+(putAll Frame.bytes fs).size = b.size) (fuel : b.size < p+n) :
    readSections b n p found = .ok (found ++ (laid p fs).toArray) := by
  induction fs generalizing found n p with
  | nil =>
    have : p = b.size := by simpa using stop
    cases n with
    | zero => omega
    | succ => simp [readSections, this, laid]
  | cons f fs ih =>
    simp only [List.mem_cons, forall_eq_or_imp, putAll_cons, ByteArray.size_append] at good stop a
    have := f.bytes_pos
    have : p ≠ b.size := by omega
    cases n with
    | zero => omega
    | succ n =>
      have read : readSection b p = .ok ⟨f.id, p, p+f.bytes.size, f.contents⟩ := by
        simp only [readSection, Frame.reads good.1 b p a.left, Frame.part]
      simp only [readSections, this, ite_false, read]
      rw [ih good.2 _ _ _ a.right (by omega) (by omega)]
      simp [laid]

theorem layout_file {fs : List Frame} {m : Module} (good : ∀ f ∈ fs, f.Good) (h : decode (file fs) = .ok m) :
    readLayout (file fs) = .ok (m, (laid header.size fs).toArray) := by
  have a : At (file fs) header.size (putAll Frame.bytes fs) := ⟨header, .empty, by simp [file], rfl⟩
  have size : (file fs).size = header.size+(putAll Frame.bytes fs).size := by simp [file]
  have pos : header.size = 8 := rfl
  simp only [readLayout, h, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [sections_laid fs good #[] _ _ a (by omega) (by omega)]
  simp

theorem mem_laid {f : Frame} {fs : List Frame} (h : f ∈ fs) (p : Nat) :
    ∃ s ∈ laid p fs, s.id = f.id ∧ s.contents = f.contents := by
  induction fs generalizing p with
  | nil => cases h
  | cons g fs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨s, m, h⟩ := ih h (p+g.bytes.size)
      exact ⟨s, List.mem_cons_of_mem _ m, h⟩

/-- **Encoding,** given where the bodies are in the code section. -/
theorem located_file {fs : List Frame} {m : Module} {joins} {p : Meaning.Positions} (good : ∀ f ∈ fs, f.Good)
    (h : decode (file fs) = .ok m) (imported : p.imported = (Meaning.importsOf m Meaning.isFunc).size)
    (parts : p.parts = Meaning.partStarts joins)
    (code : m.functions.size = 0 ∨ ∃ f ∈ fs, f.id = 10 ∧ p.bodies.size = m.functions.size ∧
      ∀ x ∈ p.bodies.toList.zip (m.functions.map (·.body)).toList, Stands f.contents x.2 x.1) :
    Meaning.Located (file fs) m joins p := by
  refine ⟨imported, parts, _, layout_file good h, code.imp id ?_⟩
  rintro ⟨f, mem, id, size, stands⟩
  obtain ⟨s, hs, same, contents⟩ := mem_laid mem header.size
  exact ⟨s, by simpa using hs, same.trans id, size, contents ▸ stands⟩

/-! ## The hypotheses hold together -/

/-- What `encode` writes for a module it accepts. -/
theorem Holds.written {m : Module} (h : ∀ c ∈ checks m, c.1) :
    Holds (present (beforeCode m ++ fromCode m)) m.customs m := by
  have ids : (beforeCode m ++ fromCode m).map (·.1) = Tables.order := rfl
  have size : (beforeCode m ++ fromCode m).length = 13 := rfl
  have found (i : Nat) (k : i < 13) := present_lookup (beforeCode m ++ fromCode m) (by rw [ids]; decide)
    (List.getElem_mem (size ▸ k))
  simp only [checks, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨h1, h2, h3, h4, h5, h13, h6, h7, h8, h9, h12, h10, h11, -⟩ := h
  exact {
    order := by rw [List.isSublist_iff_sublist, ← ids]; exact present_ids _
    types := (congrArg _ (found 0 (by decide))).trans (Block.find_part _ _ h1)
    imports := (congrArg _ (found 1 (by decide))).trans (Block.find_part _ _ h2)
    signatures := (congrArg _ (found 2 (by decide))).trans (Block.find_part _ _ h3)
    tables := (congrArg _ (found 3 (by decide))).trans (Block.find_part _ _ h4)
    memories := (congrArg _ (found 4 (by decide))).trans (Block.find_part _ _ h5)
    tags := (congrArg _ (found 5 (by decide))).trans (Block.find_part _ _ h13)
    globals := (congrArg _ (found 6 (by decide))).trans (Block.find_part _ _ h6)
    exports := (congrArg _ (found 7 (by decide))).trans (Block.find_part _ _ h7)
    start := (congrArg _ (found 8 (by decide))).trans (Block.find_maybe _ _ h8)
    elements := (congrArg _ (found 9 (by decide))).trans (Block.find_part _ _ h9)
    count := ⟨_, (congrArg _ (found 10 (by decide))).trans (Block.find_maybe _ _ h12), by unfold dataCount; split <;> simp⟩
    bodies := (congrArg _ (found 11 (by decide))).trans (Block.find_part _ _ h10)
    data := (congrArg _ (found 12 (by decide))).trans (Block.find_part _ _ h11)
    customs := rfl }

/-- Each module that `encode` can write can also be written with every size in five bytes. -/
theorem decode_wide {m : Module} {b : ByteArray} (h : encode m = .ok b) :
    decode (file ((sections m).map fun p => .wide p.1 p.2)) = .ok m := by
  unfold encode at h
  split at h
  · cases h
  rename_i clean
  have clean : ∀ c ∈ checks m, c.1 := by simpa using clean
  have sized : frames.ok (sections m).toArray := clean (_, "size of a section") (by simp [checks])
  have named : ∀ c ∈ m.customs.toList, customSection.ok c := by
    have : m.customs.all customSection.ok := clean (m.customs.all customSection.ok, "names of custom sections")
      (by simp only [checks, List.mem_cons, true_or, or_true])
    rw [Array.all_eq_true_iff_forall_mem] at this
    simpa only [Array.mem_toList_iff] using this
  have same : ((sections m).map fun p => Frame.wide p.1 p.2).map Frame.part = sections m := by
    simp [Function.comp_def, Frame.part, Frame.wide]
  refine decode_file (customs := m.customs.toList) ?_ ?_ ?_
  · intro f mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    refine Frame.wide_good ?_
    have := (Array.all_eq_true_iff_forall_mem.mp sized) p (by simpa using hp)
    simpa [Codec.pair, Codec.byte, Codec.blob] using ((Bool.and_eq_true ..).mp this).1
  · rw [same, custom_exact]; exact customs_exact _ named
  · rw [same, standard_exact, Array.toArray_toList]; exact .written clean

end WasmLink.Tables
