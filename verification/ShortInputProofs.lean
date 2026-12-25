import ShortArchiveProofs
import ShortRelocProofs
import ShortSelectProofs

/-! The inputs of a command: both descriptions make the same objects and archives of the same bytes. -/
namespace Short
open SystemLink (ObjectFile Input Choosing)
open CoreLink (Result bind_ok)

/-- What the short rules leave out: symbol versions in objects, symbol tables that start with a symbol, and definitions in sections with SHF_EXCLUDE. -/
structure Ordinary (b : ByteArray) (member : Bool) (f : ObjectFile) : Prop where
  machine : f.machine = .x86
  first : ∀ s, (readObject b member).symbols[0]? = some s → s.bind = 0 ∧ s.place = 0
  plain : ∀ (n : Nat), n < f.symbols.size → f.symbols[n]!.name.splitOn "@" = [f.symbols[n]!.name]
  stays : ∀ (n : Nat), n < f.symbols.size → f.symbols[n]!.binding ≠ 0 → ∀ k, f.symbols[n]!.location = .inside k → f.sections[k]!.flags &&& 0x80000000 = 0

/-- An object that the Lean linker reads. -/
theorem read_same {path : String} {b : ByteArray} {f : ObjectFile} (ok : ObjectFile.read path b = .ok f) {member : Bool} (tidy : Ordinary b member f) :
    SameObject (readObject b member) f := by
  unfold ObjectFile.read CoreLink.label at ok
  cases e : ObjectFile.decode b with
  | error => rw [e] at ok; cases ok
  | ok g =>
    rw [e] at ok
    cases ok
    have := object_same e tidy.machine member tidy.first tidy.plain tidy.stays
    exact ⟨this.count,this.first,this.machine,this.symbols,this.groups,this.plain,this.stays,this.values,this.sections,this.relocs⟩

theorem elf_same (b : ByteArray) : SystemLink.isElf b = (slice b 0 4 == [127,69,76,70]) := by
  unfold SystemLink.isElf
  rw [num_eq,Bool.eq_iff_iff]
  have small := fun i => byte_small b i
  have a0 := small 0; have a1 := small 1; have a2 := small 2; have a3 := small 3
  simp only [num,slice,List.range,List.range.loop,List.foldr,List.map_cons,List.map_nil,Nat.zero_add,beq_iff_eq,List.cons.injEq,and_true]
  omega

/-- **An archive.** The short rules find the same objects in it, if the Lean linker reads it and its members. Members that aren't ELF files don't count. -/
theorem archive_same {b : ByteArray} {es : List CoreLink.Archive.Entry} (ok : CoreLink.Archive.read b = .ok es) (regular : CoreLink.Archive.isRegular b = true) (plain : Plain b)
    [Tag] {fs : List ObjectFile} (each : Choosing.Pairs (fun d f => (∃ path, ObjectFile.read path d = .ok f) ∧ Ordinary d true f ∧ Tag.tag (readObject d true) f) ((es.filterMap (·.data)).filter SystemLink.isElf) fs)
    (files : Name → Option ByteArray) (directory : Name) (whole : Bool) :
    SameInput [((members files directory b).filter fun m => slice m 0 4 == [127,69,76,70]).map fun m => (readObject m true,whole)] (.archive fs.toArray whole) := by
  rw [members_same ok regular plain,← funext elf_same]
  refine .archive ?_
  rw [List.toList_toArray]
  generalize (es.filterMap (·.data)).filter SystemLink.isElf = ds at each
  induction each with
  | nil => exact .nil
  | cons one _ ih =>
    obtain ⟨⟨path,read⟩,tidy,tag⟩ := one
    exact .cons ⟨rfl,read_same read tidy,tag⟩ ih

end Short
