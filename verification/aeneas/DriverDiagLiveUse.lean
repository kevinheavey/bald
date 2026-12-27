import DriverDiagLive

/-! From an allocated code section, a clear discard bit and a decoded
R_X86_64_PC32 record to a use for every candidate mask and dead-site mode. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverDiagLive
open bald_input_types (ObjectFile GlobalId)
open bald_resolve_types (Global Resolution)
open bald_elf_abi (Rela Shdr)
open bald_undefined_collect DriverDiagnosticRoom
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The normal final GNU link with no script and no ignored names. -/
structure Strict (inputs : UndefinedDiagnosticInputs (σ := σ)) : Prop where
  gnu : inputs.ld_lld = false
  final : inputs.relocatable = false
  script : inputs.script = none
  action : inputs.undef_action = .Fail
  unresolved : inputs.unresolved = .Default
  ignored : inputs.ignore_unresolved = Slice.new _

variable {res : Resolution (σ := σ)} {inputs : UndefinedDiagnosticInputs (σ := σ)} {id : GlobalId}

theorem policy (p : Strict inputs) (g : Global (σ := σ)) :
    Refuses inputs.undef_action inputs.unresolved inputs.ignore_unresolved g g.visibility := by
  refine .inr ⟨p.action,by rw [p.unresolved]; nofun,by rw [p.unresolved]; nofun,?_⟩
  intro text _
  rw [p.ignored]
  unfold is_ignored
  simp only [core.slice.Slice.iter,bind_ok,core.slice.iter.IteratorSliceIter.any,
    core.iter.traits.iterator.Iterator.any.default,core.iter.traits.iterator.Iterator.find.default]
  rw [loop.eq_1]
  simp [LoopRounds.noItem (Slice.new String) 0 rfl]

def textName : Slice Std.U8 := Slice.from [46#u8,116#u8,101#u8,120#u8,116#u8] (by scalar_tac)

/-- A section and relocation in the file that supplied the symbol. The
section name classification, ELF constants and symbol accessor cross the
foreign-call boundary of this extraction. -/
structure PC32 (ref : Reference res inputs id) (rows : ObjectFile (σ := σ) → Nat → List Rela) where
  machine : ref.source.obj.e_machine = 62#u16
  wide : ref.source.obj.elf32 = false
  little : ref.source.obj.big_endian = false
  sec : Std.Usize
  header : Shdr
  atSection : ref.source.obj.sections.val[sec.val]? = some header
  code : header.sh_type = 1#u32
  flags : header.sh_flags = 6#u64
  allocFlag : bald_elf_types.SHF_ALLOC (σ := σ) = ok 2#u64
  exclude : bald_elf_types.SHF_EXCLUDE (σ := σ) = ok 0x80000000#u64
  named : ObjectFile.section_name ref.source.obj header = ok textName
  validation : bald_input_storage.LinkStorage.lld_input_validation ref.source.obj.storage = ok false
  classified : bald_section_class.is_eh_frame (σ := σ) textName false = ok false
  mask : alloc.vec.Vec Bool
  atMask : inputs.discarded.val[ref.source.file]? = some (some mask)
  clear : mask.val[sec.val]? = some false
  relocation : Rela
  within : relocation.r_offset.val + 4 ≤ header.sh_size.val
  packed : relocation.r_info.val = ref.source.index.val * 2^32 + 2
  decode : ∀ r : Rela, Rela.sym (σ := σ) r = ok ⟨BitVec.ofNat 32 (r.r_info.val / 2^32)⟩
  recorded : relocation ∈ rows ref.source.obj sec.val
  available : ∃ table, ObjectFile.relas_for ref.source.obj sec = ok (.Ok table)

variable {rows : ObjectFile (σ := σ) → Nat → List Rela} {ref : Reference res inputs id}

theorem symbolIndex (site : PC32 ref rows) :
    Rela.sym (σ := σ) site.relocation = ok ref.source.index := by
  rw [site.decode,site.packed]
  congr 1
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  have size : ref.source.index.val < 2^32 := by scalar_tac
  omega

omit [Calls σ] in
private theorem kept {file sec : Std.Usize} {mask : alloc.vec.Vec Bool}
    (atMask : inputs.discarded.val[file.val]? = some (some mask))
    (clear : mask.val[sec.val]? = some false) :
    is_discarded inputs.discarded file sec = ok false := by
  simp [is_discarded,core.slice.Slice.get,core.slice.index.Usize.get,atMask,
    alloc.vec.Vec.deref,clear,core.option.Option.copied,core.option.Option.unwrap_or]

theorem placed (p : Strict inputs) (site : PC32 ref rows) (marks needDead noload)
    (drop : droppable (seen res.globals.deref res.file_globals.deref inputs marks needDead) = ok noload) :
    Placed (seen res.globals.deref res.file_globals.deref inputs marks needDead) noload
      (numbered ref.source.file) ref.source.obj site.sec := by
  have nil : noload = none := by
    simpa [droppable,seen,p.script,core.option.Option.filter] using drop.symm
  subst noload
  have index : (numbered ref.source.file).val = ref.source.file := by
    have inside := (List.getElem?_eq_some_iff.mp ref.source.atFile).1
    have fits := inputs.files.property
    change (BitVec.ofNat _ ref.source.file).toNat = ref.source.file
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := UScalar.hmax (numbered ref.source.file); scalar_tac)
  constructor
  · simp [is_unallocated,indexed site.atSection,site.flags,site.exclude,site.allocFlag,lift]
  · exact kept (inputs := inputs) (file := numbered ref.source.file)
      (by rw [index]; exact site.atMask) site.clear
  · intro table b dead
    have ordinary : is_eh_frame ref.source.obj site.sec = ok false := by
      simp [is_eh_frame,indexed site.atSection,site.named,ObjectFile.is_eh_frame,
        site.validation,site.classified]
    simpa [all_records_dead,ordinary] using dead.symm

/-- The existing Used interface asks for readable successful foreign calls
even at indices past the last header. In bounds we reuse the capacity rows. -/
def Beyond (obj : ObjectFile (σ := σ)) : Prop :=
  ∀ (sec : Std.Usize), obj.sections.val.length ≤ sec.val → ∀ table,
    ObjectFile.relas_for obj sec = ok (.Ok table) → ∃ rs, Reads obj sec rs

def used (p : Strict inputs) (site : PC32 ref rows)
    (decoded : Decoded ref.source.obj (rows ref.source.obj)) (extra : Beyond ref.source.obj) :
    Used res.globals.deref res.file_globals.deref inputs id := by
  have inside := (List.getElem?_eq_some_iff.mp site.atSection).1
  refine ⟨ref.source.file,ref.source.obj,ref.source.atFile,?_,site.sec,inside,placed p site,
    rows ref.source.obj site.sec.val,?_,site.relocation,site.recorded,
    ref.source.index,symbolIndex site,ref.source.external,ref.source.row,?_,ref.source.maps⟩
  · intro sec table read
    by_cases valid : sec.val < ref.source.obj.sections.val.length
    · exact ⟨_,decoded sec valid table read⟩
    · exact extra sec (by omega) table read
  · obtain ⟨table,atTable⟩ := site.available
    exact decoded _ inside table atTable
  · simpa [alloc.vec.Vec.deref] using ref.source.atRow

theorem serialPC32 {diagnostics result after back}
    (p : Strict inputs) (tables : Consistent res inputs) (site : PC32 ref rows)
    (ran : diagnose_live_undefined .alone diagnostics res inputs = ok (result,after,back))
    (host : Std.Usize.max = 2^64 - 1) (few : res.globals.val.length < 2^32)
    (fewFiles : inputs.files.val.length ≤ 2^32)
    (decoded : ∀ obj ∈ inputs.files.val, Decoded obj (rows obj))
    (extra : Beyond ref.source.obj)
    (small : ∀ obj ∈ inputs.files.val, fileCount rows obj < 2^32)
    (check : checkedPrefix res = true) : ∃ e, result = .Err e := by
  obtain ⟨g,here,rank,undef,strong⟩ := flagged tables ref
  exact serialRefused p.gnu p.final ran host few fewFiles decoded small check here rank undef
    (by intro zero; rw [zero] at strong; exact absurd strong (by decide)) (policy p g)
    (used p site (decoded _ (List.mem_of_getElem? ref.source.atFile)) extra)

#print axioms policy
#print axioms symbolIndex
#print axioms placed
#print axioms used
#print axioms serialPC32
end bald_undefined_diagnose.DriverDiagLive
