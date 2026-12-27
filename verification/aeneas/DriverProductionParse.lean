import DriverProductionParseScan
import ParsePlain
import WalkScan
import ReaderFile
import BaldStages

/-! The keyless GNU call in parse_object_or_lto, up to object_file's
return. The catalog separates is_bitcode and object_file. Boxing, error
context and the caller's subsequent change of origin are outside this proof. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace LinkReference.Equivalence.DriverProductionParse
open bald_input_parse bald_input_parse_tables ParseReturns
open Relr.Elf.Objects (readInfoAs FileInfo)

/-- Domain restrictions beyond Unfit. Both are tests on reference rows. -/
def ordinary (b : ByteArray) (f : FileInfo) : Bool := plainSections b f && noIR b f

open BaldStage (Unmarked)

theorem unmarked {b f} (sound : ¬Malformed b f) : Unmarked b :=
  ⟨fun h => sound (.marked (.inl h)),fun h => sound (.marked (.inr h))⟩

theorem bitcode_false {d : Slice Std.U8} {f} (read : readInfoAs 8 1 (bytes d.val) = .ok f) :
    bald_input_scan.is_bitcode d = ok false := by
  have total : Returns (bald_input_scan.is_bitcode d) := by
    unfold bald_input_scan.is_bitcode
    through
  obtain ⟨b,h⟩ := total
  rwa [no_bitcode (formal_of read).magic h] at h

variable {σ : Type} [Foreign σ]

/-- The policy bit read by the caller and by relocation and group validation. -/
theorem validation (storage : bald_input_storage.LinkStorage (σ := σ)) :
    storage.lld_input_validation = ok storage.parse.lld.1 := by
  simp only [bald_input_storage.LinkStorage.lld_input_validation,alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,
    core.sync.atomic.AtomicBoolAlign1U8.load,bind_ok]

variable [Calls σ]
open ParseRun

private theorem ident_byte {d : Slice Std.U8} {hs} (headers : HeadersOf d hs)
    {k : Std.Usize} (lt : k.val < 16) {v}
    (get : Std.Array.index_usize hs.ehdr.e_ident k = ok v) :
    Relr.Elf.bytes (bytes d.val) k.val = v.val := by
  obtain ⟨b,at_,is⟩ := Stub.at_byte hs.ehdr.e_ident k lt
  cases same (at_.symm.trans get)
  rw [headers.ehdr.ident,field_field _ _ _ _ _ (by omega),field_field _ _ _ _ _ (by omega),Nat.zero_add,Nat.zero_add] at is
  have inside : k.val < d.val.length := by
    have len := congrArg List.length is
    simp only [Stub.field,List.length_take,List.length_drop,List.length_cons,List.length_nil] at len
    omega
  rw [Stub.single _ _ inside] at is
  rw [byte_at inside,(Stub.byte_eq _ _).mp is]

set_option maxHeartbeats 1200000 in
/-- Recover the object from an arbitrary successful keyless GNU call.
The name test suffices even for Probe. Read both conversion flags from
the same header and follow the actual key through record_tables. -/
theorem present (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f o}
    (gnu : options.lld = false) (keyless : options.cache_key = none)
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) (clean : noIR (bytes d.val) f = true)
    (marks : Unmarked (bytes d.val))
    (h : object_file (σ := σ) par storage nm d options = ok (.Ok o)) :
    ∃ a, o = some a ∧ a.name = nm ∧ a.data = d ∧ a.storage = storage ∧
      a.elf32 = false ∧ a.big_endian = false ∧ a.cache_record = none := by
  have head := (header_of read).1
  have start := head.start
  have count := head.count
  have plain : Plain (bytes d.val) := ⟨head.elf64,head.little,head.machine,by omega,by omega⟩
  unfold object_file at h
  peel h with b _b
  skip h with _absent
  iterate 3 peel h with _a _call
  peel h with r parse
  pass h with hs e
  subst e
  have headers := headers_ok layouts plain parse
  peel h with probe _p
  peel h with r scan_
  obtain ⟨r,hs'⟩ := r
  pass h with walk e
  subst e
  obtain ⟨⟨s,rfl⟩,data⟩ := scan_object gnu headers (LinkObjects.tables read) clean scan_
  replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
  obtain ⟨_,h⟩ := h
  peel h with _r _tables
  pass h with t _e
  iterate 2 peel h with _r _call
  pass h with _v _e
  peel h with _r _relocs
  pass h with p _e
  peel h with sf _f
  peel h with i1 first
  peel h with _r _contents
  pass h with dec _e
  peel h with key key_
  have none_ := usable_keyless key_ keyless
  iterate 9 peel h with _r _call
  pass h with ct _e
  peel h with _r _classes
  pass h with c _e
  iterate 7 peel h with _r _call
  peel h with rec stored
  rw [none_] at stored
  have empty : rec = none := by
    unfold record_tables at stored
    peel stored with cf branch
    cases same branch
    exact (same stored).symm
  peel h with i3 last
  iterate 9 peel h with _r _call
  cases same h
  refine ⟨_,rfl,rfl,data.1,rfl,?_,?_,empty⟩
  · rw [data.2] at first
    have eq := ident_byte headers (by simp [bald_elf_types.EI_WIDENED_ELF32]) first
    apply decide_eq_false
    intro narrow
    apply marks.2
    simpa [bald_elf_types.EI_WIDENED_ELF32,narrow,bald_elf_types.ELFCLASS32] using eq
  · rw [data.2] at last
    have eq := ident_byte headers (by simp [bald_elf_types.EI_TRANSCODED_MSB]) last
    apply decide_eq_false
    intro msb
    apply marks.1
    simpa [bald_elf_types.EI_TRANSCODED_MSB,msb,bald_elf_types.ELFDATA2MSB] using eq

variable [Quiet σ] [QuietTables σ] [QuietClasses σ]

/-- The completeness disjunction, with an actual object in the successful
branch. No prior reference read or parser run is required. -/
theorem complete (wide : System.Platform.numBits = 64)
    (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf)
    (ids_ : Ids σ) (blames : Blames σ) {par storage options} {nm : Str} {d : Slice Std.U8}
    (gnu : options.lld = false) (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (keyless : options.cache_key = none)
    (eligible : ∀ f, readInfoAs 8 1 (bytes d.val) = .ok f → ordinary (bytes d.val) f = true) :
    (∃ a, object_file (σ := σ) par storage nm d options = ok (.Ok (some a)) ∧
      a.name = nm ∧ a.data = d ∧ a.storage = storage ∧ a.elf32 = false ∧ a.big_endian = false ∧
      a.cache_record = none) ∨ Unfit (bytes d.val) := by
  by_cases bad : Unfit (bytes d.val)
  · exact .inr bad
  obtain ⟨f,notAll⟩ := not_forall.mp bad
  obtain ⟨read,sound⟩ := Classical.not_imp.mp notAll
  simp only [ordinary,Bool.and_eq_true] at eligible
  obtain ⟨o,run⟩ := (plain_complete wide layouts relas_ ids_ blames (par := par) (nm := nm) (d := d)
    gnu gnu_ keyless (fun g h => (eligible g h).1)).resolve_right bad
  obtain ⟨a,rfl,fields⟩ := present layouts gnu keyless read (eligible f read).2
    (unmarked sound) run
  exact .inl ⟨a,run,fields⟩

/-- Direct, keyless expansion. The cache session itself may be enabled.
The caller checks bitcode before passing these options to object_file.
A later stage may use any Parsed whose fields and rows are carried. -/
theorem probe (wide : System.Platform.numBits = 64)
    (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf)
    (ids_ : Ids σ) (blames : Blames σ) (par) (storage : bald_input_storage.LinkStorage (σ := σ))
    (cache) (nm : Str) {d : Slice Std.U8} {f}
    (gnu : storage.parse.lld.1 = false)
    (read : readInfoAs 8 1 (bytes d.val) = .ok f)
    (eligible : ordinary (bytes d.val) f = true) (sound : ¬Malformed (bytes d.val) f) :
    bald_input_scan.is_bitcode d = ok false ∧ storage.lld_input_validation = ok false ∧
    Unmarked (bytes d.val) ∧ ∃ a,
      object_file (σ := σ) par storage nm d
        { lld := false, cache, lto := .Probe, cache_key := none, prehashed_globals := none } = ok (.Ok (some a)) ∧
      a.name = nm ∧ a.data = d ∧ a.storage = storage ∧ a.elf32 = false ∧ a.big_endian = false ∧
      a.cache_record = none ∧
      ∀ {τ : Type} [bald_output_apply_types.Foreign τ] (u : BaldStage.Parsed τ),
        Carried a u.file → Beside a u.rows → BaldStage.Reads u (bytes d.val) f := by
  have valid : storage.lld_input_validation = ok false := by rw [validation,gnu]
  obtain ⟨a,run,named,data,store,native,little,empty⟩ := (complete wide layouts relas_ ids_ blames
    (par := par) (nm := nm) (d := d)
    (options := { lld := false, cache, lto := .Probe, cache_key := none, prehashed_globals := none })
    rfl valid rfl (by intro g h; rw [read] at h; cases h; exact eligible)).resolve_right
      (fun bad => sound (bad f read))
  refine ⟨bitcode_false read,valid,unmarked sound,a,run,named,data,store,native,little,empty,?_⟩
  intro τ _ u carried beside
  exact object_file_relocations layouts relas_ rfl valid (unmarked sound) run carried beside read

/-- Apply the call to one direct input's path and bytes. The bound on
the path is the domain of Aeneas.toStr. The file bound follows from the
same malformed-size test used for completeness. -/
theorem direct (wide : System.Platform.numBits = 64)
    (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf)
    (ids_ : Ids σ) (blames : Blames σ) (par) (storage : bald_input_storage.LinkStorage (σ := σ))
    (cache) (path : String) (short : path.toByteArray.size ≤ Std.U32.max) (b : ByteArray) {f}
    (gnu : storage.parse.lld.1 = false) (read : readInfoAs 8 1 b = .ok f)
    (eligible : ordinary b f = true) (sound : ¬Malformed b f) :
    ∃ (d : Slice Std.U8) (a : _), bytes d.val = b ∧ bald_input_scan.is_bitcode d = ok false ∧
      object_file (σ := σ) par storage (toStr path short) d
        { lld := false, cache, lto := .Probe, cache_key := none, prehashed_globals := none } =
        ok (.Ok (some a)) ∧ a.cache_record = none ∧ a.data = d ∧
      ∀ {τ : Type} [bald_output_apply_types.Foreign τ] (u : BaldStage.Parsed τ),
        Carried a u.file → Beside a u.rows → BaldStage.Reads u b f := by
  have small : b.size < 2^32 - 1 := Nat.lt_of_not_le fun big => sound (.huge big)
  have fits : b.size ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,wide]; omega
  let xs : List Std.U8 := b.data.toList.map fun x => ⟨x.toBitVec⟩
  let d := Slice.from xs (by simp only [xs,List.length_map,Array.length_toList]; exact fits)
  have eq : bytes d.val = b := by
    have same : xs.map raw = b.data.toList := by
      simp only [xs,List.map_map]
      exact List.map_id _
    rw [show d.val = xs from Slice.from_val _ _,bytes,same]
    apply ByteArray.ext
    simp
  rw [← eq] at read eligible sound
  obtain ⟨bit,_,_,a,run,_,data,_,_,_,empty,reads⟩ :=
    probe wide layouts relas_ ids_ blames par storage cache (toStr path short) gnu read eligible sound
  refine ⟨d,a,eq,bit,run,empty,data,?_⟩
  rw [← eq]
  exact @reads

#print axioms direct
#print axioms bitcode_false
#print axioms validation
#print axioms present
#print axioms complete
#print axioms probe
end LinkReference.Equivalence.DriverProductionParse
