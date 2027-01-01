import ReaderJoin79Controls
import ObjectMeans
import ObjectWitness

/-! Bald's parser, on the bytes of an object that a command selects, returns what the claim about a whole link reads there. This
is for every object without GCC's intermediate code, also with compressed sections. `ReaderJoin79` asks for more, and gets the
flags of the file and the request about the stack as well. -/
open Aeneas Aeneas.Std Result LinkBytes ParseReturns bald_input_parse
namespace LinkReference.Equivalence.ReaderWhole
open DriverReadJoin DriverProductionRoot DriverProductionRoot.Bald DriverProductionCarry DriverObjectIdBridge ReaderJoin79
open DriverProductionParse (noIR)
open Relr.Elf.Objects (readInfoAs FileInfo)
open BaldStage (SameObject)
open bald_output_apply_types.bald_input_origin (Origin)

section
variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ] [QuietTables σ] [QuietClasses σ] [QuietContents σ]

section
variable {τ : Type} [bald_output_apply_types.Foreign τ]

/-- The parser returns an object for each file that the reference reads and that isn't malformed. -/
theorem returned {r : Reader σ τ} (laws : Contracts r) (nm : Str) {d : Slice Std.U8} {f : FileInfo}
    (old : readInfoAs 8 1 (bytes d.val) = .ok f) (good : ¬Malformed (bytes d.val) f) (code : noIR (bytes d.val) f = true) :
    ∃ a, object_file r.par r.storage nm d (options r) = ok (.Ok (some a)) ∧ a.data = d ∧ a.cache_record = none := by
  have valid : r.storage.lld_input_validation = ok false := by rw [DriverProductionParse.validation,laws.gnu]
  have small : d.val.length < 2^32 := by
    have : (bytes d.val).size < 2^32 - 1 := Nat.lt_of_not_le fun huge => good (.huge huge)
    rw [bytes_size] at this
    omega
  have roomy : d.val.length * d.val.length ≤ Std.Usize.max := by
    have : d.val.length * d.val.length ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    simp [Std.Usize.max,Std.Usize.numBits,laws.wide]
    omega
  obtain ⟨o,run⟩ := object_accepts laws.layouts laws.relas laws.ids (par := r.par) (storage := r.storage) (nm := nm) (d := d) (options := options r) rfl valid roomy
    (fun asked there => keyless_rows rfl asked there) laws.blames old good
  obtain ⟨a,rfl,_,data,_,_,_,empty⟩ := DriverProductionParse.present laws.layouts rfl rfl old code (DriverProductionParse.unmarked good) run
  exact ⟨a,run,data,empty⟩

/-- What the driver gets for such a file, with its rows. -/
theorem delivered {r : Reader σ τ} (laws : Contracts r) (n : Nat) {path : String} {b : ByteArray} {f : FileInfo} (short : path.toByteArray.size ≤ Std.U32.max)
    (old : readInfoAs 8 1 b = .ok f) (good : ¬Malformed b f) (code : noIR b f = true) :
    ∃ u, (parse r path b).map (stamp r.origin n) = some u ∧ Delivered r n path b f u := by
  have small : b.size < 2^32 - 1 := Nat.lt_of_not_le fun huge => good (.huge huge)
  have fits : b.size ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,laws.wide]; omega
  have eq : bytes (input b fits).val = b := by
    have same : (b.data.toList.map fun x => (⟨x.toBitVec⟩ : Std.U8)).map LinkBytes.raw = b.data.toList := by
      simp only [List.map_map]
      exact List.map_id _
    rw [show (input b fits).val = b.data.toList.map fun x => ⟨x.toBitVec⟩ from Slice.from_val _ _,bytes,same]
    apply ByteArray.ext
    simp
  generalize input b fits = d at eq
  subst eq
  obtain ⟨a,run,data,empty⟩ := returned laws (toStr path short) old good code
  have valid : r.storage.lld_input_validation = ok false := by rw [DriverProductionParse.validation,laws.gnu]
  have bit := DriverProductionParse.bitcode_false old
  have call : parse r path (bytes d.val) = some (materialize r.views a) := by
    rw [parse,dite_eq_left short,dite_eq_left fits,input_eq,DriverProductionMaterialize.probe_result _ _ _ _ _ bit valid]
    exact DriverProductionMaterialize.direct_iff.mpr ⟨a,run,rfl⟩
  have marks := DriverProductionParse.unmarked good
  have side := DriverProductionCarry.beside laws.layouts rfl valid run old
  have reads := object_file_relocations laws.layouts laws.relas rfl valid marks run (DriverProductionCarry.carried r.views a) side old
  have carried := DriverProductionCarry.carried r.views a
  refine ⟨_,by rw [call]; rfl,stampReads reads _ _,short,d,a,rfl,bit,run,empty,data,rfl,?_,side,?_⟩
  · exact ⟨carried.data,carried.sections,carried.shstrtab,carried.symbols,carried.strtab,carried.shndx_ext,carried.first_global⟩
  · intro i x here loaded
    obtain ⟨t,found,slot,rows,get⟩ := DriverProductionCarry.loaded_rows laws.layouts rfl valid run old here loaded
    exact ⟨t,found,slot,rows,get⟩

/-- **Bald reads a selected object as the claim does.** The parser succeeds on its bytes, and the record has the claim's sections, symbols,
relocations and COMDAT groups. -/
theorem parsed_means {r : Reader σ τ} (laws : Contracts r) (n : Nat) {disk : CoreLink.Files} {args : List String} {p : SystemLink.Meaning.Selection}
    {file : SystemLink.ObjectFile} (asks : AsksSystem disk args p) (required : ¬ Excused p) (chosen : file ∈ p.link.source.files)
    (present : file.bytes.size ≠ 0) (short : file.path.toByteArray.size ≤ Std.U32.max)
    (code : ∀ f, readInfoAs 8 1 file.bytes = .ok f → noIR file.bytes f = true) :
    ∃ raw f u keys, Selected file raw f ∧ KeysOf (σ := σ) r.storage keys ∧ (parse r file.path file.bytes).map (stamp r.origin n) = some u ∧
      Delivered r n file.path file.bytes f u ∧ SameObject (lookOf keys) u raw := by
  obtain ⟨size,_,raw,f,sel⟩ := selected_read asks required chosen present
  obtain ⟨u,run,out⟩ := delivered laws n short sel.old sel.good (code f sel.old)
  obtain ⟨keys,hash,tabled⟩ := ReaderJoin79.indexed laws out size
  exact ⟨raw,f,u,keys,sel,hash,run,out,BaldStage.object_means out.1 tabled sel.good sel.read sel.machine⟩

end

/-- The table of section names has a place other than 0 in every object that the claim reads. -/
theorem names_placed {path : String} {b : ByteArray} {o : SystemLink.ObjectFile} (read : SystemLink.ObjectFile.read path b = .ok o)
    (x86 : o.machine = .x86) : Relr.Elf.Objects.sectionNames b ≠ 0 := by
  have ok := SystemLink.label_ok read
  cases h : SystemLink.ObjectFile.decode b with
  | error => rw [h] at ok; cases ok
  | ok raw =>
    rw [h] at ok
    cases Except.ok.inj ok
    obtain ⟨f,names,info,named,strings,_⟩ := SystemLink.Reader.decode_fields h x86
    intro zero
    rw [zero] at named
    have tables := Short.readInfo_tables info
    have index : names.index = 0 := by
      rw [tables.sections,Array.getElem?_map,Option.map_eq_some_iff] at named
      obtain ⟨j,at_,rfl⟩ := named
      obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
      simp [Short.row,Relr.Elf.Format.readSection]
    rcases tables.extents names (Array.mem_of_getElem? named) with ⟨_,none_⟩ | ⟨some_,_⟩
    · omega
    · exact some_ index

/-- The ELF flags and the request about the stack agree too, if the object doesn't contradict itself about the stack. -/
theorem flags_mean {par : bald_par.Par} {storage : bald_input_storage.LinkStorage (σ := σ)} {origin : Origin}
    (laws : Contracts (reader par storage origin)) {disk : CoreLink.Files} {args : List String}
    {p : SystemLink.Meaning.Selection} {file : SystemLink.ObjectFile} (asks : AsksSystem disk args p) (required : ¬ Excused p)
    (chosen : file ∈ p.link.source.files) (present : file.bytes.size ≠ 0) (short : file.path.toByteArray.size ≤ Std.U32.max)
    (code : ∀ f, readInfoAs 8 1 file.bytes = .ok f → noIR file.bytes f = true)
    (one : ∀ f, readInfoAs 8 1 file.bytes = .ok f → SystemLink.ReaderFlags.Ordinary (SystemLink.ReaderFlags.headers file.bytes f)) :
    ∃ u, (parse (reader par storage origin) file.path file.bytes).map (stamp (reader par storage origin).origin 0) = some u ∧
      (ReaderFlags.stack u.file.section_features).getD false = file.execStack ∧ u.file.e_flags.val = file.flags := by
  obtain ⟨raw,f,u,_,sel,_,run,out,_⟩ := parsed_means laws 0 asks required chosen present short code
  obtain ⟨_,_,d,a,eq,_,ran,_,_,proj,copy,_⟩ := out
  have index := names_placed sel.read sel.machine
  have usual := one f sel.old
  have old := sel.old
  have read := sel.read
  generalize file.bytes = b at *
  subst b
  obtain ⟨_,exec,flags⟩ := ReaderFlags.object_file_flags laws.layouts (ReaderFlags.Layouts.flags laws.layouts) rfl ran old read sel.machine index usual
  refine ⟨u,run,?_,?_⟩
  · rw [proj,sel.stack]; exact exec
  · rw [proj,sel.flags]; exact flags

end

open Model (World)
open scoped Model
open DriverPCNumber.Examples DriverPositiveExample.PC in
/-- The first object of a link of two, in the world of `ObjectModel`, where every function of another crate returns. -/
theorem caller_means (wide : System.Platform.numBits = 64) (par : bald_par.Par) (origin : Origin) :
    ∃ raw u keys, SystemLink.ObjectFile.read src.path src.bytes = .ok raw ∧
      (parse (reader (σ := World) par Sample.storage origin) src.path src.bytes).map (stamp (fun _ _ => origin) 0) = some u ∧
      SameObject (lookOf keys) u raw := by
  have := Model.quiet
  have : QuietTables World := ⟨Sample.quiet_tables.slot⟩
  have : QuietClasses World := ⟨Sample.quiet_classes.hinter,Sample.quiet_classes.threads⟩
  have : QuietContents World := ⟨Sample.quiet_contents.zlib,Sample.quiet_contents.zstd,Sample.quiet_contents.listed,Sample.quiet_contents.text,
    Sample.quiet_contents.workers,Sample.quiet_contents.retain⟩
  have path : src.path = "a.o" := by kernel_rfl
  have data : src.bytes = first := (show src.bytes = DriverPositiveExample.PC.one by kernel_rfl).trans one_is
  obtain ⟨raw,_,u,keys,sel,_,ran,_,same⟩ := parsed_means (Model.contracts wide par origin) 0 asked unexcused
    (Array.mem_of_getElem? srcAt) (by rw [data,← one_is,one_size]; decide) (by rw [path,Std.U32.max_eq]; decide +kernel)
    (fun f old => by
      rw [data] at old ⊢
      have h : (match readInfoAs 8 1 first with | .ok g => noIR first g | .error _ => true) = true := by decide +kernel
      rw [old] at h
      exact h)
  exact ⟨raw,u,keys,sel.read,ran,same⟩

open DriverPCNumber.Examples DriverPositiveExample.PC in
/-- The same object has no flags and asks for no executable stack. -/
theorem caller_flags (wide : System.Platform.numBits = 64) (par : bald_par.Par) (origin : Origin) :
    ∃ u, (parse (reader (σ := World) par Sample.storage origin) src.path src.bytes).map (stamp (fun _ _ => origin) 0) = some u ∧
      (ReaderFlags.stack u.file.section_features).getD false = src.execStack ∧ u.file.e_flags.val = src.flags := by
  have := Model.quiet
  have : QuietTables World := ⟨Sample.quiet_tables.slot⟩
  have : QuietClasses World := ⟨Sample.quiet_classes.hinter,Sample.quiet_classes.threads⟩
  have : QuietContents World := ⟨Sample.quiet_contents.zlib,Sample.quiet_contents.zstd,Sample.quiet_contents.listed,Sample.quiet_contents.text,
    Sample.quiet_contents.workers,Sample.quiet_contents.retain⟩
  have path : src.path = "a.o" := by kernel_rfl
  have data : src.bytes = first := (show src.bytes = DriverPositiveExample.PC.one by kernel_rfl).trans one_is
  obtain ⟨index,rows⟩ := Controls.eligible (b := first) (by decide +kernel)
  refine flags_mean (Model.contracts wide par origin) asked unexcused
    (Array.mem_of_getElem? srcAt) (by rw [data,← one_is,one_size]; decide) (by rw [path,Std.U32.max_eq]; decide +kernel)
    (fun f old => ?_) (fun f old => ?_) <;> rw [data] at old ⊢
  · exact (Bool.and_eq_true_iff.mp (rows f old).1).2
  · exact (rows f old).2

#print axioms returned
#print axioms delivered
#print axioms parsed_means
#print axioms names_placed
#print axioms flags_mean
#print axioms caller_means
#print axioms caller_flags
end LinkReference.Equivalence.ReaderWhole
