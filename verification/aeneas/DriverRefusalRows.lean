import DriverRefusalRowsSource
import DriverRefusalRowsSteps
import DriverRefusalRowsReference
import DriverProductionRefusalRoot

/-! The renamed GNU caller at the serial diagnostic boundary. The raw
parser table is read at the section index, then iterated in the diagnostic
type family. No diagnostic result or site is supplied. -/
namespace LinkReference.Equivalence.DriverRefusalRows
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagLive DriverDiagnosticRoom DriverProductionRefusal
open DriverGnuDomain.MissingPair DriverReadJoin
open bald_input_types (ObjectFile GlobalId)
open DriverProductionRoot (Raw Inputs)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {σ τ ρ : Type} [Foreign σ] [Calls σ] [bald_output_apply_types.Foreign τ]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {p : BaldStage.Program τ} {j : Job σ} {r : Reader ρ τ}

/-- Foreign accessor correspondence for an object from the same parser
execution. The lookup law applies to every section and physical table.
It does not postulate successful lookup or prescribe decoded records. -/
structure Mirror (a : Access σ) (raw : bald_input_parse.bald_input_types.ObjectFile (σ := ρ))
    (o : ObjectFile (σ := σ)) : Prop where
  lookup : ∀ i t, bald_input_parse.bald_input_types.ObjectFile.relas_for raw i = ok (.Ok t) →
    ObjectFile.relas_for o i = ok (.Ok (convert a t))
  names : ∀ h ∈ o.sections.val, ∀ spelling : Slice Std.U8,
    BaldStage.text raw.shstrtab h.sh_name.val = spelling.val.map UScalar.val →
    ObjectFile.section_name o h = ok spelling
  validation : bald_input_storage.LinkStorage.lld_input_validation o.storage =
    bald_input_parse.bald_input_storage.LinkStorage.lld_input_validation raw.storage
  machine : o.e_machine.val = Relr.Elf.number (LinkBytes.bytes raw.data.val) 18 2
  class32 : o.elf32 = raw.elf32
  endian : o.big_endian = raw.big_endian

/-- Additional handoff between the two extractions. In particular, a
slot's diagnostic object must use the same relocation storage after
origin stamping. Keep the mask and finite table capacities explicit. -/
structure Handoff (r : Reader ρ τ) (a : Access σ) (p : BaldStage.Program τ) (j : Job σ) : Prop where
  same : Projection p j
  foreign : ∀ k raw o,
    p.files[k]? = some (DriverProductionRoot.Bald.stamp r.origin k
      (bald_input_parse.DriverProductionCarry.materialize r.views raw)) →
    j.args.files.val[k]? = some o → Mirror a raw o
  capacity : ∀ o ∈ j.args.files.val, Short o
  kept : ∃ mask, j.args.discarded.val[0]? = some (some mask) ∧ mask.val[1]? = some false

variable {a : Access σ} {u v : BaldStage.Parsed τ}

omit [Calls σ] in
/-- The two rows and the bound may instead be supplied directly by the
stage binder, without an additional numbering proof in the diagnostic. -/
theorem numbers (same : Projection p j) {entry id provider : GlobalId}
    (shape : p.binding.files = [[entry,id],[provider]]) (left : entry ≠ id)
    (right : provider ≠ id) (bound : (show Std.U32 from id).val < p.binding.globals.length) :
    Numbers j id :=
  ⟨⟨entry,provider,left,right,same.numbers.trans shape⟩,by rw [same.size];exact bound⟩

theorem agreement (src : Source r u) {o : ObjectFile (σ := σ)} (bridge : Mirror a src.raw o) :
    ObjectFile.relas_for o 1#usize = ok (.Ok (convert a src.table)) ∧
    (u.rows 1).map DriverProductionRefusal.relocation = rows a.toIteratorLaws o 1 := by
  have call := bridge.lookup _ _ src.lookup
  refine ⟨call,?_⟩
  rw [src.entriesAt,List.map_map]
  exact ((looked a.toIteratorLaws call).trans (convert_rows a src.table)).symm

omit [Calls σ] in
private theorem fewSections (same : Projection p j) (pair : p.files = [u,v])
    (h : BaldStage.Reads u first caller) (g : BaldStage.Reads v LinkShared.second LinkShared.info₂)
    (obj : ObjectFile (σ := σ)) (mem : obj ∈ j.args.files.val) :
    obj.sections.val.length ≤ 8 := by
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨w,here,_,_,_,secs⟩ := same.slot _ _ at_
  rw [← secs,List.length_map]
  have belongs := List.mem_of_getElem? here
  rw [pair] at belongs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs
  rcases belongs with rfl | rfl
  · rw [h.sections.length_eq]; decide
  · rw [g.sections.length_eq,Array.length_toList,(LinkObjects.tables g.read).1]
    decide +kernel

/-- Exact evidence retained alongside the Hit for the companion binder
and driver proofs. The mapped row is unique, including its signed addend. -/
def Exact (p : BaldStage.Program τ) (id : GlobalId) (h : Hit j) : Prop :=
  RowsAt p h ∧ AtSite p h ∧ h.id = id ∧ h.ref.source.file = 0 ∧ h.site.sec = 1#usize ∧
  h.ref.source.index = 2#u32 ∧ h.site.relocation = DriverProductionRefusal.relocation pc ∧
  h.rows h.ref.source.obj 1 = [DriverProductionRefusal.relocation pc] ∧ p.live 0 1 = true ∧
  ∃ w x, p.files[0]? = some w ∧ w.file.symbols.val[2]? = some x ∧
    BaldStage.text w.file.strtab x.st_name.val = [103] ∧ w.rows 1 = [pc]

/-- Recover the reference atom's original coordinates and the signed
addend, without dropping the symbol or truncating the type. -/
theorem original {id : GlobalId} {h : Hit j} (e : Exact p id h) :
    h.ref.source.file = code.file ∧ h.site.sec.val = code.data.index ∧
    code.data.relocs = #[use] ∧ h.site.relocation.r_offset.val = use.offset ∧
    h.site.relocation.r_info.val = use.symbol * 2^32 + use.code ∧
    h.site.relocation.r_addend.val = use.addend := by
  obtain ⟨_,_,_,file,sec,_,row,_⟩ := e
  rw [file,sec,row]
  exact ⟨site.1.symm,site.2.1.symm,site.2.2.2.1,rfl,rfl,by decide⟩

theorem assemble (handoff : Handoff r a p j) (pair : p.files = [u,v])
    (src : Source r u) (provider : BaldStage.Reads v LinkShared.second LinkShared.info₂)
    {id : GlobalId} (nums : Numbers j id) (strict : Strict j.args)
    (tables : Consistent j.res j.args) (host : Std.Usize.max = 2^64 - 1)
    (few : j.res.globals.val.length < 2^32) (prefixOK : checkedPrefix j.res = true) :
    ∃ h : Hit j, Exact p id h := by
  have same := handoff.same
  have len : j.args.files.val.length = 2 := by rw [same.files,pair];rfl
  have lt : 0 < j.args.files.val.length := by omega
  let o := j.args.files.val[0]'lt
  have file : j.args.files.val[0]? = some o := List.getElem?_eq_getElem lt
  obtain ⟨w,here,_,fg,syms,secs⟩ := same.slot _ _ file
  rw [pair] at here
  have eq : u = w := Option.some.inj here
  subst w
  have start : p.files[0]? = some u := by rw [pair];rfl
  have bridge := handoff.foreign 0 src.raw o (start.trans (congrArg some src.stamped)) file
  obtain ⟨call,matchRows⟩ := agreement src bridge
  have exactRow := exactRows src.read
  have records : rows a.toIteratorLaws o 1 = [DriverProductionRefusal.relocation pc] := by rw [← matchRows,exactRow]; rfl
  obtain ⟨x,atX,info,undef,spelling⟩ := undefinedSymbol src.read src.empty
  have sym : o.symbols.val[2]? = some (symbol x) := by rw [← syms,List.getElem?_map,atX]; rfl
  obtain ⟨ref,f,n,obj,_⟩ := reference nums file (by rw [← fg];exact firstGlobal src.read) sym info undef
  obtain ⟨s,atS,kind⟩ := textAt src.read
  have section_ : o.sections.val[1]? = some (header s) := by rw [← secs,List.getElem?_map,atS];rfl
  have named : ObjectFile.section_name o (header s) = ok textName := by
    apply bridge.names _ (List.mem_of_getElem? section_)
    have tab : u.file.shstrtab = src.raw.shstrtab := congrArg (fun w => w.file.shstrtab) src.stamped
    rw [← tab]
    exact nameAt src.read atS
  obtain ⟨mask,maskAt,clear⟩ := handoff.kept
  have code : (header s).sh_type = 1#u32 := UScalar.eq_of_val_eq kind.kind
  have flags : (header s).sh_flags = 6#u64 := UScalar.eq_of_val_eq kind.flags
  let site : PC32 ref (rows a.toIteratorLaws) := {
    machine := by rw [obj]; apply UScalar.eq_of_val_eq; rw [bridge.machine,src.data]; decide +kernel
    wide := by rw [obj,bridge.class32,src.wide]
    little := by rw [obj,bridge.endian,src.little]
    sec := 1#usize
    header := header s
    atSection := by rw [obj];exact section_
    code := code
    flags := flags
    allocFlag := a.alloc.trans bald_input_parse.loads_flag
    exclude := by rw [a.exclude]; unfold bald_input_parse.bald_elf_types.SHF_EXCLUDE; rfl
    named := by rw [obj];exact named
    validation := by rw [obj,bridge.validation,src.validation]
    classified := classText a
    mask := mask
    atMask := by rw [f];exact maskAt
    clear := clear
    relocation := DriverProductionRefusal.relocation pc
    «within» := by change 3 + 4 ≤ s.sh_size.val; rw [kind.size]; decide
    packed := by rw [n];decide
    decode := extract a
    recorded := by
      rw [obj]
      change DriverProductionRefusal.relocation pc ∈ rows a.toIteratorLaws o 1
      rw [records]
      exact List.mem_cons_self
    available := by rw [obj];exact ⟨_,call⟩ }
  let h : Hit j := ⟨strict,tables,id,ref,_,site,host,few,by omega,
    fun o _ => decoded a.toIteratorLaws o,beyond a.toIteratorLaws _,
    fun b m => room a (handoff.capacity b m) (fewSections same pair src.read provider b m),prefixOK⟩
  have atRows : RowsAt p h := by
    intro w found
    change p.files[ref.source.file]? = some w at found
    rw [f,start] at found
    cases Option.some.inj found
    change (u.rows 1).map DriverProductionRefusal.relocation = rows a.toIteratorLaws ref.source.obj 1
    rw [obj,matchRows]
  exact ⟨h,atRows,atSite same h atRows,rfl,f,rfl,n,rfl,
    by change rows a.toIteratorLaws ref.source.obj 1 = _;rw [obj,records],
    same.kept _ _ _ _ _ file section_ code flags maskAt clear,u,x,start,atX,spelling,exactRow⟩

#print axioms numbers
#print axioms original
#print axioms agreement
#print axioms assemble
end LinkReference.Equivalence.DriverRefusalRows
