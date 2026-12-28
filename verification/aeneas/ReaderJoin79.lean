import DriverReadJoin
import DriverObjectIdBridgeRows
import DriverReadIdentityOrder
import ReaderFlagsObject
import LinkReferenceSystemReader

/-! One selected object at the Stream 79 boundary. Selection recovers a
read of the selected bytes, which can already include name rewrites.
The GNU projection below consumes those bytes. It does not identify them
with an unedited operand or choose an archive member or an origin. -/
open Aeneas Aeneas.Std Result LinkBytes bald_input_parse
namespace LinkReference.Equivalence.ReaderJoin79
open DriverReadJoin DriverProductionRoot.Bald DriverProductionCarry
open DriverObjectIdBridge DriverReadIdentity
open Relr.Elf.Objects (readInfoAs sectionNames FileInfo)
open SystemLink.ReaderFlags
open bald_output_apply_types.bald_input_origin (Origin)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Keep the parser's feature word across the output translation. There
is no cache record on this path, so the conversion of cache IDs is unused. -/
def reader (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ))
    (origin : Origin) : Reader σ (Kept σ) :=
  ⟨par,storage,none,keep (fun _ => ⟨⟨1#u32,by decide⟩⟩),fun _ _ => origin⟩

/-- Generalize the indexing step to a parser with a stronger header
decoder. Use the actual materialized tables, including the shard offsets. -/
theorem indexed {τ : Type} [bald_output_apply_types.Foreign τ] {r : Reader σ τ}
    (laws : Contracts r) {n path b f u} (out : Delivered r n path b f u) (size : b.size < 2^32) :
    ∃ keys, KeysOf (σ := σ) r.storage keys ∧ BaldStage.Indexed (lookOf keys) u b f := by
  obtain ⟨reads,_,d,a,eq,_,run,_,_,proj,_⟩ := out
  subst b
  have valid : r.storage.lld_input_validation = ok false := by
    rw [DriverProductionParse.validation,laws.gnu]
  obtain ⟨metasEq,groups,order,offsets⟩ := metadata r.views a
  subst u
  obtain ⟨keys,hash,metas,paired⟩ := object_rows (u := materialize r.views a)
    laws.wide laws.layouts laws.ids rfl valid (CacheHolds.keyless rfl) (ScanHolds.unscanned rfl)
    size run (DriverProductionCarry.carried r.views a) metasEq groups reads.read
  refine ⟨keys,hash,stampIndexed (u := materialize r.views a)
    ⟨fun _ => Nat.mod_lt _ (by decide : 0 < 16),metas,paired,?_⟩ _ _⟩
  obtain ⟨_,_,_,ob,_⟩ := object_run laws.layouts rfl run reads.read
  obtain ⟨_,length,_,few⟩ := limits ob reads.read size
  obtain ⟨o,ids,record,ct,store,sections,call,gs,perm,bounds⟩ := table_source rfl run
  have count : ct.groups.val.length < 2^32 := by
    have len := paired.length_eq
    rw [groups,gs,List.length_map] at len
    rw [len]
    exact lt_of_le_of_lt (List.length_filter_le _ _) (by simpa [← length] using few)
  have sorted := tables_order laws.ids (store ▸ valid) (by rw [sections]; exact few) count call
  rw [offsets,order,groups,bounds,perm,gs,List.length_map]
  intro sh lt
  obtain ⟨lo,hi,left,right,le,bound,rows⟩ := sorted sh lt
  refine ⟨lo,hi,left,right,le,bound,rows.trans ?_⟩
  apply List.filter_congr
  intro k _
  rw [List.getElem?_map]
  cases ct.groups.val[k]? <;> rfl

/-- Additional input tests beyond selection. Plain sections and no LTO
prefixes are used to produce a present object. The other two tests concern
the section-name directory and agreement of duplicate stack requests. -/
def EligibleBytes (b : ByteArray) : Prop :=
  sectionNames b ≠ 0 ∧ ∀ f, readInfoAs 8 1 b = .ok f →
    DriverProductionParse.ordinary b f = true ∧ Ordinary (headers b f)

/-- The exact successful arm of ParseClaim on one input, plus the
pre-default stack request and the full ELF flags on that same result. -/
structure Joined (r : Reader σ (Kept σ)) (path : String) (b : ByteArray)
    (origin : Origin) (f : FileInfo) (request : Option Bool) (exec : Bool) (flags : Nat)
    (u : BaldStage.Parsed (Kept σ)) : Prop where
  success : (parse r path b).map (stamp r.origin 0) = some u
  delivered : Delivered r 0 path b f u
  indexed : ∃ keys, KeysOf (σ := σ) r.storage keys ∧ BaldStage.Indexed (lookOf keys) u b f
  origin_eq : u.file.origin = origin
  note_eq : ReaderFlags.stack u.file.section_features = request
  exec_eq : (ReaderFlags.stack u.file.section_features).getD false = exec
  flags_eq : u.file.e_flags.val = flags

variable [Quiet σ] [QuietTables σ] [QuietClasses σ]
  {par : bald_par.Par} {storage : bald_input_storage.LinkStorage (σ := σ)} {origin : Origin}

theorem join (laws : Contracts (reader par storage origin)) (cast : ReaderFlags.FlagCast σ)
    {path : String} {b f o} (short : path.toByteArray.size ≤ Std.U32.max)
    (good : ¬ Malformed b f) (old : readInfoAs 8 1 b = .ok f)
    (read : SystemLink.ObjectFile.read path b = .ok o) (x86 : o.machine = .x86)
    (eligible : EligibleBytes b) :
    ∃ u, Joined (reader par storage origin) path b origin f (note o.sections.toList) o.execStack o.flags u := by
  obtain ⟨plain,usual⟩ := eligible.2 f old
  obtain ⟨u,call,out⟩ := direct _ laws 0 ⟨short,old,plain,good⟩
  have small : b.size < 2^32 - 1 := Nat.lt_of_not_le fun huge => good (.huge huge)
  have ids := indexed laws out (by omega)
  have delivered := out
  obtain ⟨_,_,d,a,eq,_,run,_,_,proj,copy,_⟩ := out
  have index := eligible.1
  subst b
  have tables := object_file_reads laws.layouts rfl run copy old
  obtain ⟨seen,exec,flags⟩ := ReaderFlags.object_file_flags laws.layouts cast rfl run tables.read read x86 index usual
  refine ⟨_,by rw [call]; rfl,delivered,ids,rfl,?_,?_,?_⟩
  · rw [proj]; exact seen
  · rw [proj]; exact exec
  · rw [proj]; exact flags

theorem selected (laws : Contracts (reader par storage origin)) (cast : ReaderFlags.FlagCast σ)
    {disk : CoreLink.Files} {args : List String} {p : SystemLink.Meaning.Selection} {file : SystemLink.ObjectFile}
    (asks : AsksSystem disk args p) (required : ¬ Excused p)
    (chosen : file ∈ p.link.source.files) (present : file.bytes.size ≠ 0)
    (short : file.path.toByteArray.size ≤ Std.U32.max) (eligible : EligibleBytes file.bytes) :
    file.bytes.size < 2^32 ∧ BaldStage.Unmarked file.bytes ∧
    ∃ raw f u, Selected file raw f ∧ Joined (reader par storage origin) file.path file.bytes origin f
      (note file.sections.toList) file.execStack file.flags u := by
  obtain ⟨size,marks,raw,f,sel⟩ := selected_read asks required chosen present
  obtain ⟨u,h⟩ := join laws cast short sel.good sel.old sel.read sel.machine eligible
  refine ⟨size,marks,raw,f,u,sel,?_⟩
  rw [sel.sections,sel.stack,sel.flags]
  exact h

#print axioms indexed
#print axioms join
#print axioms selected
end LinkReference.Equivalence.ReaderJoin79
