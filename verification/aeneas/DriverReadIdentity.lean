import DriverObjectIdBridgeOrdinary
import DriverReadIdentityOrder
import BaldStages

/-! The indexed field of ParseClaim for direct GNU objects. The parse
boundary still has to carry the indicated Rust fields across translations
and use the name keys of its storage. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_input_parse.DriverReadIdentity
open Relr.Elf.Objects (readInfoAs)
open DriverObjectIdBridge
variable {τ : Type} [bald_output_apply_types.Foreign τ]

/-- Field copies between the input and output translations. The group IDs
and offsets are represented by the same underlying words. -/
structure Copies (a : bald_input_types.ObjectFile (σ := Sample.World)) (u : BaldStage.Parsed τ) : Prop where
  tables : Carried a u.file
  metas : u.file.gsym_meta.val = a.gsym_meta.val.map nameRow
  groups : u.file.comdat_groups.val = a.comdat_groups.val.map groupRow
  order : u.file.comdat_order.val = a.comdat_order.val
  offsets : u.file.comdat_offsets.val = a.comdat_offsets.val

/-- The number of emitted group IDs is bounded by the reference section
table. No bound on the sorter input or on an individual shard is assumed. -/
theorem indexed (wide : System.Platform.numBits = 64)
    {u : BaldStage.Parsed τ} {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := Sample.World) storage = ok false)
    (keyless : options.cache_key = none) (unscanned : options.prehashed_globals = none)
    (size : (bytes d.val).size < 2^32)
    (run : object_file (σ := Sample.World) par storage nm d options = ok (.Ok (some a)))
    (copy : Copies a u)
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) :
    ∃ keys, KeysOf (σ := Sample.World) storage keys ∧ BaldStage.Indexed (lookOf keys) u (bytes d.val) f := by
  obtain ⟨keys,hash,routes,metas,paired⟩ := ordinary wide gnu validation keyless unscanned size run
    copy.tables copy.metas copy.groups read
  refine ⟨keys,hash,routes,metas,?_,?_⟩
  · rw [List.forall₂_iff_get] at paired ⊢
    exact ⟨paired.1,fun i l r => (paired.2 i l r).1⟩
  obtain ⟨_,_,_,ob,_⟩ := object_run Sample.layouts gnu run read
  obtain ⟨_,length,_,few⟩ := limits ob read size
  obtain ⟨o,ids,record,ct,store,sections,call,groups,order,offsets⟩ := table_source gnu run
  have count : ct.groups.val.length < 2^32 := by
    have len := paired.length_eq
    rw [copy.groups,groups,List.length_map] at len
    rw [len]
    exact lt_of_le_of_lt (List.length_filter_le _ _) (by simpa [← length] using few)
  have sorted := tables_order Sample.ids (store ▸ validation) (by rw [sections]; exact few) count call
  rw [copy.offsets,copy.order,copy.groups,offsets,order,groups,List.length_map]
  intro sh lt
  obtain ⟨lo,hi,left,right,le,bound,rows⟩ := sorted sh lt
  refine ⟨lo,hi,left,right,le,bound,rows.trans ?_⟩
  apply List.filter_congr
  intro k _
  rw [List.getElem?_map]
  cases ct.groups.val[k]? <;> rfl

/-- A successful stage call was this standalone parser run on these bytes.
The storage can vary provided it yields the stage's lookup. -/
def Direct (look : BaldStage.Lookup) (b : ByteArray) (u : BaldStage.Parsed τ) : Prop :=
  ∃ par storage options nm d a keys, b = bytes d.val ∧
    object_file (σ := Sample.World) par storage nm d options = ok (.Ok (some a)) ∧
    options.lld = false ∧ bald_input_storage.LinkStorage.lld_input_validation (σ := Sample.World) storage = ok false ∧
    options.cache_key = none ∧ options.prehashed_globals = none ∧ Copies a u ∧
    KeysOf (σ := Sample.World) storage keys ∧ look = lookOf keys

/-- Exactly the indexed obligation for a stage whose successful calls
are direct objects. Neither completeness nor origin is required here. -/
theorem parse_indexed (wide : System.Platform.numBits = 64) (s : BaldStage.Stages τ)
    (direct : ∀ b u, s.parse b = some u → Direct s.look b.1 u) :
    ∀ b u f, b.1.size < 2^32 → s.parse b = some u → readInfoAs 8 1 b.1 = .ok f →
      BaldStage.Indexed s.look u b.1 f := by
  intro b u f size parsed read
  obtain ⟨_,_,_,_,_,_,keys,bytes_,run,gnu,validation,keyless,unscanned,copy,hash,look⟩ := direct b u parsed
  rw [bytes_] at size read ⊢
  obtain ⟨other,hash',result⟩ := indexed wide gnu validation keyless unscanned size run copy read
  obtain ⟨_,_,a,b,c⟩ := hash
  obtain ⟨_,_,a',b',c'⟩ := hash'
  cases ParseRun.same (a.symm.trans a')
  cases ParseRun.same (b.symm.trans b')
  cases ParseRun.same (c.symm.trans c')
  rwa [look]

#print axioms indexed
#print axioms parse_indexed
end bald_input_parse.DriverReadIdentity
