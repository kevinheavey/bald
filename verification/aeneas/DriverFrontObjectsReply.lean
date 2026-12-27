import DriverFrontObjectsInputs
import DriverReadRanksIndexed
import DriverReadJoinControls

/-! A keyless worker on the live disk. Use the translated Probe path
and both setters. In particular the rank write must not conceal a
different object behind the unstamped parser reply. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverFrontObjects
open DriverFrontRoot (names)
open DriverPositiveExample DriverProductionRoot
open DriverReadRanks (Context reader Written)
open DriverReadJoin (Delivered Eligible)
open DriverProductionCarry (materialize)
open Relr.Elf.Objects (FileInfo readInfoAs)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Keys := bald_input_name.NameHashKeys
variable {ρ : Type} [bald_output_apply_types.Foreign ρ]
  (ctx : Context Sample.World ρ)

abbrev workerReader := reader ctx ranks
abbrev tagged (j : Nat) := Bald.stamp (workerReader ctx).origin j

structure Reply (j : Nat) (path : String) (b : ByteArray) (rank : Std.U32)
    (a : Bald.Object ρ) (keys : Keys) : Prop where
  slot : ranks[j]? = some rank
  parsed : DriverReadJoin.parse (workerReader ctx) path b = some a
  read : ∃ f, Eligible path b f ∧
    Delivered (workerReader ctx) j path b f (tagged ctx j a) ∧
    BaldStage.Indexed (lookOf keys) (tagged ctx j a) b f
  written : Written ctx rank path b (tagged ctx j a)

variable {ctx} {j : Nat} {p : String} {b : ByteArray} {rank : Std.U32}
  {a : Bald.Object ρ} {keys : Keys}

theorem Reply.bytes (reply : Reply ctx j p b rank a keys) :
    BaldStage.bytesOf (tagged ctx j a).file.data = b := by
  obtain ⟨_,_,d,_⟩ := reply.read
  exact d.1.bytes

/-- Recover the actual object before the first write. Equality of
stamped outputs alone would lose the old rank. -/
theorem Reply.payload (reply : Reply ctx j p b rank a keys) :
    ∃ (short : p.toByteArray.size ≤ U32.max) (d : Slice Std.U8), ∃ obj native,
      LinkBytes.bytes d.val = b ∧
      object_file ctx.par ctx.storage (toStr p short) d (DriverReadJoin.options (workerReader ctx)) =
        ok (.Ok (some obj)) ∧
      obj.storage = ctx.storage ∧ obj.data = d ∧ obj.cache_record = none ∧
      obj.origin = DriverDirectOrigins.initial native ∧ a = materialize ctx.views obj ∧
      (tagged ctx j a).file.origin =
        ⟨if native then 2147483648#u32 else 0#u32,rank,0#u32⟩ := by
  obtain ⟨short,d,obj,native,mid,tag,eq,bit,_,mode,run,empty,data,query,_⟩ := reply.written
  obtain ⟨_,storage,n',query',old⟩ := DriverDirectOrigins.object_origin run
  cases ParseRun.same (query.symm.trans query')
  subst b
  have fit : (LinkBytes.bytes d.val).size ≤ Usize.max := by
    rw [LinkBytes.bytes_size]; exact d.property
  have found := reply.parsed
  change (workerReader ctx).storage.lld_input_validation = ok false at mode
  have before : DriverReadJoin.parse (workerReader ctx) p (LinkBytes.bytes d.val) =
      some (materialize ctx.views obj) := by
    rw [DriverReadJoin.parse,dite_eq_left short,dite_eq_left fit,DriverReadJoin.input_eq,
      DriverProductionMaterialize.probe_result _ _ _ _ _ bit mode]
    exact DriverProductionMaterialize.direct_iff.mpr ⟨obj,run,rfl⟩
  have same := Option.some.inj (found.symm.trans before)
  refine ⟨short,d,obj,_,rfl,run,storage,data,empty,old,same,?_⟩
  rw [same]
  change (⟨obj.origin.archive_name_len,ranks[j]?.getD 0#u32,obj.origin.extraction_order⟩ :
    bald_output_apply_types.bald_input_origin.Origin) = _
  rw [old,reply.slot]
  rfl

theorem Reply.tables (reply : Reply ctx j p b rank a keys) :
    ∀ f, readInfoAs 8 1 b = .ok f →
      BaldStage.Reads (tagged ctx j a) b f ∧
      BaldStage.Indexed (lookOf keys) (tagged ctx j a) b f := by
  obtain ⟨f,good,d,ids⟩ := reply.read
  intro f' run
  cases Except.ok.inj (good.2.1.symm.trans run)
  exact ⟨d.1,ids⟩

variable (ctx)

/-- No parser success premise. Eligibility and the size bound are
obtained on precisely the disk slot used by this worker. -/
theorem replyAt (wide : System.Platform.numBits = 64) (gnu : ctx.storage.parse.lld.1 = false)
    {strip : Bool} (domain : DriverGnuDomain.Domain PC.files (DriverGnuDomain.argv strip names))
    (idx : DirectInputOrder.Index names) (disk : PC.files.read (names.get idx) = some b)
    (slot : ranks[idx.val]? = some rank) :
    ∃ a keys, KeysOf (σ := Sample.World) ctx.storage keys ∧
      Reply ctx idx.val (names.get idx) b rank a keys := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  obtain ⟨b',f,atDisk,good⟩ := DriverReadJoin.ready .caller idx.val idx.isLt
  have same : b = b' := Option.some.inj (disk.symm.trans atDisk)
  subst b'
  have laws : DriverReadJoin.Contracts (workerReader ctx) :=
    ⟨wide,gnu,Sample.layouts,Sample.relas,Sample.ids,Sample.blames wide⟩
  obtain ⟨u,parsed,got⟩ := DriverReadJoin.direct _ laws idx.val good
  have written := DriverReadRanks.written ctx
    ⟨wide,gnu,Sample.layouts,Sample.relas,Sample.ids,Sample.blames wide⟩ good slot got
  obtain ⟨d,small,_,read,_⟩ :=
    (DriverProductionCommand.operands domain
      (names.get idx) (List.get_mem names idx)).openFile
  have eq := Option.some.inj (disk.symm.trans read)
  subst d
  obtain ⟨ks,hash,ids⟩ := DriverReadRanks.indexed wide written (by omega) good.2.1
  exact ⟨u,ks,hash,slot,parsed,⟨f,good,got,ids⟩,written⟩

#print axioms Reply.payload
#print axioms Reply.bytes
#print axioms Reply.tables
#print axioms replyAt
end LinkReference.Equivalence.DriverFrontObjects
