import DriverReadJoinBatch
import DriverProductionNamesBind

/-! Use the parser execution that delivered each stamped occurrence.
In particular the metadata being numbered is the metadata of that very
parse, including when a command names the same path twice. -/
open Aeneas Aeneas.Std Result LinkBytes bald_input_parse
namespace LinkReference.Equivalence.DriverBindOrigins
open DriverReadJoin DriverProductionNames
open DriverProductionRoot (Raw)
open Relr.Elf.Objects (FileInfo readInfoAs)

variable {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ] [Calls σ]
  {r : Reader σ τ} {us : List (BaldStage.Parsed τ)} {infos : Nat → FileInfo}

def Given (r : Reader σ τ) (us : List (BaldStage.Parsed τ)) (infos : Nat → FileInfo) : Prop :=
  ∀ (n : Nat) (u : BaldStage.Parsed τ), us[n]? = some u → ∃ path b, Delivered r n path b (infos n) u ∧ b.size < 2^32

/-- Only in-bounds successful reads are used. The other cases provide a
total index for the spelling theorems. -/
def decoded (raw : List (Raw (BaldStage.Parsed τ))) (n : Nat) : FileInfo :=
  match raw[n]? with
  | none => ⟨#[],0,#[]⟩
  | some item =>
    match readInfoAs 8 1 item.bytes with
    | .ok info => info
    | .error _ => ⟨#[],0,#[]⟩

theorem from_batch {cmd i disk x paths raw} (batch : Batch r cmd i disk x paths raw)
    (small : ∀ item ∈ raw, item.bytes.size < 2^32) :
    Given r (raw.map Raw.object) (decoded raw) := by
  intro n u atU
  have lt := (List.getElem?_eq_some_iff.mp atU).1
  rw [List.length_map] at lt
  have bound : n < paths.length := by rw [← batch.names,List.length_map]; exact lt
  obtain ⟨b,f,v,_,good,atV,given⟩ := batch.each n bound
  rw [List.getElem?_map,atV,Option.map_some] at atU
  cases Option.some.inj atU
  refine ⟨paths[n],b,?_,small _ (List.mem_of_getElem? atV)⟩
  simpa only [decoded,atV,good.2.1] using given

theorem parsed (given : Given r us infos) (n : Nat) (u : BaldStage.Parsed τ) (get : us[n]? = some u) :
    ParsedBy r.storage u (infos n) := by
  obtain ⟨path,b,⟨read,short,d,a,eq,_,run,_,_,stamp,carry,_⟩,size⟩ := given n u get
  refine ⟨r.par,options r,toStr path short,d,a,rfl,CacheHolds.keyless rfl,ScanHolds.unscanned rfl,
    ?_,run,carry,?_,?_⟩
  · rwa [← bytes_size,eq]
  · rw [stamp]
    exact (DriverProductionCarry.metadata r.views a).1
  · rw [eq]; exact read.read

theorem routing {keys : Keys} (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (given : Given r us infos) {n : Nat} {u : BaldStage.Parsed τ} (get : us[n]? = some u) :
    List.Forall₂ (fun m s => m.h.val % 16 = (lookOf keys).route s.name)
      u.file.gsym_meta.val (globals u (infos n)) := by
  obtain ⟨par,opt,nm,d,a,gnu,cache,scan,size,run,carry,convertMeta,read⟩ := parsed given n u get
  have full := object_file_names layouts gnu (DriverObjectIdBridge.lookup_law hash)
    cache scan size run carry convertMeta read
  obtain ⟨len,each⟩ := List.forall₂_iff_get.mp full
  exact List.forall₂_iff_get.mpr ⟨len,fun i h k => (each i h k).2.2⟩

#print axioms from_batch
#print axioms parsed
#print axioms routing
end LinkReference.Equivalence.DriverBindOrigins
