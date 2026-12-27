import DriverClashOffersRows
import DriverBoundPairRead
import DriverTwiceBindStages

/-! Two different direct operands of the stripped GNU invocation.
Use both selected objects and both parses, even when the bytes agree. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverClashOffers
open DriverGnuDomain DriverGnuDomain.Clash
open DriverBoundPair (paths provider)
open DriverProductionCarry (Kept)
open DriverProductionRoot (Raw)
open DriverProductionRoot.Bald (stamp)
open DriverBindTables (walk walkFile)
open DriverBindOrigins (Offer decoded)
open LinkShared (second)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem domain : Domain files (argv true paths) := member
theorem eligible : DriverReadJoin.Ready files paths := DriverReadJoin.ready .repeated

theorem selectedAt (n : Nat) (lt : n < paths.length) :
    ∃ u, choice.files.toList[n]? = some u ∧ files.read paths[n] = some second ∧
      SystemLink.ObjectFile.read paths[n] second = .ok u ∧
      (DriverTwiceBind.ordered choice)[n]? = some [⟨"f",1,.regular false⟩] := by
  rw [DriverTwicePair.retained.1,← DriverTwiceBind.pairRows,DriverTwicePair.observed]
  match n with
  | 0 => exact ⟨a,rfl,rfl,read_a,rfl⟩
  | 1 => exact ⟨SystemExample.b,rfl,rfl,SystemExample.read_b,rfl⟩
  | n+2 => simp [paths] at lt

private theorem bytesOfRead {p b u} (h : SystemLink.ObjectFile.read p b = .ok u) :
    u.path = p ∧ u.bytes = b := by
  unfold SystemLink.ObjectFile.read CoreLink.label at h
  cases e : SystemLink.ObjectFile.decode b with
  | error msg => rw [e] at h; cases h
  | ok f =>
    rw [e] at h
    change Except.ok _ = Except.ok u at h
    cases Except.ok.inj h
    exact ⟨rfl,rfl⟩

variable {σ : Type} [Foreign σ] [Calls σ] {r : DriverReadJoin.Reader σ (Kept σ)}
  {cmd i x} {raw : List (Raw (DriverBindTables.Object σ))}
  {us : Slice (DriverBindTables.Object σ)}

theorem small (read : DriverReadJoin.Batch r cmd i files x paths raw) :
    ∀ item ∈ raw, item.bytes.size < 2^32 := by
  intro item mem
  have eq : raw.map Raw.bytes = [second,second] := Option.some.inj read.diskBytes.symm
  have h := List.mem_map_of_mem (f := Raw.bytes) mem
  rw [eq] at h
  have same : item.bytes = second := by simpa using h
  rw [same]
  decide +kernel

/-- Exact spelling and fields from the corresponding selected input.
Each witness includes its own path-specific parse and stamp. -/
theorem occurrence (laws : DriverReadJoin.Contracts r)
    (read : DriverReadJoin.Batch r cmd i files x paths raw) (val : us.val = raw.map Raw.object)
    (n : Nat) (lt : n < paths.length) :
    (∀ text, Offer (raw.map Raw.object) (decoded raw) (walk us) text n 1 ↔ [102] = text) ∧
    ∃ obj v y, choice.files.toList[n]? = some obj ∧ obj.path = paths[n] ∧ obj.bytes = second ∧
      DriverReadJoin.parse r obj.path obj.bytes = some v ∧
      raw[n]? = some ⟨obj.path,obj.bytes,stamp r.origin n v⟩ ∧
      (walk us).files.val[n]? = some (walkFile (stamp r.origin n v)) ∧
      (walkFile (stamp r.origin n v)).symbols.val[1]? = some y ∧
      y.st_info.val = 16 ∧ y.st_shndx.val = 1 ∧
      BaldStage.text v.file.strtab y.st_name.val = [102] := by
  obtain ⟨obj,chosen,src,opened,_⟩ := selectedAt n lt
  obtain ⟨path,data⟩ := bytesOfRead opened
  obtain ⟨f,h⟩ := DriverBoundPair.callee
  have row : f.symbols[1]? = some provider := by rw [← Array.getElem?_toList,h.symbols]; rfl
  obtain ⟨header,home,_⟩ := h.text
  obtain ⟨iff_,u,y,get,file,slot,binding,sect,spell⟩ := atRow laws domain read val lt src h.read
    row (by decide) (by decide) (by decide) ⟨header,home⟩
  obtain ⟨b,w,disk,call,at_⟩ := (DriverProductionRoot.expand_iff.mp read.run).2 n lt
  have eq := Option.some.inj (disk.symm.trans src)
  subst b
  change (DriverReadJoin.parse r paths[n] second).map (stamp r.origin n) = some w at call
  obtain ⟨v,parse,rfl⟩ := Option.map_eq_some_iff.mp call
  have same := congrArg Raw.object (Option.some.inj (get.symm.trans at_))
  change u = stamp r.origin n v at same
  subst u
  refine ⟨iff_,obj,v,y,chosen,path,data,?_,?_,file,slot,binding,sect,spell⟩
  · rw [path,data]; exact parse
  · rw [path,data]; exact get

/-- Every regular strong claim in the selected rows denotes a surviving
translated offer with that symbol number and that UTF-8 spelling. -/
theorem selectedOffer (laws : DriverReadJoin.Contracts r)
    (read : DriverReadJoin.Batch r cmd i files x paths raw) (val : us.val = raw.map Raw.object)
    {n os j nm} (at_ : (DriverTwiceBind.ordered choice)[n]? = some os)
    (claim : (⟨nm,j,.regular false⟩ : CoreLink.Offer SystemLink.Claim) ∈ os) :
    Offer (raw.map Raw.object) (decoded raw) (walk us) (nm.toUTF8.data.toList.map UInt8.toNat) n j := by
  have lt : n < paths.length := by
    rw [← DriverTwiceBind.pairRows,DriverTwicePair.observed] at at_
    exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨_,_,_,_,ordered⟩ := selectedAt n lt
  cases Option.some.inj (ordered.symm.trans at_)
  have eq := List.mem_singleton.mp claim
  cases eq
  exact ((occurrence laws read val n lt).1 _).mpr (by decide +kernel)

theorem altered (laws : DriverReadJoin.Contracts r)
    (read : DriverReadJoin.Batch r cmd i files x paths raw) (val : us.val = raw.map Raw.object)
    (n : Nat) (lt : n < paths.length) :
    ¬ Offer (raw.map Raw.object) (decoded raw) (walk us) [103] n 1 := by
  rw [(occurrence laws read val n lt).1]
  decide

#print axioms domain
#print axioms selectedAt
#print axioms selectedOffer
#print axioms eligible
#print axioms small
#print axioms occurrence
#print axioms altered
end LinkReference.Equivalence.DriverClashOffers
