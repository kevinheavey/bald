import LinkDefiningPolicies

/-! Inspect the result of replaying the physical declaration stream.
Successful resolution rules out a duplicate-strong report. The
returned definition still contains the chosen ID or COMMON payload. -/
open Aeneas Aeneas.Std Result LinkResolve LinkObjects LinkPlan
open Relr.Extracted.Reader LinkReference.Extracted LinkReference.Interleaved
namespace LinkReference.Defining
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def run (lld : Bool) (p : Inputs) (k : Nat) (ds : List Defn) :=
  (if lld then lldReplay else replay) p k ds (false,false,start p.initial)

def resolve (lld : Bool) (r : Request) (j : Job) (p : Inputs) (k : Nat) : Result Cursor := do
  let (ds,_) ← Selection.catalog (Batch.nativeDefinitions r) j.source.input
  run lld p k ds

variable {r : Request} {j : Job} {lld : Bool} {k : Nat} {p : Inputs} {d : Defn} {cur : Cursor}

theorem replayed (ready : prepare r = .ok j) (sound : Sound j.source.input)
    (host : Binding.InMemory r) (p : Inputs) (k : Nat) (plain : lld → Batch.OrdinaryName j k) :
    ∃ cur, resolve lld r j p k = ok cur ∧ cur.2.1 = false ∧
      Returned p k (spec (candidates j.source.input k)) cur := by
  obtain ⟨ds,catalog,source⟩ := Selection.native_catalog ready host
  have fit := Bounded.input (k := k) ready source
  have same := (insensitive ds k).1
  rw [source] at same
  have result := returned p k _ (Selector.installed ds k) (firstKind ds k) (ordinary ready k)
  rw [Selector.effective _ sound,same] at result
  refine ⟨rawAfter p k ds,?_,?_,result⟩
  · rw [resolve,catalog,bind_ok]
    cases lld with
    | false => exact raw_replay p fit
    | true => exact raw_strict p fit source (plain rfl)
  · rw [show (rawAfter p k ds).2.1 = _ from result.collision]
    have count := sound.1 k
    simp only [spec,decide_eq_false_iff_not]
    omega

theorem Returned.common (h : Returned p k (spec (candidates j.source.input k)) cur)
    (win : lookup j.source.input k = some d) (storage : d.sectionId % LinkIndex.stride = inputCommon) :
    ∃ align, cur.2.2.def = .Common (scalar d.size) (scalar align) ∧ cur.2.2.rank = 2#u8 := by
  rw [lookup_oracle] at win
  change (spec (candidates j.source.input k)).winner = some d at win
  have defn := h.selected
  rw [win] at defn
  generalize cur.2.2.def = v, cur.2.2.rank = rank at *
  cases defn with
  | regular x source =>
    rcases source with ⟨zero,_⟩ | raw
    · simp [zero,inputCommon] at storage
    · simp [Winning.physical,storage] at raw
  | common size align => exact ⟨align,rfl,rfl⟩

end LinkReference.Defining
