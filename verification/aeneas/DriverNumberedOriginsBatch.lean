import DriverNumberedOrigins

/-! Use the parser storage, stamped files and policy of the same eager
keyless GNU input. The choice of bucket order, survivor views and
visibility of atomic writes are separate interfaces. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence DriverBindOrigins DriverProductionNames
open DriverProductionRoot (Raw)
open bald_input_parse (Layouts KeysOf lookOf)
namespace DriverNumberedOrigins

variable {σ τ ω ρ K G : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  [bald_output_apply_types.Foreign τ] [bald_resolve_walk.Foreign ω] [bald_resolve_shards.Foreign ρ]
  {r : DriverReadJoin.Reader σ τ} {keys : Keys}
  {keyOf : KeyFn K} {source : Nat → bald_resolve_shards.FileRows (σ := ρ) K}
  {extra : List ReadAt} {order : Order} {alloc : Nat → Option (List G)}

def strict (inputs : bald_resolve_walk.Inputs (σ := ω)) :=
  {inputs with policy := ⟨false,false⟩}

theorem batch_twice {cmd i disk x paths raw} (batch : DriverReadJoin.Batch r cmd i disk x paths raw)
    (small : ∀ item ∈ raw, item.bytes.size < 2^32)
    (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Slice (bald_output_apply_types.bald_input_types.ObjectFile (σ := τ)))
    (ordered : files.val = (raw.map Raw.object).map BaldStage.Parsed.file)
    (occ : DriverBindNumbering.Occurrences) (estimates : Std.Array Std.Usize 16#usize)
    (ahead : Nat → Bool) (enabled exclude : Bool)
    (inputs : bald_resolve_walk.Inputs (σ := ω))
    (storage : bald_resolve_walk.region.Names (σ := ω))
    (pass : DriverProductionNames.check keys (raw.map Raw.object) extra = true)
    {text f j g k}
    (aligned : Aligned occ (raw.map Raw.object) (decoded raw) (strict inputs)
      (region storage ((lookOf keys).route text) exclude 0#u32) keyOf source)
    (ready : Ready ⟨r.storage,files,occ,estimates,ahead⟩ (raw.map Raw.object)
      (region storage ((lookOf keys).route text) exclude 0#u32) order alloc)
    (left : Offer (raw.map Raw.object) (decoded raw) (strict inputs) text f j)
    (right : Offer (raw.map Raw.object) (decoded raw) (strict inputs) text g k)
    (different : (f,j) ≠ (g,k)) :
    Numbered ⟨r.storage,files,occ,estimates,ahead⟩ order alloc enabled (raw.map Raw.object)
      (decoded raw) (strict inputs) (region storage ((lookOf keys).route text) exclude 0#u32)
      keys text f j g k :=
  twice (from_batch batch small) layouts hash ordered pass enabled rfl aligned ready left right different

#print axioms batch_twice
end DriverNumberedOrigins
