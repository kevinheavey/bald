import DriverBindNumbering
import DriverProductionNamesBind

/-! Apply the spelling theorem at the position returned by the serial
collection. The occurrence walk still supplies its row correspondence.
The table law, initial emptiness, keyed prefix, file count, call and output
table now come from the caller and the ShardNames projection. -/
open Aeneas Aeneas.Std Result
open bald_resolve_names (Spot Name spots)
open DriverProductionNames
open BaldStage (Parsed)
open bald_input_parse
namespace DriverBindNumbering

variable {σ τ : Type} [Foreign σ] [Calls σ] [bald_output_apply_types.Foreign τ]

theorem reached {storage} {keys : Keys} (layouts : Layouts σ) (hash : KeysOf (σ := σ) storage keys)
    {us : List (Parsed τ)} {infos : Nat → Relr.Elf.Objects.FileInfo}
    (parsed : ∀ (i : Nat) u, us[i]? = some u → ParsedBy storage u (infos i))
    (files : Slice (bald_output_apply_types.bald_input_types.ObjectFile (σ := τ)))
    (order : files.val = us.map Parsed.file)
    (phase : Phase1) (keyless : phase.keyed = none) (ahead : Nat → Bool)
    {rows} (ran : numbered 1 storage files phase ahead = some rows)
    {s : Nat} (hs : s < 16) {indexAt : Spot → Nat} {span : Nat → Nat × Nat}
    (walk : Reads (symbols phase s (ahead s)) span (identityAt us indexAt))
    (few : ∀ names : List Name, names.Nodup →
      (∀ x ∈ names, ∃ p ∈ spots span us.length, identityAt us indexAt p = some x) → names.length < 2^32)
    {extra : List ReadAt} {r : ReadAt}
    (pass : check keys us extra = true) (asked : r ∈ us.flatMap reads ++ extra)
    (small : (spelling r).length < 2^32) :
    ∃ n t w, rows[s]? = some ((0#u32,n,t),w) ∧ n.val ≤ 2^28 ∧
      Answer us infos indexAt (spots span us.length) (lookup t) w.got keys r := by
  obtain ⟨cap,n,t,w,_,call,bound,pos⟩ := (ordered storage files phase ahead keyless ran).2 s hs
  have len : files.len.val = us.length := by simp [order]
  refine ⟨n,t,w,pos,bound,?_⟩
  rw [← len]
  exact numbered_lookup layouts hash parsed (listed walk) finds
    (by simpa only [len,show (0#u32 : Std.U32).val = 0 by rfl,Nat.zero_add] using few)
    (fun _ => rfl) call pass asked small

#print axioms reached
end DriverBindNumbering
