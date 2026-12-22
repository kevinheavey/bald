import LinkResolverGlobal
import LinkStorageBlock

/-! Read the actual assigned slot after packing a whole COMMON block.
Every address comes from the translated allocation and assignment
loops. The final resolver keeps that address in both modes. -/
open Aeneas Aeneas.Std Result Relr.Dynamic.Place Relr.Extracted.Reader
open LinkObjects LinkReference.Packing LinkReference.Storage
open LinkResolve (Common)
namespace LinkReference.Resolver
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem block_read {r : Request} {j : Job} (ready : prepare r = .ok j)
    {allocated : List Common}
    (merged : Selection.allocate (LinkResolve.unmasked j.source.input) = ok allocated)
    (cs : List Common) (kept : cs ⊆ allocated)
    (id : Index) (v : Values)
    (ids : (cs.map (fun c => id c.defn.sectionId)).Nodup)
    (inside : ∀ c ∈ cs, (id c.defn.sectionId).val < v.val.length)
    (b x : Std.U64) (multiple : ∀ c ∈ cs, c.alignment ∣ b.val)
    (space : cs.length ≤ Std.Usize.max)
    (fits : finish (b.val+x.val) (cs.map (commonPart j.options)) [] < bound) :
    ∃ os y z w, CommonPack.pack_checked (block id cs space) x (.from [] (by simp)) = ok (some (y,z),os) ∧
      CommonPack.assign_values v b os.slice = ok w ∧
      ∀ p ∈ place (b.val+x.val) (cs.map (commonPart j.options)) [],
        ∀ (mode : GlobalValue.Mode) (l : LinkPlan.Layout) (word : Binding.Bytes) (emit : Bool),
        (do
          let i := id p.part.block.id
          let old ← _root_.Slots.bald_resolve_types.GlobalValues.impl.get ⟨w⟩ i
          run mode r j l word (scalar i.val) old emit
            (.Common (scalar p.part.size) (scalar p.part.alignment))) =
          ok (scalar p.addr,scalar p.part.size) := by
  obtain ⟨os,y,z,w,pack,assign,values⟩ := block_values ready merged cs kept id v ids inside b x multiple space fits
  refine ⟨os,y,z,w,pack,assign,?_⟩
  intro p mem mode l word emit
  obtain ⟨a,slot,addr⟩ := values p mem
  have eq : (scalar p.addr : Std.U64) = a := by
    rw [← addr]
    exact UScalar.eq_of_val_eq ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt a.hmax))
  simp only [slot,bind_ok,run,common_read,eq]

end LinkReference.Resolver
