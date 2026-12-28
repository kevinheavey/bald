import IfuncShares

/-! The write shared by the two passes of canonicalize. A script edge may
discover a new name, but cannot replace an existing canonical address. -/
open Aeneas Aeneas.Std Result bald_layout_ifunc_aliases
namespace IfuncSlots
open MapLooks
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable IpltSlotId)

theorem assigned (t : IpltTable) (flags : Slice Std.U8) (g : bald_input_types.GlobalId)
    (s : IpltSlotId) (replace : Bool) (inside : g.val < flags.val.length) :
    ∃ fresh u f, assign t flags g s replace = ok (fresh,u,f) ∧
      (fresh = true ↔ GotTarget.Global g ∉ t.canonical.keys) ∧
      u.keys = t.keys ∧ u.resolver_words = t.resolver_words ∧
      (∀ k, k ∈ u.canonical.keys ↔ k ∈ t.canonical.keys ∨ k = .Global g) ∧
      (∀ k, look u.slots k = if k = .Global g ∧ (fresh || replace) then some s else look t.slots k) ∧
      f.val = if fresh || replace then flags.val.set g.val (flags.val[g.val] &&& ~~~16#u8) else flags.val := by
  let k := GotTarget.Global g
  have put := std.collections.hash.set.HashSet.insert.spec bald_got_key.GotTarget.Insts.CoreCmpEq t.canonical k (fun y => target_eq y k)
  obtain ⟨more,insert,now,_⟩ := inserted bald_got_key.GotTarget.Insts.CoreCmpEq t.slots k s (target_eq k)
    (S := rustc_hash.FxBuildHasher) (H := rustc_hash.FxHasher)
    (b := bald_got_key.GotTarget.Insts.CoreHashHash) (c := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
  have small : (UScalar.cast .Usize g : Std.Usize).val = g.val := GotTables.wide g
  obtain ⟨x,read,xv⟩ := Straight.result (Slice.index_usize_spec flags (UScalar.cast .Usize g) (by show _ < flags.val.length; omega))
  obtain ⟨f,write,fv⟩ := Straight.result (Slice.update_spec flags (UScalar.cast .Usize g) (x &&& ~~~16#u8) (by show _ < flags.val.length; omega))
  have bit : bald_reloc_scan.GF_IFUNC = ok 16#u8 := by unfold bald_reloc_scan.GF_IFUNC; rfl
  have written : f.val = flags.val.set g.val (flags.val[g.val] &&& ~~~16#u8) := by
    rw [fv,Slice.set_val_eq,xv]
    simp only [small]
  simp at write written
  unfold assign
  simp only [k] at put insert now
  by_cases old : GotTarget.Global g ∈ t.canonical.keys
  · have stays (j : GotTarget) : (j ∈ t.canonical.keys ∨ j = .Global g) ↔ j ∈ t.canonical.keys :=
      ⟨fun x => x.elim id fun e => e ▸ old,.inl⟩
    cases replace <;>
      simp [GotTarget.global,put,old,insert,bit,lift,uncurry,bald_input_types.GlobalId.index,read,write,now,written,stays]
  · cases replace <;>
      simp [GotTarget.global,put,old,insert,bit,lift,uncurry,bald_input_types.GlobalId.index,read,write,now,written,or_comm]

#print axioms assigned
end IfuncSlots
