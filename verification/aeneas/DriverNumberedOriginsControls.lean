import DriverNumberedOriginsTables
import DriverBindNumberingOne
import Batteries.Tactic.OpenPrivate

/-! Execute the sixteen actual shard calls, including two live shards.
Separately check the adapter on a proved nonempty return and reject a
stale walk index and stale high word. -/
open Aeneas Aeneas.Std Result
open DriverBindNumbering
namespace DriverNumberedOrigins.Controls

private def items (sym len : Std.U32) :
    Slice bald_resolve_shards.bald_resolve_occ.Occ :=
  Slice.from [⟨0#u32,1#u32,(9#u64,id)⟩,⟨sym,len,(12#u64,id)⟩] (by scalar_tac)

private def ends : Std.Array Std.U32 17#usize :=
  Array.make 17#usize (0#u32 :: 1#u32 :: List.replicate 15 2#u32) (by simp)

private def scan (len : Std.U32) (mask : Std.U16) : Scan Unit Unit where
  storage := ()
  files := .from [(),()] (by scalar_tac)
  occ := ⟨.from [(items 1#u32 2#u32,ends),(items 2#u32 len,ends)] (by scalar_tac),
    .from [alloc.vec.Vec.new _,alloc.vec.Vec.new _] (by scalar_tac),
    .from [3#u16,mask] (by scalar_tac)⟩
  estimates := Array.make 16#usize ((List.range 16).map index) (by simp)
  ahead := fun _ => false

private def observe (len : Std.U32) (mask : Std.U16) (s : Nat) :
    Option (Nat × Nat × Option Nat × Option Nat × Option Nat) := do
  let rs ← (scan len mask).run
  let ((_,n,t),w) ← rs[s]?
  return (t.reserve.val,n.val,lookup t (12#u64,2#u32),w.got (0,0),w.got (1,0))

#guard observe 2#u32 3#u16 1 == some (1,1,some 0,some 0,some 0)
#guard observe 3#u32 3#u16 1 == some (1,2,some 0,some 0,some 1)
#guard observe 2#u32 1#u16 1 == some (1,1,some 0,some 0,none)
#guard observe 2#u32 3#u16 0 == some (0,1,none,some 0,some 0)
#guard observe 2#u32 3#u16 16 == none

open private DriverBindNumbering.seed DriverBindNumbering.empty DriverBindNumbering.inserted
  DriverBindNumbering.written DriverBindNumbering.one_run from DriverBindNumberingOne
open DriverBindNumbering

/-- Even an arbitrary bucket permutation of the nonempty serial result
has the local number stored by the cursor, and its entry rebases to 11. -/
theorem reached (order : Order) :
    let r := project order 0 ((0#u32,1#u32,DriverBindNumbering.inserted),DriverBindNumbering.written)
    bald_resolve_names.number.number_names (callbacks DriverBindNumbering.seed) shardNames initial DriverBindNumbering.empty 1#usize 0#u32 =
      ok (1#u32,DriverBindNumbering.written,DriverBindNumbering.inserted) ∧ DriverBindRegions.Local r ∧
    ∃ e ∈ r.2.2, (e.confirm,e.name_len) = (12#u64,2#u32) ∧ DriverBindNumbering.written.got (0,0) = some e.global_index.val ∧
      (DriverBindRegions.shift 11#u32 e).global_index.val = 11 := by
  have graph : Graph 1#u32 DriverBindNumbering.inserted [(12#u64,2#u32)] := by
    refine ⟨by simp,rfl,?_⟩
    intro q k
    by_cases eq : q = (12#u64,2#u32)
    · subst q
      cases k <;> simp [lookup,DriverBindNumbering.inserted]
    · cases k <;> simp [lookup,DriverBindNumbering.inserted,DriverBindNumbering.empty,with_capacity_in,Ne.symm eq,eq]
  obtain ⟨valid,all⟩ := projected ⟨_,graph⟩ order 0 DriverBindNumbering.written
  obtain ⟨e,mem,key,idx⟩ := (all _ _).mp single.2.2
  exact ⟨DriverBindNumbering.one_run,valid,e,mem,key,by rw [idx]; exact single.2.1,
    by rw [DriverBindRegions.shift]; simp only [idx]; rfl⟩

theorem stale_index {G : Type} {t : DriverBindRegions.Trace G} {i j : Nat} {w}
    (order : t.calls.map DriverBindRegions.Walk.shard = List.range 16)
    (at_ : t.calls[i]? = some w) (stale : i ≠ j) : w.shard ≠ j := by
  have h := congrArg (fun xs => xs[i]?) order
  rw [List.getElem?_map,at_,Option.map_some] at h
  have lt : i < 16 := by
    have len := congrArg List.length order
    simp only [List.length_map,List.length_range] at len
    exact (List.getElem?_eq_some_iff.mp at_).1.trans_eq len
  rw [List.getElem?_range lt] at h
  exact (Option.some.inj h).symm ▸ stale

theorem stale_word (old : Nat) (stale : old ≠ 0) :
    DriverBindNumbering.written.got (0,0) ≠ some old := by
  rw [single.2.1]
  exact fun eq => stale (Option.some.inj eq.symm)

#print axioms reached
#print axioms stale_index
#print axioms stale_word
end DriverNumberedOrigins.Controls
