import DriverClashDispatchLoops
import ShardTable

/-! Names.enter reads the two borrowed arrays and both endpoints.
An empty interval needs neither the discarded mask nor a symbol visit. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open private advance stop from ShardWalk
namespace LinkReference.Equivalence.DriverClashDispatch
set_option maxHeartbeats 1200000

variable {ω R : Type} [bald_resolve_walk.Foreign ω]
  {names : region.Names (σ := ω)} {idx f : Std.Usize} {base : Std.U32}
  {exclude : Bool} {i : Inputs (σ := ω)} {sink : Report (σ := ω) R}
  {start : State (Walk ω) R}

/-- The spans read at this shard in all files. -/
def Empty (names : region.Names (σ := ω)) (idx : Std.Usize) (count : Nat) : Prop :=
  ∀ f < count, ∀ os ends, names.per_file.val[f]? = some (os,ends) →
    ends.val[idx.val]? = ends.val[idx.val+1]?

theorem enter (limit : idx.val < 16) (row : f.val < names.per_file.val.length)
    (slot : f.val < names.slots.val.length) (t : Walk ω) (base : Std.U32) (exclude : Bool) :
    ∃ lo hi u, (table names idx base false exclude).enter t f = ok ((lo,hi),u) ∧
      ∀ count, f.val < count → Empty names idx count → lo = hi := by
  obtain ⟨⟨os,ends⟩,read,eq⟩ := Straight.result (Slice.index_usize_spec names.per_file f row)
  obtain ⟨⟨slots,first⟩,get,_⟩ := Straight.result (Slice.index_usize_spec names.slots f slot)
  have at_ : names.per_file.val[f.val]? = some (os,ends) := by
    rw [eq]; exact List.getElem?_eq_getElem row
  have low : idx.val < ends.val.length := by rw [ends.property]; exact limit.trans (by decide)
  obtain ⟨x,beg,bv⟩ := Straight.result (Std.Array.index_usize_spec ends idx low)
  obtain ⟨j,add,wrap,val⟩ := Straight.plusSize idx 1#usize (by scalar_tac)
  have jv : j.val = idx.val + 1 := val
  have high : j.val < ends.val.length := by
    rw [ends.property]; change j.val < 17; omega
  obtain ⟨y,fin,fv⟩ := Straight.result (Std.Array.index_usize_spec ends j high)
  have also : lift (Std.Usize.wrapping_add idx 1#usize) = ok j := by rw [wrap]; rfl
  have both := And.intro add also
  refine ⟨UScalar.cast .Usize x,UScalar.cast .Usize y,
    ⟨⟨os,slots,first⟩,t.cells,t.ready⟩,?_,?_⟩
  · simp only [table,region.Names.enter,read,get,uncurry,bind_ok,beg,both,fin]
    simp only [lift,bind_ok,uncurry]
  · intro count lt empty
    have same := empty f.val lt os ends at_
    rw [← jv,List.getElem?_eq_getElem low,List.getElem?_eq_getElem high] at same
    rw [bv,fv,Option.some.inj same]

structure Arrays (names : region.Names (σ := ω)) (i : Inputs (σ := ω)) : Prop where
  rows : i.files.val.length ≤ names.per_file.val.length
  slots : i.files.val.length ≤ names.slots.val.length

/-- Applies also at the last shard, which reads endpoint 16. -/
theorem vacant (space : Arrays names i) (limit : idx.val < 16)
    (empty : Empty names idx i.files.val.length) :
    Available (table names idx base false exclude) sink i start := by
  constructor
  · intro f t _ _ _ _ lt
    obtain ⟨lo,hi,u,run,_⟩ := enter limit (lt.trans_le space.rows) (lt.trans_le space.slots) t base exclude
    exact ⟨_,run⟩
  · intro f t _ _ _ _ lt lo hi u call ne
    obtain ⟨_,_,_,run,same⟩ := enter limit (lt.trans_le space.rows) (lt.trans_le space.slots) t base exclude
    have eq := run.symm.trans call
    simp only [ok.injEq,Prod.mk.injEq] at eq
    exact False.elim (ne (eq.1.1.symm.trans ((same _ lt empty).trans eq.1.2)))

/-- The empty branch advances the file cursor without touching any
report, notes or section cell. It need not preserve the current file
inside the table. -/
private theorem idleLoop (space : Arrays names i) (limit : idx.val < 16)
    (empty : Empty names idx i.files.val.length)
    (base : Std.U32) (exclude : Bool) (sink : Report (σ := ω) R)
    (t : Walk ω) (s : Slice Std.U32) (n : ShardNotes) (r : R)
    {lo hi : Std.Usize} (last : hi.val = i.files.val.length)
    (left : Nat) (eq : hi.val - lo.val = left) :
    ∃ u, walk_shard_loop (table names idx base false exclude) sink i ⟨lo,hi⟩ i.policy
      t s n r = ok (u,s,n,r) := by
  induction left generalizing lo t with
  | zero =>
    rw [walk_shard_loop,loop.eq_def]
    simp only [walk_shard_loop.body,stop lo hi (by omega),bind_ok,uncurry]
    exact ⟨_,rfl⟩
  | succ l ih =>
    have lt : lo.val < hi.val := by omega
    obtain ⟨j,val,next⟩ := advance lo hi lt
    have bound := lt.trans_eq last
    obtain ⟨a,b,u,read,fixed⟩ :=
      enter limit (bound.trans_le space.rows) (bound.trans_le space.slots) t base exclude
    obtain rfl := fixed _ bound empty
    obtain ⟨v,rest⟩ := ih u (lo := j) (by omega)
    refine ⟨v,?_⟩
    rw [walk_shard_loop,loop.eq_def]
    simp only [walk_shard_loop.body,next,bind_ok,uncurry,walk_file,read,↓reduceIte]
    exact rest

theorem idle (space : Arrays names i) (limit : idx.val < 16)
    (empty : Empty names idx i.files.val.length)
    (base : Std.U32) (exclude : Bool) (sink : Report (σ := ω) R)
    (t : Walk ω) (s : Slice Std.U32) (n : ShardNotes) (r : R) :
    ∃ u, walk_shard (table names idx base false exclude) sink i t s n r = ok (u,s,n,r) :=
  idleLoop space limit empty base exclude sink t s n r (lo := 0#usize) (hi := i.files.len) rfl _ rfl

#print axioms idle
#print axioms enter
#print axioms vacant
end LinkReference.Equivalence.DriverClashDispatch
