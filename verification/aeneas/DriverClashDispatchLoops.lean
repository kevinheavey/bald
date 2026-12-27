import Batteries.Tactic.OpenPrivate
import ShardWalk
import DriverClashDispatchWalk
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_resolve_walk.bald_input_types (ObjectFile)
open private advance stop symbols_loop from ShardWalk
namespace LinkReference.Equivalence.DriverClashDispatch
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ω T R : Type} [bald_resolve_walk.Foreign ω]
  {tab : Table (σ := ω) T} {sink : Report (σ := ω) R} {i : Inputs (σ := ω)}
  {start : State T R} {f lo hi a : Std.Usize}
  {file : ObjectFile (σ := ω)} {skip : Bool} {t : T} {s : Slice Std.U32} {n : ShardNotes} {r : R}

private theorem symbols (safe : ∀ (j : Std.Usize) u v m h,
    Symbols tab sink i f file skip lo hi start j.val (u,v,m,h) → j.val < hi.val →
      Access tab sink i f file skip j u v m h)
    (left : Nat) (eq : hi.val - a.val = left)
    (at_ : Symbols tab sink i f file skip lo hi start a.val (t,s,n,r)) :
    ∃ out, symbols_loop tab sink i f file ⟨a,hi⟩ t s n r (maskOf i f.val) skip = ok out := by
  induction left generalizing a t s n r with
  | zero =>
    rw [symbols_loop,walk_file_loop,loop.eq_def]
    simp only [walk_file_loop.body,stop a hi (by omega),bind_ok,uncurry]
    exact ⟨_,rfl⟩
  | succ l ih =>
    have lt : a.val < hi.val := by omega
    obtain ⟨j,val,next⟩ := advance a hi lt
    obtain ⟨⟨u,v,m,h⟩,one⟩ := (safe a t s n r at_ lt).visit_ok
    obtain ⟨out,rest⟩ := ih (a := j) (t := u) (s := v) (n := m) (r := h) (by omega)
      (by rw [val]; exact .next at_ lt one)
    refine ⟨out,?_⟩
    rw [symbols_loop,walk_file_loop,loop.eq_def]
    simp only [walk_file_loop.body,next,bind_ok,uncurry,one]
    exact rest

theorem Available.file_ok (safe : Available tab sink i start)
    (at_ : Files tab sink i start f.val (t,s,n,r)) (lt : f.val < i.files.val.length) :
    ∃ out, walk_file tab sink i f t s n r = ok out := by
  obtain ⟨⟨⟨lo,hi⟩,t'⟩,entered⟩ := safe.enter _ _ _ _ _ at_ lt
  simp only [walk_file,entered,bind_ok,uncurry]
  by_cases same : lo = hi
  · rw [ite_eq_left same]; exact ⟨_,rfl⟩
  rw [ite_eq_right same]
  obtain ⟨bound,⟨skip,ex⟩,ok_⟩ := safe.active _ _ _ _ _ at_ lt _ _ _ entered same
  obtain ⟨obj,read,eq⟩ := Straight.result (Slice.index_usize_spec i.files f lt)
  have objAt : i.files.val[f.val]? = some obj := by rw [eq]; exact List.getElem?_eq_getElem lt
  obtain ⟨mask,readMask,eqMask⟩ := Straight.result (Slice.index_usize_spec i.discarded f bound)
  have maskAt : i.discarded.val[f.val]? = some mask := by rw [eqMask]; exact List.getElem?_eq_getElem bound
  obtain ⟨out,ran⟩ := symbols (ok_ obj objAt skip ex) _ (a := lo) rfl .first
  refine ⟨out,?_⟩
  rw [maskOf,maskAt] at ran
  cases mask <;> simp only [read,readMask,bind_ok,core.option.Option.as_deref,ex] <;> exact ran

private theorem files (safe : Available tab sink i start) (last : hi.val = i.files.val.length)
    (left : Nat) (eq : hi.val - lo.val = left)
    (at_ : Files tab sink i start lo.val (t,s,n,r)) :
    ∃ out, walk_shard_loop tab sink i ⟨lo,hi⟩ i.policy t s n r = ok out := by
  induction left generalizing lo t s n r with
  | zero =>
    rw [walk_shard_loop,loop.eq_def]
    simp only [walk_shard_loop.body,stop lo hi (by omega),bind_ok,uncurry]
    exact ⟨_,rfl⟩
  | succ l ih =>
    have lt : lo.val < hi.val := by omega
    obtain ⟨j,val,next⟩ := advance lo hi lt
    obtain ⟨⟨u,v,m,h⟩,one⟩ := safe.file_ok at_ (lt.trans_eq last)
    obtain ⟨out,rest⟩ := ih (lo := j) (t := u) (s := v) (n := m) (r := h) (by omega)
      (by rw [val]; exact .next at_ (lt.trans_eq last) one)
    refine ⟨out,?_⟩
    rw [walk_shard_loop,loop.eq_def]
    simp only [walk_shard_loop.body,next,bind_ok,uncurry,one]
    exact rest

theorem Available.walk (safe : Available tab sink i (t,s,n,r)) :
    ∃ out, walk_shard tab sink i t s n r = ok out :=
  files (lo := 0#usize) (hi := i.files.len) safe rfl _ rfl .first

#print axioms Access.visit_ok
#print axioms Available.file_ok
#print axioms Available.walk
end LinkReference.Equivalence.DriverClashDispatch
