import FirstPass
import NumberedNames
import BindVisits

/-! The lists of names that the first pass writes, and the numbers of these names, as the walk over a shard reads them. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open Relr.Elf.Objects (FileInfo Symbol)
open _root_.bald_resolve_names (Split)
open bald_resolve_shards (shared FileRows)
open bald_resolve_shards.bald_resolve_occ (Occ)
variable {σ : Type} [Foreign σ] {K : Type} {ρ : Type} [bald_resolve_shards.Foreign ρ]
  {keys : core.ops.function.Fn K ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32}

/-- The first pass over one file `f`: `r` are its global names, and `sorted` has the part of each shard behind the last.
`offsets` says where the parts start. The parser keeps the hash of a name, which decides its shard, and puts local
symbols first. -/
structure Sorted (keys : core.ops.function.Fn K ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32) (route : List Nat → Nat)
    (f : FileInfo) (r : FileRows (σ := ρ) K) (offsets : Std.Array Std.U32 17#usize) (sorted : Slice Occ) : Prop where
  few : r.first.val + r.metas.val.length < 2^32
  lens : ∀ m ∈ r.metas.val, m.len.val < 2147483647
  metas : List.Forall₂ (fun m (s : Symbol) => m.h.val % 16 = route s.name) r.metas.val (f.symbols.toList.drop r.first.val)
  split : ∀ i x, f.symbols.toList[i]? = some x → ((x.binding != 0) = true ↔ r.first.val ≤ i)
  starts : ∀ s ≤ 16, ∃ x, offsets.val[s]? = some x ∧ x.val = bald_resolve_names.base (r.metas.val.map (·.h.val % 16)) s
  ran : ∃ (old : Slice Occ) (slots : Slice Std.U32) (out : _), bald_resolve_names.scatter.scatter (shared keys) r r.metas.len offsets old slots = ok out ∧
    out.2.2.1 = sorted

/-- The walk over shard `sh` reads file `a` from these lists. `Region::enter` and `Region::number` do this, but they use
atomics and uninitialized memory, so they are not translated. -/
structure Reads (on : Contents) (sh a : Nat) (offsets : Std.Array Std.U32 17#usize) (sorted : Slice Occ) : Prop where
  span : ∀ lo hi, offsets.val[sh]? = some lo → offsets.val[sh+1]? = some hi → on.span a = (lo.val,hi.val)
  symbol : ∀ (k : Nat) o, sorted.val[k]? = some o → (on.at_ a k).symbol.val = o.sym.val

private theorem unwrapped {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} {g : α → β} (same : xs.map f = ys.map some)
    (is : ∀ x v, f x = some v → g x = v) : xs.map g = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at same ⊢
      exact ⟨is x y same.1,ih same.2⟩

/-- **What the walk assumes about the names of a shard.** The first pass gives each shard its names in the order of the file,
and two symbols have one number exactly if they have one name. -/
theorem occurs {inputs : Inputs (σ := σ)} {on : Contents} {infos : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat} (small : sh < 16)
    (sizes : ∀ (a : Nat) v, inputs.files.val[a]? = some v → v.symbols.val.length = (infos a).symbols.size)
    (bytes : ∀ (a i : Nat) s, a < inputs.files.val.length → (infos a).symbols[i]? = some s → ∀ x ∈ s.name, x < 256)
    (files : ∀ a < inputs.files.val.length, ∃ (r : FileRows (σ := ρ) K) (offsets : Std.Array Std.U32 17#usize) (sorted : Slice Occ),
      Sorted keys route (infos a) r offsets sorted ∧ Reads on sh a offsets sorted)
    {keyed : List Nat → Prop} {first size : Nat} {got : Place → Option Nat}
    (split : Split (fun p => if p ∈ places on inputs.files.val.length then some (spelling infos on p) else none) keyed first size got)
    (numbers : ∀ p ∈ places on inputs.files.val.length, got p = some (nameAt on p)) : Occurs inputs on infos route sh := by
  refine ⟨sizes,bytes,fun a lt => ?_,fun p hp q hq => split.same_number (by simp [hp]) (by simp [hq]) (numbers p hp) (numbers q hq)⟩
  obtain ⟨r,offsets,sorted,s,reads⟩ := files a lt
  obtain ⟨old,slots,out,ran,rfl⟩ := s.ran
  obtain ⟨lo,l,le⟩ := s.starts sh (by omega)
  obtain ⟨hi,h,he⟩ := s.starts (sh+1) (by omega)
  have lists := bald_resolve_shards.shard_lists s.few s.lens (route := fun x : Symbol => route x.name) (global := fun x => x.binding != 0)
    s.metas s.split s.starts ran sh
  rw [reads.span lo hi l h]
  unfold spots
  rw [List.map_map,le,he]
  refine unwrapped lists fun k v some_ => ?_
  obtain ⟨o,at_,eq⟩ := Option.map_eq_some_iff.mp some_
  exact (reads.symbol k o at_).trans eq

#print axioms occurs
end bald_resolve_walk
