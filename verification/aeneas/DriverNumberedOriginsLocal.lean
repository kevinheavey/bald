import DriverBindNumbering

/-! The serial table has a finite enumeration in first-visit order.
This fixes the set of entries and local IDs independently of bucket order. -/
open Aeneas Aeneas.Std Result DriverBindNumbering
open bald_resolve_names (Name Spot spots)
namespace DriverNumberedOrigins

variable {H : Type} {cap files : Std.Usize} {storage : H}
  {seed : bald_resolve_shards.ShardSymbols} {span : Nat → Nat × Nat}
  {named : bald_resolve_names.Spot → Option Name} {n : Std.U32} {w : Walk} {t : Shard H}

theorem support (read : Reads seed span named)
    (few : ∀ xs : List Name, xs.Nodup →
      (∀ x ∈ xs, ∃ p ∈ spots span files.val, named p = some x) → xs.length < 2^32)
    (call : bald_resolve_names.number.number_names (callbacks seed) shardNames initial
      (with_capacity_in cap storage) files 0#u32 = ok (n,w,t)) :
    ∃ xs : List Name, xs.Nodup ∧ xs.length = n.val ∧
      ∀ q k, lookup t q = some k ↔ xs[k]? = some q := by
  obtain ⟨xs,counted⟩ := bald_resolve_names.numbered (listed read) finds
    (by simpa only [show (0#u32 : Std.U32).val = 0 by rfl,Nat.zero_add] using few)
    (fun _ => rfl) call
  refine ⟨xs,counted.once,Nat.add_left_cancel counted.next.symm,fun q k => ?_⟩
  rw [counted.numbers]
  simp only [show (0#u32 : Std.U32).val = 0 by rfl,Nat.zero_add]
  constructor
  · rintro ⟨_,at_,rfl⟩
    exact at_
  · exact fun hit => ⟨k,hit,rfl⟩

#print axioms support

open bald_resolve_shards (ShardSymbols)
open bald_resolve_shards.ShardSymbols.Insts.Bald_resolve_namesNumberSymbols

/-- Probe the translated callbacks starting with the original cursor. The
fallback cases impose no totality assumption on the probe or the scan. -/
def spanOf (seed : ShardSymbols) (f : Nat) : Nat × Nat :=
  match returned (enter seed (index f)) with
  | some (r,_) => (r.1.val,r.2.val)
  | none => (0,0)

def nameOf (seed : ShardSymbols) (p : Spot) : Option Name := do
  let (_,v) ← returned (enter seed (index p.1))
  (returned (identity { seed with file := v.file, occurrences := v.occurrences } (index p.2))).join

/-- Distinct machine names must fit the counter before testing numbers_fit.
The unchecked counter could otherwise already have wrapped. -/
def Room (seed : ShardSymbols) (files : Std.Usize) : Prop :=
  ∀ xs : List Name, xs.Nodup →
    (∀ x ∈ xs, ∃ p ∈ spots (spanOf seed) files.val, nameOf seed p = some x) → xs.length < 2^32

private theorem back (i : Std.Usize) : index i.val = i := by
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat System.Platform.numBits i.val).toNat = i.val
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i.val < 2^System.Platform.numBits from i.bv.isLt)]

/-- A positive stop forces replacement of both cursor fields. The
ineligible branch can keep a stale cursor only with an empty interval. -/
private theorem cursor {seed : ShardSymbols} {w f r v}
    (run : enter (view seed w) f = ok (r,v)) :
    ∃ u, enter seed f = ok (r,u) ∧ (0 < r.2.val → u = v) := by
  unfold enter at run ⊢
  simp only [view,ShardSymbols.prefetch] at run ⊢
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  obtain ⟨_,mask,run⟩ := PartialLoop.bound run
  obtain ⟨_,bit,run⟩ := PartialLoop.bound run
  obtain ⟨_,both,run⟩ := PartialLoop.bound run
  simp only [ite_self,mask,bit,both,bind_ok]
  split at run
  · rename_i off
    cases ok_injective run
    exact ⟨seed,by rw [ite_eq_left off],by simp⟩
  · rename_i on_
    exact ⟨v,by rw [ite_eq_right on_]; exact run,fun _ => rfl⟩

theorem canonical (seed : ShardSymbols) : Reads seed (spanOf seed) (nameOf seed) := by
  intro w f r v run
  obtain ⟨u,probe,same⟩ := cursor run
  refine ⟨?_,?_⟩
  · rw [spanOf,back,probe]
    rfl
  intro a lt o read
  rw [same (by omega)] at probe
  simp only [nameOf,back,probe]
  simp [returned,read]

#print axioms canonical

private theorem returned_ok {α : Type} {call : Result α} {x}
    (h : returned call = some x) : call = ok x := by
  cases call <;> simp_all [returned]

/-- A distinct-name bound on another verified view suffices. Every
machine name counted by Room came from successful enter and identity
calls within that view's interval. -/
theorem room_of_reads (read : Reads seed span named)
    (few : ∀ xs : List Name, xs.Nodup →
      (∀ x ∈ xs, ∃ p ∈ spots span files.val, named p = some x) → xs.length < 2^32) :
    Room seed files := by
  intro xs once seen
  apply few xs once
  intro x mem
  obtain ⟨p,where_,key⟩ := seen x mem
  obtain ⟨f,file,at_⟩ := List.mem_flatMap.mp where_
  obtain ⟨j,within,rfl⟩ := List.mem_map.mp at_
  have fileEq : (index f).val = f := by
    change (BitVec.ofNat System.Platform.numBits f).toNat = f
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((List.mem_range.mp file).trans files.bv.isLt)]
  cases hit : returned (enter seed (index f)) with
  | none => simp [nameOf,hit] at key
  | some pair =>
    obtain ⟨r,v⟩ := pair
    have start : enter seed (index f) = ok (r,v) := returned_ok hit
    obtain ⟨interval,readAt⟩ := read
      (w := {initial with file := seed.file, occurrences := seed.occurrences}) start
    rw [fileEq] at interval readAt
    have eq : spanOf seed f = span f := by rw [spanOf,hit]; exact interval
    rw [eq] at within
    refine ⟨(f,j),List.mem_flatMap.mpr ⟨f,file,List.mem_map.mpr ⟨j,within,rfl⟩⟩,?_⟩
    rw [← interval] at within
    have bounds := List.mem_range'_1.mp within
    have small : j < r.2.val := by simp only at bounds; omega
    have slotEq : (index j).val = j := by
      change (BitVec.ofNat System.Platform.numBits j).toNat = j
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small.trans r.2.bv.isLt)]
    have identityHit : returned
        (identity {seed with file := v.file, occurrences := v.occurrences} (index j)) = some (some x) := by
      simpa [nameOf,hit,Option.join_eq_some_iff] using key
    have found := readAt (index j) (slotEq.trans_lt small) _ (returned_ok identityHit)
    rw [slotEq] at found
    exact found.symm

#print axioms room_of_reads
end DriverNumberedOrigins
