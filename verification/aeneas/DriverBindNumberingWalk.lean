import FirstPass
import NumberedNames
import SeenKeys

/-! Immutable captures of number_shard and the ShardSymbols cursor.
The catalog erases the atomic store in Occ.set_local. Record that write
at the point where number_names calls Symbols.number. No assumption that
the stored local number was the right one. -/
open Aeneas Aeneas.Std Result bald_resolve_shards
open _root_.bald_resolve_names (Spot Name Listed)
namespace DriverBindNumbering

structure Occurrences where
  per_file : Slice (Slice bald_resolve_occ.Occ × Std.Array Std.U32 17#usize × Std.Array Std.U32 17#usize)
  wrapped : Slice (alloc.vec.Vec bald_resolve_occ.WrappedOccurrence)
  unkeyed : Slice Std.U16

structure Phase1 extends Occurrences where
  distinct : Option (Std.Array Std.Usize 16#usize)
  keyed : Option Unit

def index (s : Nat) : Std.Usize := ⟨BitVec.ofNat _ s⟩

def symbols (phase : Phase1) (s : Nat) (ahead : Bool) : ShardSymbols :=
  { shard := index s, per_file := phase.per_file, wrapped := phase.wrapped,
    unkeyed := phase.unkeyed, file := 0#usize, occurrences := Slice.from [] (by simp), ahead }

/-- The fields that change across file visits, plus an observation of
the atomic writes. The shard and all three borrowed slices are fixed. -/
structure Walk where
  file : Std.Usize
  occurrences : Slice bald_resolve_occ.Occ
  visit : Nat
  stop : Nat
  got : Spot → Option Nat

def initial : Walk := ⟨0#usize,Slice.from [] (by simp),0,0,fun _ => none⟩

def view (seed : ShardSymbols) (w : Walk) : ShardSymbols :=
  { seed with file := w.file, occurrences := w.occurrences }

/-- The visit and stop are ghost labels from the outer loop. On an
ineligible file enter returns (0,0) without changing the cursor. Only
observe identity on the loop's domain, never on that stale cursor. -/
def callbacks (seed : ShardSymbols) : _root_.bald_resolve_names.number.Symbols Walk where
  enter w f := do
    let (r,s) ← ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.enter (view seed w) f
    ok (r,⟨s.file,s.occurrences,f.val,r.2.val,w.got⟩)
  identity w a :=
    if a.val < w.stop then
      ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.identity (view seed w) a
    else fail .undef
  number w a l := do
    let _ ← ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.number (view seed w) a l
    ok { w with got := Function.update w.got (w.visit,a.val) (some l.val) }

open ShardSymbols.Insts.Bald_resolve_namesNumberSymbols

/-- The atomic operation leaves the borrowed cursor itself unchanged. -/
theorem same_cursor {v v' : ShardSymbols} {a l}
    (run : ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.number v a l = ok v') : v' = v := by
  unfold ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.number at run
  obtain ⟨_,_,rest⟩ := PartialLoop.bound run
  obtain ⟨_,_,last⟩ := PartialLoop.bound rest
  exact (ok_injective last).symm

theorem shard_index {s : Nat} (hs : s < 16) : (index s).val = s := by
  change (BitVec.ofNat System.Platform.numBits s).toNat = s
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

/-- Read the actual eligibility mask at this shard and file. With a
clear bit, a successful enter cannot visit any symbol. -/
theorem eligibility {p : Phase1} {s : Nat} {ahead : Bool} (hs : s < 16)
    {w w' : Walk} {f r}
    (run : (callbacks (symbols p s ahead)).enter w f = ok (r,w')) :
    w'.visit = f.val ∧ w'.stop = r.2.val ∧
    ((∃ k, p.unkeyed.val[f.val]? = some k ∧ k.val.testBit s = false ∧ r = (0#usize,0#usize)) ∨
      ∃ occs offsets low high, p.per_file.val[f.val]? = some (occs,offsets) ∧
        offsets.1.val[s]? = some low ∧ offsets.2.val[s]? = some high ∧
        r.1.val = 0 ∧ r.2.val = high.val - low.val ∧
        w'.occurrences.val = (occs.val.drop low.val).take (high.val - low.val)) := by
  simp only [callbacks] at run
  obtain ⟨⟨z,v⟩,step,last⟩ := PartialLoop.bound run
  simp only [uncurry,ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  refine ⟨rfl,rfl,?_⟩
  have small : (view (symbols p s ahead) w).shard.val < 16 := (shard_index hs).trans_lt hs
  have read := enter_reads small step
  simp only [view,symbols,shard_index hs] at read
  rcases read with ⟨k,at_,bit,zero,_⟩ | ⟨o,d,l,h,get,lo,hi,start,len,part,_⟩
  · exact .inl ⟨k,at_,bit,zero⟩
  · exact .inr ⟨o,d,l,h,get,lo,hi,start,len,part⟩

/-- The remaining symbol-walk interface contains only file ranges
and name reads. It has no table or assignment hypotheses. -/
def Reads (seed : ShardSymbols) (span : Nat → Nat × Nat) (named : Spot → Option Name) : Prop :=
  ∀ {w f r v}, enter (view seed w) f = ok (r,v) →
    (r.1.val,r.2.val) = span f.val ∧
    ∀ (a : Std.Usize), a.val < r.2.val → ∀ o,
      identity { seed with file := v.file, occurrences := v.occurrences } a = ok o →
      o = named (f.val,a.val)

def Inside (seed : ShardSymbols) (named : Spot → Option Name) (w : Walk) (f : Nat) : Prop :=
  w.visit = f ∧ ∀ (a : Std.Usize), a.val < w.stop → ∀ o,
    identity (view seed w) a = ok o → o = named (f,a.val)

theorem listed {seed span named} (read : Reads seed span named) :
    Listed (callbacks seed) span named Walk.got (Inside seed named) := by
  constructor
  · intro w f r w' run
    simp only [callbacks] at run
    obtain ⟨⟨z,v⟩,step,last⟩ := PartialLoop.bound run
    simp only [uncurry,ok.injEq,Prod.mk.injEq] at last
    obtain ⟨rfl,rfl⟩ := last
    exact ⟨(read step).1,rfl,rfl,(read step).2⟩
  · intro w f a o inside run
    simp only [callbacks] at run
    split at run
    · exact inside.2 a (by assumption) o run
    · simp at run
  · intro w f a l w' inside run
    simp only [callbacks] at run
    obtain ⟨_,_,last⟩ := PartialLoop.bound run
    rw [← ok_injective last]
    exact ⟨inside,by simp [inside.1]⟩

/-- A nonempty range is possible only for a set bit in this file's
unkeyed mask. This tests the shard of the closure, not the file index. -/
theorem enabled {p : Phase1} {s : Nat} {ahead : Bool} (hs : s < 16)
    {w w' : Walk} {f r}
    (run : (callbacks (symbols p s ahead)).enter w f = ok (r,w')) (live : 0 < r.2.val) :
    ∃ k, p.unkeyed.val[f.val]? = some k ∧ k.val.testBit s = true := by
  simp only [callbacks] at run
  obtain ⟨⟨z,v⟩,step,last⟩ := PartialLoop.bound run
  simp only [uncurry,ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  unfold enter at step
  obtain ⟨_,_,step⟩ := PartialLoop.bound step
  obtain ⟨k,read,step⟩ := PartialLoop.bound step
  obtain ⟨bit,shift,step⟩ := PartialLoop.bound step
  obtain ⟨both,meet,step⟩ := PartialLoop.bound step
  have small : (view (symbols p s ahead) w).shard.val < 16 := (shard_index hs).trans_lt hs
  have mark := _root_.bald_resolve_names.mark small (by solve_by_elim only [Or.inl, Or.inr, shift])
  refine ⟨k,?_,?_⟩
  · unfold Slice.index_usize at read
    split at read
    · simp at read
    · rename_i y there
      rw [← ok_injective read]
      exact there
  · by_contra off
    have zero : both = 0#u16 := by
      rw [← ok_injective meet]
      apply UScalar.eq_of_val_eq
      change (k &&& bit).val = 0
      rw [show (k &&& bit).val = k.val &&& bit.val by simp]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases h : i = s
      · subst i; simp [off]
      · have nope : bit.val.testBit i ≠ true := fun yes =>
          h ((mark i).mp yes |>.trans (shard_index hs))
        simp [nope]
    rw [ite_eq_left zero] at step
    have z0 := congrArg Prod.fst (ok_injective step)
    change (0#usize,0#usize) = z at z0
    rw [← z0] at live
    exact (by decide : ¬ 0 < (0#usize : Std.Usize).val) live

#print axioms enabled
#print axioms same_cursor
#print axioms shard_index
#print axioms eligibility
#print axioms listed
end DriverBindNumbering
