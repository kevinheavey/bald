import LinkReferenceDynamicRuntimeVtableProofs

/-! The loader visits preinit and init in increasing order and fini
in decreasing order. After removing the recognized startup entry, all
application slots have the same logical targets in both loaded files. -/
namespace LinkReference.Dynamic.RuntimeCompare.Startup
open Relr.Elf
open Relr.Store (File)
open Relr.Dynamic.Runtime (Call Record)
open LinkArrays (Family)
open Unwind (TableBindings)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {ref : Bool}
  {bias i j : Nat} {resolve : Import → Nat} {lookup : Export → Nat}

theorem ordered (gap : Option Nat) (before : i < j) : offset gap i < offset gap j := by
  cases gap with
  | none => exact before
  | some n => simp only [offset]; split <;> split <;> omega

theorem complete {n : Nat} {gap : Option Nat} (fits : ∀ g ∈ gap, g ≤ n)
    (index : j < n + gap.toList.length) :
    gap = some j ∨ ∃ i < n, offset gap i = j := by
  cases gap with
  | none => exact Or.inr ⟨j,by simpa using index,rfl⟩
  | some g =>
    simp only [Option.mem_def,Option.some.injEq,Option.toList_some,List.length_cons,
      List.length_nil] at index fits
    have := fits g rfl
    by_cases h : g = j
    · exact Or.inl (congrArg some h)
    right
    by_cases lt : j < g
    · exact ⟨j,by omega,by simp [offset,lt]⟩
    · exact ⟨j-1,by omega,by simp only [offset]; split <;> omega⟩

def visit (k : Family) (n i : Nat) := if k = .fini then n-1-i else i

theorem direction (k : Family) {n : Nat} (gap : Option Nat) (before : i < j) (last : j < n) :
    if k = .fini then offset gap (visit k n j) < offset gap (visit k n i)
    else offset gap (visit k n i) < offset gap (visit k n j) := by
  split <;> rename_i h <;> apply ordered <;> simp only [visit,h,↓reduceIte] <;> omega

def Value (s : Scan x b) (ref : Bool) (bias : Nat) (resolve : Import → Nat)
    (lookup : Export → Nat) (v : Nat) : Request → Prop
  | .relative l => ∃ q, q.label = l ∧ Caller s ref q ∧ v = bias+q.address
  | .imported a => v = resolve a
  | .symbolic l e => ∃ q, q.label = l ∧ Caller s ref q ∧ v = lookup e

theorem loaded (t : Schedule s) (calls : List Call)
    (bind : TableBindings s (t.mem calls) bias resolve lookup) {p : Nat} {a : Request}
    (ok : Installed s ref p a) :
    Value s ref bias resolve lookup (peek 8 (t.mem calls) p) a := by
  cases a with
  | relative l =>
    obtain ⟨q,_,label,caller,row⟩ := ok
    exact ⟨q,label,caller,bind.relative row⟩
  | imported a =>
    obtain ⟨r,hr,eq,imp⟩ := ok
    exact bind.external imp (Or.inl (eq ▸ hr))
  | symbolic l e =>
    obtain ⟨q,_,label,caller,r,hr,eq,exp⟩ := ok
    exact ⟨q,label,caller,bind.symbolic exp (eq ▸ hr)⟩

def Observed (s : Scan x b) (ref : Bool) (p : Nat) (a : Request) :=
  ∀ (t : Schedule s) (calls : List Call) (bias : Nat) (resolve : Import → Nat) (lookup : Export → Nat),
    TableBindings s (t.mem calls) bias resolve lookup →
    Value s ref bias resolve lookup (peek 8 (t.mem calls) p) a

/-- Every physical word is accounted for, even if the native table
has a different length. The one extra word must load the recognized
startup routine. Its complete instruction range is stable. -/
theorem covered {d : ByteArray} {l : Scan x d} {gap : Option Nat} {k : Family}
    (ok : Agreement l s k gap) (row : j < count x k + gap.toList.length) :
    (∃ i < count x k, offset gap i = j ∧ ∃ u ∈ source x k i,
      Observed l true (slot l k none i) u ∧ Observed s false (slot s k gap i) u) ∨
    (gap = some j ∧ ∃ q, Crt.supplemental (Crt.view s) k q = true ∧
      ∀ (t : Schedule s) (calls : List Call) (bias : Nat) (resolve : Import → Nat),
        Bindings s (t.mem calls) bias resolve →
        peek 8 (t.mem calls) (base s k + 8*j) = bias+q ∧
        Relr.Store.read (t.mem calls) q (Crt.extent (Crt.view s) k q) =
          Relr.Store.read (TlsCompare.initial s.obj) q (Crt.extent (Crt.view s) k q)) := by
  obtain ⟨_,_,extra,app⟩ := ok
  rcases complete (fun g h => (extra g h).1) row with h | ⟨i,hi,atRow⟩
  · obtain ⟨_,r,hr,eq,code⟩ := extra j h
    refine Or.inr ⟨h,r.addend,code,fun t calls bias resolve bind => ⟨bind.relative (eq ▸ hr),?_⟩⟩
    have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp code).1
    exact preserved t calls valid.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _)
  · obtain ⟨u,src,left,right⟩ := app i (List.mem_range.mpr hi)
    exact Or.inl ⟨i,hi,atRow,u,src,fun t c _ _ _ h => loaded t c h left,
      fun t c _ _ _ h => loaded t c h right⟩

theorem sameCallbacks (a : Pair x b) (k : Family) :
    ∃ gap ∈ gaps a.right k, Published a.left k (count x k) ∧
      Published a.right k (count x k + gap.toList.length) ∧ Supplemental a.right k gap ∧
      ∀ i < count x k, let j := visit k (count x k) i
        ∃ u ∈ source x k j, Observed a.left true (slot a.left k none j) u ∧
          Observed a.right false (slot a.right k gap j) u := by
  have member : k ∈ families := by cases k <;> simp [families]
  obtain ⟨gap,hg,left,right,extra,matched⟩ := a.callbacks.2.2.2.2.2 k member
  refine ⟨gap,hg,left,right,extra,fun i hi => ?_⟩
  have lt : visit k (count x k) i < count x k := by unfold visit; split <;> omega
  obtain ⟨u,src,l,r⟩ := matched _ (List.mem_range.mpr lt)
  exact ⟨u,src,fun t c _ _ _ h => loaded t c h l,fun t c _ _ _ h => loaded t c h r⟩

end LinkReference.Dynamic.RuntimeCompare.Startup
