import LinkReferenceDynamicRuntimeHandlers
import LinkReferenceDynamicRuntimeFrameProofs
import LinkReferenceDynamicActionProofs

/-! Masking the placement-dependent indirections must leave every
control byte in place. Call-site lookup and action walks therefore
use the same bytes for either placement and every loader schedule. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call)
open Exceptions (Table Actions Walk actions)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {a : Source} {t : Table}

def control (t : Table) := match t.chain with
  | none => t.last
  | some h => t.last-4*h.types

theorem afterControl (valid : a.Valid t) {k : Exceptions.TypeEntry} (hit : k ∈ a.body.types) :
    control t ≤ field a.body k := by
  obtain ⟨_,len,_,_,_,_,chain⟩ := valid
  cases h : t.chain with
  | none =>
    simp only [h] at chain
    simp [chain.2] at hit
  | some v =>
    simp only [h] at chain
    split at chain
    · simp [chain.2] at hit
    · have bound := (chain.2.2.1 k hit).2
      simp only [control,h,field]
      omega

theorem maskControl (valid : a.Valid t) (data : List Nat) {i : Nat} (lt : i < control t) :
    (a.mask data)[i]? = data[i]? := by
  have no : a.body.types.any (fun k => field a.body k ≤ i && i < field a.body k + 4) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨k,hit,inside⟩ := List.any_eq_true.mp h
    have bound := afterControl valid hit
    simp only [Bool.and_eq_true,decide_eq_true_eq] at inside
    omega
  simp only [Source.mask,List.getElem?_map,List.indexed,List.getElem?_indexedFrom,Nat.zero_add]
  cases data[i]? <;> simp only [Option.map_none,Option.map_some,no,Bool.false_eq_true,↓reduceIte]

theorem loadedTable {d : Directory} {stop p : Nat} (ok : a.Installed s.obj s.rows d stop p)
    (valid : a.Valid t) (u : Schedule s) (history : List Call) :
    let m := u.mem history
    let n := a.body.payload.length
    a.loaded p m = a.data ∧ (a.decode (a.loaded p m)).toOption = some t ∧
    ∀ i < control t, (read m p n)[i]? = a.body.payload[i]? := by
  have same : a.loaded p (u.mem history) = a.data := by
    unfold Source.loaded
    rw [preserved u history ok.1.2.2 (Nat.le_refl _) (Nat.le_refl _)]
    exact ok.2.2.2.2.2
  refine ⟨same,by rw [same]; exact valid.1,?_⟩
  intro i lt
  rw [← maskControl valid _ lt,← maskControl valid a.body.payload lt]
  exact congrArg (fun data => data[i]?) same

theorem attachedData {c : Catalog s} {ds : Classes s} {ref f}
    (ok : Attached c ds ref f a) (valid : a.Valid t) (u : Schedule s) (history : List Call) :
    a.loaded f.lsda (u.mem history) = a.data := by
  unfold Attached at ok
  split at ok
  · exact (loadedTable ok.2.2.2.1 valid u history).1
  · contradiction

def inspectSite (a : Source) (p : Nat) (m : File) (off : Nat) :=
  (a.decode (a.loaded p m)).toOption.bind (select · off)

theorem selected (valid : a.Valid t) {off : Nat} {c : Exceptions.CallSite}
    (hit : select t off = some c) :
    c.pc ≤ off ∧ off < c.pc+c.size ∧ c.pc+c.size ≤ a.body.row.span.size ∧
    c.pad < a.body.row.span.size ∧ (c.action ≠ 0 → 0 < c.pad ∧ c.action ∈ t.roots) := by
  have inside := List.find?_some hit
  simp only [Bool.and_eq_true,decide_eq_true_eq] at inside
  exact ⟨inside.1,inside.2,(valid.2.2.2.2.1 c (List.mem_of_find?_eq_some hit)).2⟩

/-- A C++ catch is either an installed type or a terminal catch-all.
Rust may instead refer to the empty exception specification. -/
def Filter (a : Source) (t : Table) (h : Actions) (v : Nat) :=
  let data := array a.data
  v = 0 ∨ if a.language.rustStd then
    (v = 1 ∧ h.types = 1) ∨ (v = 127 ∧ t.last < data.size ∧ Relr.Elf.bytes data t.last = 0)
  else (∃ k ∈ a.body.types, k.index = v) ∨ h.terminal data t.start v = true

theorem actionChain (valid : a.Valid t) {root : Nat} (live : root ∈ t.roots) :
    ∃ h fs, t.chain = some h ∧ fs.length ≤ h.count ∧
    Walk (array a.data) t.start t.last h (t.start+root-1) fs ∧ ∀ v ∈ fs, Filter a t h v := by
  have chain := valid.2.2.2.2.2.2
  cases eq : t.chain with
  | none =>
    simp only [eq] at chain
    simp [chain.1] at live
  | some h =>
    simp only [eq] at chain
    have ok : actions (array a.data) t.start t.last t.roots a.language.rustStd = .ok h := by
      cases run : actions (array a.data) t.start t.last t.roots a.language.rustStd with
      | error e => simp [run,Except.toOption] at chain
      | ok result =>
        have same := chain.1
        simp [run,Except.toOption] at same
        rw [same]
    cases rust : a.language.rustStd with
    | true =>
      rw [rust] at ok
      obtain ⟨_,fs,length,walk,filters⟩ := Libc.rustFilters ok live
      exact ⟨h,fs,rfl,length,walk,by simpa only [Filter,rust,↓reduceIte] using filters⟩
    | false =>
      rw [rust] at ok
      have types := chain.2
      simp only [rust,Bool.false_eq_true,↓reduceIte] at types
      obtain ⟨_,_,fs,length,walk,filters⟩ := Libc.filters ok live
      refine ⟨h,fs,rfl,length,walk,?_⟩
      intro v hv
      by_cases zero : v = 0
      · exact .inl zero
      have bound := filters v hv
      apply Or.inr
      rw [ite_eq_right (by simp [rust])]
      exact types.2.2 v (by simp only [List.mem_range'_1]; omega)

end LinkReference.Dynamic.RuntimeCompare.Unwind
