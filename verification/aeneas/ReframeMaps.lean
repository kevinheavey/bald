import Reframe
import Aeneas.Std.BTreeMapSpec

/-! For the newtype keys Rust derives the native unsigned order. Observe
the field and body maps as sorted lists, including the exact predecessor
when a query lands on a body start. -/
open Aeneas Aeneas.Std Result reframe alloc.collections.btree.map
namespace Wasm.Reframe

def key (x : Std.U64) := x.val

def exactKey {V : Type} (xs : List (Std.U64 × V)) (q : Std.U64) :=
  (xs.find? fun e => decide (e.1.val = q.val)).map Prod.snd

def preceding (m : Layout) (q : OldOffset) :=
  (m.bodies.entries.filter fun e => decide (e.1.val ≤ q.val)).getLast?

structure Maps (m : Layout) : Prop where
  fields : alloc.collections.btree.map.Ordered key m.fields.entries
  bodies : alloc.collections.btree.map.Ordered key m.bodies.entries
  fresh : m.bodies.allocated = false → m.bodies.entries = []
  size : m.bodies.entries.length ≤ Std.Usize.max

theorem bodyOrd : Compares OldBody.Insts.CoreCmpOrd key := by
  intro x y
  rfl

theorem fieldOrd : Compares OldField.Insts.CoreCmpOrd key := by
  intro x y
  rfl

theorem get {V : Type} (m : BTreeMap Std.U64 V alloc.alloc.Global) (q : Std.U64)
    {ord : core.cmp.Ord Std.U64} (law : Compares ord key)
    (sorted : alloc.collections.btree.map.Ordered key m.entries) :
    BTreeMap.get core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Std.U64)
      ord ord m q = ok (exactKey m.entries q) := by
  obtain ⟨l,h,r,run,cut⟩ := split.spec law q sorted
  let matchKey := fun e : Std.U64 × V => decide (e.1.val = q.val)
  have before : l.find? matchKey = none := List.find?_eq_none.mpr (by
    intro e mem
    exact fun yes => (Nat.ne_of_lt (cut.before e mem)) (of_decide_eq_true yes))
  have after : r.find? matchKey = none := List.find?_eq_none.mpr (by
    intro e mem
    exact fun yes => (Nat.ne_of_gt (cut.after e mem)) (of_decide_eq_true yes))
  have atKey : BTreeMap.get_key_value core.alloc.AllocatorCloneGlobal
      (core.borrow.Borrow.Blanket Std.U64) ord ord m q = ok h := by
    rw [BTreeMap.get_key_value,run,bind_ok]
    rfl
  rw [BTreeMap.get,atKey,bind_ok]
  change ok (h.map Prod.snd) = ok ((m.entries.find? matchKey).map Prod.snd)
  rw [cut.join,List.find?_append,List.find?_append,before,after]
  cases h with
  | none => rfl
  | some e =>
    have same : matchKey e = true := decide_eq_true (cut.equal e rfl)
    simp [same]

theorem lookupField {m : Layout} (v : Maps m) (q : OldOffset) :
    m.field q = ok (exactKey m.fields.entries q) := get m.fields q fieldOrd v.fields

theorem lookupBody {m : Layout} (v : Maps m) (q : OldBody) :
    m.body q = ok (exactKey m.bodies.entries q) := get m.bodies q bodyOrd v.bodies

theorem lookupPrevious {m : Layout} (v : Maps m) (q : OldOffset) :
    m.preceding q = ok (preceding m q) := by
  obtain ⟨l,h,r,cut,_,run,_⟩ := BTreeMap.boundary core.alloc.AllocatorCloneGlobal bodyOrd
    m.bodies q v.bodies v.fresh v.size
  let le := fun e : Std.U64 × Body => decide (e.1.val ≤ q.val)
  have keep : (l ++ h.toList).filter le = l ++ h.toList := by
    rw [List.filter_eq_self]
    intro e mem
    apply decide_eq_true
    rcases List.mem_append.mp mem with first|last
    · exact Nat.le_of_lt (cut.before e first)
    · exact Nat.le_of_eq (cut.equal e (by simpa using last))
  have drop : r.filter le = [] := by
    rw [List.filter_eq_nil_iff]
    intro e mem yes
    exact Nat.not_le.mpr (cut.after e mem) (of_decide_eq_true yes)
  have sorted : preceding m q = (l ++ h.toList).getLast? := by
    change (m.bodies.entries.filter le).getLast? = _
    rw [cut.join,List.filter_append,keep,drop,List.append_nil]
  unfold Layout.preceding
  rw [run,sorted]
  simp [Range.next_back]

theorem previousBound {m : Layout} {q : OldOffset} {k : OldBody} {b : Body}
    (found : preceding m q = some (k,b)) :
    (k,b) ∈ m.bodies.entries ∧ k.val ≤ q.val := by
  simpa using (List.mem_filter.mp (List.mem_of_getLast? found))

#print axioms lookupField
#print axioms lookupBody
#print axioms lookupPrevious

end Wasm.Reframe
