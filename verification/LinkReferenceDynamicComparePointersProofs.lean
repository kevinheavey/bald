import LinkReferenceDynamicComparePointers
import LinkReferenceDynamicCompareScopeProofs
import LinkReferenceDynamicProofs

/-! A pointer field denotes an offset in a particular contribution or
a selected versioned symbol plus an addend. All other bytes must agree.
The two loader histories need not be related. -/
namespace LinkReference.Dynamic.Compare.Pointers
open Relr.Dynamic Relr.Elf

variable {j k l : Job} {b d : ByteArray} {g : Group k b} {h : Group l d}
  {a z n : Nat} {label : String} {p : LocalPointer} {r : Reference}

def PointsTo (j : Job) (g : Group k b) (a : Nat) (p : LocalPointer) :=
  ∃ t, area j g.main p.label = some t ∧ p.addend < t.2 ∧
    (∀ calls, peek 8 (g.after g.main calls).mem (a+p.offset) =
      (g.main.src.bias + (t.1+p.addend)) % 2^64) ∧
    ∀ bias schedule, List.Perm schedule (g.main.rs.map Request.lower) →
      (schedule.map Op.site).count (a+p.offset) = 1 ∧
      peek 8 (relocate (scopeOf g.objects) g.main.mem g.main.rs bias schedule) (a+p.offset) =
        (bias + (t.1+p.addend)) % 2^64

private theorem relative (ready : g.objects.all (bindNow g.objects))
    (ok : Relative j g.main a p) : PointsTo j g a p := by
  obtain ⟨t,whereAt,fit,row⟩ := ok
  refine ⟨t,by simpa using whereAt,fit,?_,?_⟩
  · intro calls
    have live := (((Lazy.group_sound g).2.2 _ (rootInScope g)).2.2.2.2 calls).1
    rcases row with m | m <;> exact live.rows _ m
  · intro bias schedule pm
    have eager := List.all_eq_true.mp ready _ (rootInScope g)
    rcases row with m | m <;> exact (apply_sound eager bias pm).1 _ m

def SelectedAt (g : Group k b) (a : Nat) (r : Reference)
    (ref : Scope.Key) (winner : Option Scope.Key) :=
  ∃ s v, Request.mk (a+r.offset) (.absolute s r.addend) ∈ g.main.rs ∧
    Scope.key s = ref ∧ Scope.Chosen (scopeOf g.objects) s winner v ∧
    ∀ calls, peek 8 (g.after g.main calls).mem (a+r.offset) = (v+r.addend) % 2^64

private theorem selected {s : Relr.Dynamic.Symbol}
    (row : Request.mk (a+r.offset) (.absolute s r.addend) ∈ g.main.rs) :
    SelectedAt g a r (Scope.key s) (Scope.winner (scopeOf g.objects) s) := by
  have live := ((Lazy.group_sound g).2.2 _ (rootInScope g)).2.2.2.2
  obtain ⟨v,win,_⟩ := (live []).1.rows _ row
  refine ⟨s,v,row,rfl,Scope.chosen win,?_⟩
  intro calls
  obtain ⟨w,hw,word⟩ := (live calls).1.rows _ row
  have hv := (resolve_iff ..).mpr win
  have other := (resolve_iff ..).mpr hw
  rw [hv] at other
  cases other
  exact word

private theorem stable {i} (away : Untouched g.main i) (calls : List Request) :
    (g.after g.main calls).mem i = g.main.mem i :=
  (((Lazy.group_sound g).2.2 _ (rootInScope g)).2.2.2.2 calls).1.outside i away

/-- For every data region containing an input pointer, recover the
two placements. Symbol and provider identities agree at each absolute
site, even when an alternative image orders the relocations differently. -/
theorem samePointers {libs} (c : Agreement j b libs) (used : label ∈ sources j) :
    let g := c.left
    let h := c.right
    ∃ a z n, area j g.main label = some (a,n) ∧ area j h.main label = some (z,n) ∧
      (∀ p ∈ locals j label, p.offset+8 ≤ n ∧ PointsTo j g a p ∧ PointsTo j h z p) ∧
      (∀ r ∈ symbols j label, r.offset+8 ≤ n ∧ ∃ ref winner,
        SelectedAt g a r ref winner ∧ SelectedAt h z r ref winner) ∧
      ∀ xs ys i, i < n → inside j label i = false →
        (g.after g.main xs).mem (a+i) = (h.after h.main ys).mem (z+i) := by
  obtain ⟨⟨a,n⟩,left,⟨z,m⟩,right,eq,rel,abs,bytes⟩ := c.fields label used
  change n = m at eq
  subst m
  refine ⟨a,z,n,by simpa using left,by simpa using right,?_,?_,?_⟩
  · intro p mem
    obtain ⟨fit,x,y⟩ := rel p mem
    exact ⟨fit,relative c.ready.1 x,relative c.ready.2 y⟩
  · intro r mem
    obtain ⟨fit,s,_,x,t,_,y,ref,win⟩ := abs r mem
    refine ⟨fit,Scope.key s,Scope.winner (scopeOf c.left.objects) s,selected x,?_⟩
    rw [ref,win]
    exact selected y
  · intro xs ys i lt plain
    obtain ⟨la,ra,equal⟩ := bytes i (List.mem_range.mpr lt) plain
    exact (stable (g := c.left) la xs).trans (equal.trans (stable (g := c.right) ra ys).symm)

end LinkReference.Dynamic.Compare.Pointers
