import DriverRepeatShard
import DriverRepeatRefusal

/-! Project the selected worker before the drain. The state may retain
all names. Only the slot read at this visit and the reporter's vector
are observed. In particular, no error or final rank is an input. -/
namespace LinkReference.Equivalence.DriverRepeatInstall
open DriverRepeatShard DriverRepeatRefusal LinkBinding.Mir

variable {K X E : Type} {v : View K}

/-- Recover the whole walk, including order. Membership alone would
allow another visit between the definitions or a second visit to either. -/
theorem pair {id : Nat} (files : v.files = 2)
    (one : ∀ f, f < 2 → (positions (v.span f)).length = 1)
    (left : Member v id 0 1) (right : Member v id 1 1) :
    ∃ a b, places v.span v.files = [a,b] ∧
      a.1 = 0 ∧ v.nameAt a = id ∧ v.symbol a = 1 ∧
      b.1 = 1 ∧ v.nameAt b = id ∧ v.symbol b = 1 := by
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (one 0 (by decide))
  obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (one 1 (by decide))
  have eq : places v.span v.files = [(0,i),(1,j)] := by
    rw [places,files,show List.range 2 = [0,1] by decide]
    simp [hi,hj]
  obtain ⟨a,ha,fa,na,sa⟩ := left
  obtain ⟨b,hb,fb,nb,sb⟩ := right
  rw [eq] at ha hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals first | contradiction | exact ⟨_,_,eq,rfl,na,sa,rfl,nb,sb⟩

structure Worker (X E : Type) where
  initial : X
  visit : X → Place → X
  rank : X → Nat → Rank
  owner : X → Nat → Option Row
  errors : X → List E
  earlier : X → Place → Bool
  demand : X → Place → Bool

namespace Worker
variable (w : Worker X E)

def result (v : View K) :=
  w.errors ((places v.span v.files).foldl w.visit w.initial)

/-- Local normal-return contract for a surviving regular definition.
This applies equally to weak, permitted and suppressed visits. -/
def UpdateAt (info : Meta) (allow : Bool) (fmt : Row → Bool → E)
    (v : View K) (x : X) (p : Place) (weak : Bool) : Prop :=
  let id := v.nameAt p
  let row : Row := ⟨p.1,v.symbol p,weak⟩
  let old := w.owner x id
  let u := select (w.rank x id) weak false allow false (w.earlier x p) (w.demand x p)
  let y := w.visit x p
  w.rank y id = (if u.rank == 3 then .strong else .weak) ∧
  w.owner y id = (if u.incoming then some row else old) ∧
  w.errors y = w.errors x ++
    (if info.suppressed old row then [] else u.collision.toList.map (fmt row))

/-- The first visit installs the owner regardless of the demand bit.
The next visit reads that same local slot. -/
theorem reported {info : Meta} {fmt : Row → Bool → E} {id : Nat}
    (files : v.files = 2) (one : ∀ f, f < 2 → (positions (v.span f)).length = 1)
    (left : Member v id 0 1) (right : Member v id 1 1)
    (fresh : w.rank w.initial id = .undef) (empty : w.errors w.initial = [])
    (updates : ∀ before p after, places v.span v.files = before ++ p :: after →
      v.nameAt p = id → p.1 < 2 → v.symbol p = 1 →
      w.UpdateAt info false fmt v (before.foldl w.visit w.initial) p false)
    (clear : info.suppressed (some ⟨0,1,false⟩) ⟨1,1,false⟩ = false) :
    w.result v = [fmt ⟨1,1,false⟩ false] := by
  obtain ⟨a,b,eq,fa,na,sa,fb,nb,sb⟩ := pair files one left right
  have first := updates [] a [b] eq na (by omega) sa
  have next := updates [a] b [] eq nb (by omega) sb
  simp only [List.foldl_nil,UpdateAt,na,fa,sa,fresh,empty,select] at first
  simp only [List.foldl_cons,List.foldl_nil,UpdateAt,nb,fb,sb] at next
  rw [result,eq]
  cases hd : w.demand w.initial a <;>
    simp [hd] at first <;>
    simpa [first.1,first.2.1,first.2.2,select,clear] using next.2.2

end Worker

#print axioms pair
#print axioms Worker.reported
end LinkReference.Equivalence.DriverRepeatInstall
