import DriverMissingWalkMerge

/-! Observe local numbers at input coordinates, before GNU takes bounds.
The successful shard walks and the representation of the lookup primitive
remain separate obligations. No diagnostic result is used. -/
namespace LinkReference.Equivalence.DriverMissingWalk

variable {α β : Type}

/-- The three index spaces are physical file/symbol, local to a shard,
and absolute in the merged table. -/
structure Data (α β : Type) where
  rows : Nat → List α
  number : Nat → Nat → Option Nat
  copy : α → β
  name : β → Key
  zero : β → Bool
  probe : Key → Option Nat

namespace Data
variable (d : Data α β)

def globals := joined d.rows d.copy
def look := checked d.name d.globals d.probe

def Recorded (s f i : Nat) (key : Key) (undef : Bool) : Prop :=
  ∃ n h, d.number f i = some n ∧ shown d.rows s n = some h ∧
    d.name (d.copy h) = key ∧ d.zero (d.copy h) = undef ∧
    d.probe key = some (base d.rows s + n)

def absolute (s f i : Nat) := (d.number f i).map (base d.rows s + ·)

theorem hit {s f i key undef} (atRow : d.Recorded s f i key undef) :
    Hit d.name d.zero d.globals d.probe key undef ∧
    d.look key = d.absolute s f i := by
  obtain ⟨n,h,num,here,named,rank,probe⟩ := atRow
  have read : d.globals[base d.rows s + n]? = some (d.copy h) := slot _ _ here
  exact ⟨⟨_,_,probe,read,named,rank⟩,by simp [look,checked,absolute,probe,read,named,guard,num]⟩

/-- These conclusions can be used independently. In particular the
settlement bound needs no assumption about the result of settle. -/
structure Ready (route : String → Nat) : Prop where
  size : d.globals.length = 3
  few : ∀ {γ δ : Type} (numbers : List γ) (forced : List δ), numbers = [] → forced = [] →
    d.globals.length + 3 + numbers.length + forced.length < 2^32
  tabled : ∀ n i, d.look n = some i ↔ ∃ g, d.globals[i]? = some g ∧ d.name g = n
  candidate : ∃ k, d.absolute (route "g") 0 2 = some k ∧ d.look missing = some k ∧
    k < d.globals.length ∧ ids d.zero d.globals = [k]
  routed : ∀ s n h, shown d.rows s n = some h → s < 16
  copies : ∀ (P : α → β → Prop), (∀ h, P h (d.copy h)) →
    ∀ s n h g, shown d.rows s n = some h →
      d.globals[base d.rows s + n]? = some g → P h g

theorem ready {route : String → Nat}
    (bounded : ∀ s, s < 16 → (d.rows s).length ≤ (expected route s).flatten.length)
    (left : d.Recorded (route "_start") 0 1 entry false)
    (use_ : d.Recorded (route "g") 0 2 missing true)
    (right : d.Recorded (route "f") 1 1 provider false) : d.Ready route := by
  obtain ⟨useHit,eq⟩ := d.hit use_
  obtain ⟨size,tabled,k,atK,lt,one⟩ := table (capacity d.rows d.copy bounded)
    (d.hit left).1 useHit (d.hit right).1
  refine ⟨size,?_,tabled,⟨k,eq.symm.trans atK,atK,lt,one⟩,
    fun _ _ _ => routed _,fun _ fields _ _ _ _ => copies _ _ fields⟩
  rintro _ _ _ _ rfl rfl
  rw [globals,size,List.length_nil,List.length_nil]
  decide

#print axioms hit
#print axioms ready
end Data
end LinkReference.Equivalence.DriverMissingWalk
