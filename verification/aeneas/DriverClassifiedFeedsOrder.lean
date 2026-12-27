import DriverClassifiedFeeds

/-! Enumerate Place calls in the extracted final traversal order.
The section in a delivery is the operand of Place, not its list position. -/
open Aeneas Aeneas.Std
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcDispatch DriverPcHosts
namespace DriverClassifiedFeeds
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Delivery := Nat × Nat × StoreInput.Item

def takePlace (f : Nat) : Mir.Exit → Option Delivery
  | .place j x _ _ _ => some (f,j,x)
  | _ => none

def scan (r : Mir.Classifier) (links : Nat → Nat → Bool) (f : Nat) (obj : Mir.File) :=
  ((Mir.indices false (links f) obj.count).map (r f)).filterMap (takePlace f)

noncomputable def deliveries (r : Mir.Classifier) (links : Nat → Nat → Bool) :=
  (original.map DriverPcDispatch.source).zipIdx.flatMap fun e => scan r links e.2 e.1

def six : List Delivery :=
  [(0,1,text 8#u64),(0,3,data),(0,4,bss),(1,1,text 1#u64),(1,2,data),(1,3,bss)]

theorem order (links : Nat → Nat → Bool) : deliveries row links = six := by
  rw [deliveries,files]
  change scan row links 0 aFile ++ (scan row links 1 bFile ++ []) = _
  have first : (List.range 8).map (row 0) = (List.range 8).map (required 0) :=
    List.map_congr_left fun j h => feeds.1 j (List.mem_range.mp h)
  have second : (List.range 6).map (row 1) = (List.range 6).map (required 1) :=
    List.map_congr_left fun j h => feeds.2 j (List.mem_range.mp h)
  unfold scan
  rw [finalOrder,finalOrder,show aFile.count = 8 from rfl,show bFile.count = 6 from rfl,first,second]
  kernel_rfl

theorem members (links : Nat → Nat → Bool) (f j : Nat) (x : StoreInput.Item) :
    (f,j,x) ∈ deliveries row links ↔
    (f = 0 ∧ ((j = 1 ∧ x = text 8#u64) ∨ (j = 3 ∧ x = data) ∨ (j = 4 ∧ x = bss))) ∨
    (f = 1 ∧ ((j = 1 ∧ x = text 1#u64) ∨ (j = 2 ∧ x = data) ∨ (j = 3 ∧ x = bss))) := by
  rw [order]
  simp only [six,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  tauto

theorem skipped : row 0 2 = .skip ∧ row 1 2 = .place 2 data false false false ∧
    row 0 0 = .skip ∧ row 1 0 = .skip ∧ row 0 5 = .skip ∧ row 0 6 = .skip ∧
    row 0 7 = .skip ∧ row 1 4 = .skip ∧ row 1 5 = .skip := by
  exact ⟨feeds.1 2 (by decide),feeds.2 2 (by decide),feeds.1 0 (by decide),
    feeds.2 0 (by decide),feeds.1 5 (by decide),feeds.1 6 (by decide),
    feeds.1 7 (by decide),feeds.2 4 (by decide),feeds.2 5 (by decide)⟩

theorem orientation (links : Nat → Nat → Bool) :
    (deliveries row links).length = 6 ∧ (0,2,data) ∉ deliveries row links ∧
    (1,2,data) ∈ deliveries row links ∧ ¬ Feeds (fun f j => row (1-f) j) := by
  refine ⟨by rw [order]; rfl,by simp [members],by simp [members],?_⟩
  intro bad
  have h : row 1 2 = .skip := bad.1 2 (by decide)
  rw [skipped.2.1] at h
  cases h

def dropped : Mir.Classifier := fun f j =>
  if f = 0 ∧ j = 3 then decode (DriverPcItems.observe {DriverPcItems.dataA with dropped := true})
  else row f j

theorem reject : dropped 0 3 = .skip ∧ ¬ Feeds dropped ∧ ¬ Classifies (Mir.projected dropped) := by
  have off : dropped 0 3 = .skip := by
    kernel_rfl
  have no : ¬ Classifies (Mir.projected dropped) := by
    intro h
    have bad := h.1 3 (by decide)
    rw [Mir.projected,off] at bad
    cases bad
  exact ⟨off,fun h => no h.inputs,no⟩

#print axioms order
#print axioms members
#print axioms skipped
#print axioms orientation
#print axioms reject
end DriverClassifiedFeeds
