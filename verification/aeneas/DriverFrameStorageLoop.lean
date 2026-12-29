import DriverFrameChoiceMir

/-! Placement writes at the successful sink of the two layout walks.
Use the two machine words of Placement, before any reborrow. For the
packed walk the input to each step is the already decoded class and
its resolved allocation. Unvisited slots in that walk are scratch,
so only a completed conversion can be read as a placement slice. -/
namespace DriverFrameStorage
open DriverFrameChoice

structure Placement where
  outSec : BitVec 32
  offset : BitVec 64
  deriving DecidableEq, Repr

def view (p : Placement) : Row := ⟨p.outSec.toNat,p.offset.toNat⟩

structure Args where
  mapId : BitVec 32
  outputId : BitVec 32
  capacity : outputId.toNat < 2^32 - 3
  offset : BitVec 64

def allocation (a : Args) : Allocation :=
  ⟨⟨a.mapId.toNat,a.mapId.isLt⟩,⟨a.outputId.toNat,a.capacity⟩,a.offset.toNat⟩

def zero : Placement := ⟨0,0⟩

def payload (a : Args) : Choice → Placement
  | .merge => ⟨2,a.mapId.zeroExtend 64⟩
  | .place => ⟨~~~a.outputId,a.offset⟩
  | .unwind => ⟨1,0⟩
  | _ => zero

theorem payload_view (a : Args) (c : Choice) :
    view (payload a c) = write (allocation a) c := by
  cases c <;> try rfl
  simp [view,payload,write,allocation,BitVec.toNat_not]

/-- The serial side lists have no store. The packed pass overwrites even
their slots with a dropped placement. Check the index before mutation. -/
def stores (path : Mir.Path) : Choice → Bool
  | .merge | .unwind | .place => true
  | _ => path == .packed

def update (path : Mir.Path) (c : Nat → Choice) (a : Nat → Args)
    (xs : List Placement) (i : Nat) : Option (List Placement) :=
  if stores path (c i) then
    if i < xs.length then some (xs.set i (payload (a i) (c i))) else none
  else some xs

variable {path : Mir.Path} {c : Nat → Choice} {a : Nat → Args}
  {xs ys : List Placement} {i : Nat} {order : List Nat}

theorem update_exact (run : update path c a xs i = some ys) :
    ys.length = xs.length ∧
    (stores path (c i) → ys[i]? = some (payload (a i) (c i))) ∧
    (∀ j, j ≠ i → ys[j]? = xs[j]?) ∧
    (stores path (c i) = false → ys = xs) := by
  unfold update at run
  split at run
  · rename_i h
    split at run
    · rename_i lt
      cases run
      exact ⟨List.length_set,fun _ => List.getElem?_set_self lt,
        fun _ ne => List.getElem?_set_ne ne.symm,by simp [h]⟩
    contradiction
  · rename_i h
    cases run
    exact ⟨rfl,fun yes => absurd yes h,fun _ _ => rfl,fun _ => rfl⟩

/-- Lasting effect on arbitrary initial storage, including packed scratch.
The order can repeat a delivery with the same operands. -/
theorem effect (run : order.foldlM (update path c a) xs = some ys) :
    ys.length = xs.length ∧ ∀ j, ys[j]? =
      if j ∈ order ∧ stores path (c j) then some (payload (a j) (c j)) else xs[j]? := by
  induction order generalizing xs with
  | nil =>
    cases run
    simp
  | cons i tail ih =>
    cases h : update path c a xs i with
    | none => simp [List.foldlM_cons,h] at run
    | some mid =>
      simp only [List.foldlM_cons,h] at run
      obtain ⟨len,hit,other,idle⟩ := update_exact h
      obtain ⟨size,atRow⟩ := ih run
      refine ⟨size.trans len,fun j => ?_⟩
      rw [atRow]
      by_cases eq : j = i
      · subst j
        cases yes : stores path (c i) with
        | true => simp [hit yes]
        | false => simp [idle yes]
      · simp [eq,other j eq]

/-- Serial storage starts dropped. Packed storage can initially have
arbitrary bits but must visit every slot before the cast. -/
def Ready (path : Mir.Path) (n : Nat) (xs : List Placement) (order : List Nat) : Prop :=
  xs.length = n ∧ match path with
  | .serial => xs = List.replicate n zero
  | .packed => ∀ i < n, i ∈ order

theorem written {n : Nat} (init : Ready path n xs order)
    (run : order.foldlM (update path c a) xs = some ys) (lt : i < n) :
    ys[i]? = some (if i ∈ order then payload (a i) (c i) else zero) := by
  rw [(effect run).2]
  obtain ⟨_,start⟩ := init
  cases path with
  | serial =>
    change xs = _ at start
    subst xs
    cases h : c i <;> simp [stores,payload,lt,apply_ite some]
  | packed =>
    have mem : i ∈ order := start i lt
    cases h : c i <;> simp [stores,mem]

theorem correspondence {n : Nat} (init : Ready path n xs order)
    (run : order.foldlM (update path c a) xs = some ys) :
    ys.map view = loop n c (allocation ∘ a) order := by
  apply List.ext_getElem?
  intro j
  by_cases lt : j < n
  · rw [List.getElem?_map,written init run lt,slot _ _ _ _ _ lt]
    split
    · exact congrArg some (payload_view _ _)
    · rfl
  · have len := (effect run).1.trans init.1
    rw [List.getElem?_eq_none (by rw [List.length_map,len]; omega),
        List.getElem?_eq_none (by rw [size]; omega)]

#print axioms update_exact
#print axioms effect
#print axioms written
#print axioms correspondence
end DriverFrameStorage
