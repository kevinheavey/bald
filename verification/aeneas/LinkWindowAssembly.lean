import LinkWindowLocal
import LinkWindowVolume

/-! Execute the extracted mutable splitter over an arbitrary sorted
permutation. Workers see disjoint sub-slices. The order used to evaluate
the two independent updates does not feed either result to the other. -/
namespace LinkPatch.Workers
open Aeneas Aeneas.Std Result Relr.Store Partition

def run : List Copy → Nat → Block → Result Block
  | [], _, b => ok b
  | c::cs, pos, b => do
    let ((s,t),back) ← PatchSplit.split_piece b (index pos) (index c.base) (index (finish c))
    let x ← worker c s
    let y ← run cs (finish c) t
    ok (back (x,y))

structure Effect (cs : List Copy) (pos n : Nat) (f g : File) : Prop where
  sorted : cs.Pairwise (fun x y => finish x ≤ y.base)
  valid : ∀ c ∈ cs, pos ≤ c.base ∧ finish c ≤ n ∧ LinkPatch.valid c.input.length 0 c.windows
  output : ∀ c ∈ cs, ∀ i (h : i < c.input.length),
    g (c.base+i) = if protectedAt c.windows i then f (c.base+i) else c.input[i]
  frame : ∀ p, pos ≤ p → p < n → (∀ c ∈ cs, p < c.base ∨ finish c ≤ p) → g p = f p

variable {c : Copy} {cs : List Copy} {pos n : Nat} {f g : File}

theorem Effect.tail (h : Effect (c::cs) pos n f g) : Effect cs (finish c) n f g where
  sorted := (List.pairwise_cons.mp h.sorted).2
  valid x m := ⟨(List.pairwise_cons.mp h.sorted).1 x m,(h.valid x (List.mem_cons_of_mem c m)).2⟩
  output x m := h.output x (List.mem_cons_of_mem c m)
  frame p lo hi rest := by
    have first := (h.valid c List.mem_cons_self).1
    have le : c.base ≤ finish c := Nat.le_add_right ..
    apply h.frame p (by omega) hi
    exact List.forall_mem_cons.mpr ⟨.inr lo,rest⟩

theorem Effect.gap (h : Effect (c::cs) pos n f g) {b : Block}
    (src : At b f pos) : BytesAt (b.val.take (c.base - pos)) g pos := by
  intro i hi
  have room := (h.valid c List.mem_cons_self).2.1
  have le : c.base ≤ finish c := Nat.le_add_right ..
  have bound := hi
  simp only [List.length_take] at bound
  rw [List.getElem_take,src,h.frame _ (by omega) (by omega)]
  refine List.forall_mem_cons.mpr ⟨.inl (by omega),?_⟩
  intro x m
  have := (List.pairwise_cons.mp h.sorted).1 x m
  exact .inl (by omega)

set_option maxHeartbeats 800000 in
theorem assemble (host : n ≤ Std.Usize.max) (e : Effect cs pos n f g) (b : Block)
    (size : pos + b.val.length = n) (source : At b f pos) :
    ∃ out, run cs pos b = ok out ∧ out.val.length = b.val.length ∧ At out g pos := by
  induction cs generalizing pos b with
  | nil =>
    refine ⟨b,rfl,rfl,?_⟩
    intro i hi
    rw [source,e.frame _ (by omega) (by omega) (by simp)]
  | cons c cs ih =>
    obtain ⟨lo,hi,sorted⟩ := e.valid c List.mem_cons_self
    have grew : c.base ≤ finish c := Nat.le_add_right ..
    have a := value (show pos ≤ Std.Usize.max by omega)
    have d := value (show c.base ≤ Std.Usize.max by omega)
    have z := value (show finish c ≤ Std.Usize.max by omega)
    obtain ⟨s,t,back,cut,len,rest,head,suffix,put⟩ := split b (index pos) (index c.base)
      (index (finish c)) (by omega) (by omega) (by change _ ≤ _ + b.val.length; omega)
    simp only [a,d,z,Slice.length] at len rest head suffix put
    have sl : s.val.length = c.input.length := by simp [len,finish]
    have left : At s f c.base := by
      rw [At,head]
      simpa [Nat.add_sub_of_le lo] using
        ((BytesAt.drop source (c.base-pos)).take (finish c - c.base))
    have right : At t f (finish c) := by
      rw [At,suffix]
      simpa [Nat.add_sub_of_le (show pos ≤ finish c by omega)] using
        (BytesAt.drop source (finish c-pos))
    obtain ⟨x,copied,xlen,here⟩ := copy c s sl sorted f g left (e.output c List.mem_cons_self)
    obtain ⟨y,done,ylen,there⟩ := ih e.tail t (by omega) right
    obtain ⟨updated,outlen⟩ := put x y xlen ylen
    refine ⟨back (x,y),?_,outlen,?_⟩
    · simp [run,cut,copied,done]
    rw [At,updated]
    apply BytesAt.join
    · apply BytesAt.join (e.gap source)
      rw [List.length_take,show pos + min (c.base-pos) b.val.length = c.base by omega]
      exact here
    · rw [List.length_append,List.length_take]
      have last : finish c = c.base + x.val.length := by rw [xlen,sl]; rfl
      rw [show pos + (min (c.base-pos) b.val.length + x.val.length) = finish c by omega]
      exact there

end LinkPatch.Workers
#print axioms LinkPatch.Workers.assemble
