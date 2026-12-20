import DynDtvRuntime

/-! glibc elf/dl-tls.c allocate_dtv_entry. Track both the user address
and the original allocation. Separating just the usable bytes would miss
a collision with the alignment padding of an outstanding allocation. -/
namespace Relr.Dynamic.Alloc

abbrev limit : Nat := 2^64
abbrev Key := Nat × Nat × Nat

structure Chunk where
  owner : Key
  alignment : Nat
  size : Nat
  raw : Nat
  capacity : Nat
  value : Nat
  deriving DecidableEq, Repr

def direct (a : Nat) := a ≤ 16 && (a &&& (a-1)) == 0
def roundup (p a : Nat) := a * ((p + (a-1)) / a)

def request (a n : Nat) : Option Nat :=
  if direct a then some n else
    let amount := (n+a) % limit
    if amount < n then none else some amount

def entry (k : Key) (a n p : Nat) : Option Chunk := do
  let cap ← request a n
  if p = 0 then none else
    return ⟨k,a,n,p,cap,if direct a then p else roundup p a⟩

theorem overflow {a n : Nat} (ha : a < limit) (hn : n < limit) :
    request a n = none ↔ direct a = false ∧ limit ≤ n+a := by
  unfold request
  by_cases d : direct a
  · simp [d]
  have small : (n+a) % limit < n ↔ limit ≤ n+a := by
    unfold limit at *
    omega
  simp [d,small]

private theorem aligned (a p : Nat) (ha : 0 < a) :
    p ≤ roundup p a ∧ roundup p a < p+a ∧ roundup p a % a = 0 := by
  have div := Nat.div_add_mod (p + (a-1)) a
  have rem := Nat.mod_lt (p + (a-1)) ha
  unfold roundup
  exact ⟨by omega,by omega,Nat.mul_mod_right ..⟩

private theorem divisor {a : Nat} (ha : 0 < a) (d : direct a) : a ∣ 16 := by
  have h : ∀ i : Fin 17, 0 < i.val → direct i.val → 16 % i.val = 0 := by decide
  have r := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp d).1
  exact Nat.dvd_of_mod_eq_zero (h ⟨a,by omega⟩ ha d)

def Safe (c : Chunk) :=
  0 < c.raw ∧ c.raw ≤ c.value ∧ c.value % c.alignment = 0 ∧
    c.value+c.size ≤ c.raw+c.capacity ∧ c.raw+c.capacity ≤ limit

theorem placement {k : Key} {a n p : Nat} {c : Chunk}
    (ha : 0 < a) (wa : a < limit) (wn : n < limit) (align : p % 16 = 0)
    (got : entry k a n p = some c) (fit : p+c.capacity ≤ limit) :
    c.owner = k ∧ c.alignment = a ∧ c.size = n ∧ c.raw = p ∧ Safe c := by
  have cap : request a n = some (if direct a then n else n+a) := by
    by_cases d : direct a
    · simp [request,d]
    have live : request a n ≠ none := by
      intro bad
      simp [entry,bad] at got
    have enough : n+a < limit := by
      apply Nat.lt_of_not_ge; intro h
      exact live ((overflow wa wn).mpr ⟨by simpa using d,by omega⟩)
    simp [request,d,Nat.mod_eq_of_lt enough]
  unfold entry at got
  rw [cap] at got
  by_cases hp : p = 0
  · simp [hp] at got
  simp [hp] at got
  subst c
  simp only [Safe,true_and] at fit ⊢
  by_cases d : direct a
  · simp only [d,ite_true] at fit ⊢
    exact ⟨by omega,Nat.le_refl _,Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (divisor ha d) (Nat.dvd_of_mod_eq_zero align)),Nat.le_refl _,fit⟩
  · simp only [d,Bool.false_eq_true,ite_false] at fit ⊢
    obtain ⟨lo,hi,ali⟩ := aligned a p ha
    exact ⟨by omega,lo,ali,by omega,fit⟩

def apart (x y : Chunk) :=
  x.owner != y.owner &&
    (x.raw+x.capacity ≤ y.raw || y.raw+y.capacity ≤ x.raw)

abbrev Heap := List Chunk

def alloc (xs : Heap) (k : Key) (a n p : Nat) : Option Heap := do
  let c ← entry k a n p
  if 0 < a ∧ a < limit ∧ n < limit ∧ p % 16 = 0 ∧ p+c.capacity ≤ limit ∧
     xs.all (apart c) then some (c::xs) else none

def release (xs : Heap) (k : Key) (p : Nat) : Option Heap := do
  let c ← xs.find? fun x => x.owner == k
  if p == c.raw then some (xs.filter fun x => x.owner != k) else none

inductive Reachable : Heap → Prop where
  | empty : Reachable []
  | add : Reachable xs → alloc xs k a n p = some ys → Reachable ys
  | free : Reachable xs → release xs k p = some ys → Reachable ys

theorem returned {xs ys : Heap} {k : Key} {p : Nat} (h : release xs k p = some ys) :
    (∃ c ∈ xs, c.owner = k ∧ c.raw = p) ∧ ∀ c, c ∈ ys ↔ c ∈ xs ∧ c.owner ≠ k := by
  unfold release at h
  cases found : xs.find? (fun x => x.owner == k) with
  | none => simp [found] at h
  | some c =>
    simp [found] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨⟨c,List.mem_of_find?_eq_some found,(by simpa using List.find?_some found),rfl⟩,by simp⟩

theorem isolation {xs : Heap} (h : Reachable xs) :
    (∀ c ∈ xs, Safe c) ∧ xs.Pairwise (fun x y => apart x y = true) := by
  induction h with
  | empty => simp
  | @add xs k a n p ys _ op ih =>
    unfold alloc at op
    cases found : entry k a n p with
    | none => simp [found] at op
    | some c =>
      simp only [found,Option.bind_eq_bind,Option.bind_some] at op
      split at op
      · rename_i ok
        obtain ⟨ha,wa,wn,align,fit,other⟩ := ok
        cases op
        have hc := (placement ha wa wn align found fit).2.2.2.2
        exact ⟨List.forall_mem_cons.mpr ⟨hc,ih.1⟩,
          List.pairwise_cons.mpr ⟨List.all_eq_true.mp other,ih.2⟩⟩
      · cases op
  | @free xs k p ys _ op ih =>
    unfold release at op
    cases found : xs.find? (fun x => x.owner == k) with
    | none => simp [found] at op
    | some c =>
      simp [found] at op
      obtain ⟨_,rfl⟩ := op
      exact ⟨fun x hx => ih.1 _ (List.mem_filter.mp hx).1,ih.2.filter _⟩

theorem install {xs : Heap} {w : Dtv.World} {tp id off : Nat} {m : Dtv.Image}
    (heap : Reachable xs) (live : w.live id = some m) (ready : Dtv.Reachable w)
    (miss : Dtv.visible w tp id = none) (width : tp < limit) (bound : off < m.data.length)
    {c : Chunk} (hc : c ∈ xs) (owner : c.owner = (tp,id,m.generation))
    (align : c.alignment = m.align) (pos : 0 < m.align) (len : c.size = m.data.length) :
    ∃ next x, Dtv.access w tp id m.generation off c.value = some next ∧
      Dtv.Reachable next ∧ next.seen tp = w.epoch ∧ Dtv.visible next tp id = some x ∧
      x.data = m.data ∧ Dtv.gd x off = c.value+off ∧ Dtv.desc x tp off = c.value+off ∧
      c.owner = (tp,id,m.generation) := by
  have a := (isolation heap).1 _ hc
  unfold Safe at a
  have fit : Dtv.fits m c.value := ⟨pos,by omega,by rw [← align]; exact a.2.2.1,
    by rw [← len]; exact Nat.le_trans a.2.2.2.1 a.2.2.2.2⟩
  obtain ⟨v,x,step,r,epoch,hv,d,g,t⟩ := Dtv.installed ready live miss width bound fit
  exact ⟨v,x,step,r,epoch,hv,d,g,t,owner⟩

end Relr.Dynamic.Alloc
