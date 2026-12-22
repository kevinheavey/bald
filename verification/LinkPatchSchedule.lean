import LinkPatchOrder
import LinkHistoryStores

/-! Replay the patch with gaps split and in reverse order. Prove agreement
with the in-place producer used by the static and dynamic histories and with
every other interleaving, independently of the observed final file. -/
namespace LinkPatch.Parallel
open Relr Relr.Store Relr.Elf LinkObjects.Observed

def run (old data : ByteArray) : Except String ByteArray := do
  let ops ← readPlan data old.size
  if !prepare old.size ops then throw "unsafe window schedule"
  let pieces := splitAll 8192 (ops.flatMap Copy.writes)
  let some out := ByteStore.batch old pieces.reverse | throw "invalid copy"
  return out

structure Result (old data out : ByteArray) (ops : List Copy) : Prop where
  read : readPlan data old.size = .ok ops
  safe : prepare old.size ops
  serial : program data old.size = .ok (ops.flatMap Copy.writes)
  wrote : ByteStore.batch old (ops.flatMap Copy.writes) = some out
  size : out.size = old.size
  contents : bytes out = queue (bytes old) (ops.flatMap Copy.writes)

variable {old data out : ByteArray} {ops : List Copy}

theorem total (old : ByteArray) (read : readPlan data old.size = .ok ops)
    (ok : prepare old.size ops) :
    ∃ out, run old data = .ok out ∧ Result old data out ops := by
  obtain ⟨apart,room⟩ := isolation ok
  obtain ⟨b,serial,parallel,size,contents⟩ := complete old apart room
    (List.reverse_perm (l := splitAll 8192 (ops.flatMap Copy.writes)))
  have ready : ops.all (Copy.ready old.size) :=
    List.all_eq_true.mpr fun c h => (Bool.and_eq_true ..).mpr
      ⟨decide_eq_true ((checked ok).1 c h).1,((checked ok).1 c h).2.1⟩
  refine ⟨b,?_,read,ok,?_,serial,size,contents⟩
  · simp [run,read,ok,parallel,Bind.bind,Except.bind,pure,Except.pure]
  · simp [program,read,ready,Bind.bind,Except.bind,pure,Except.pure]

theorem sound (h : run old data = .ok out) : ∃ ops, Result old data out ops := by
  cases read : readPlan data old.size with
  | error => simp [run,read,Bind.bind,Except.bind] at h
  | ok ops =>
    by_cases ok : prepare old.size ops
    · obtain ⟨b,ran,result⟩ := total old read ok
      rw [ran] at h
      cases h
      exact ⟨ops,result⟩
    · simp [run,read,ok,Bind.bind,Except.bind] at h

theorem Result.produced (r : Result old data out ops) :
    Produced (some old) .patch (.patch old data) out :=
  .patch rfl r.serial r.wrote

theorem Result.schedule (r : Result old data out ops) {stride : Nat} {order : List Write}
    (ran : order.Perm (splitAll stride (ops.flatMap Copy.writes))) :
    ByteStore.batch old order = some out := by
  obtain ⟨apart,room⟩ := isolation r.safe
  obtain ⟨b,serial,parallel,_⟩ := complete old apart room ran
  rw [r.wrote] at serial
  exact parallel.trans serial.symm

theorem untouched {n} (safe : prepare n ops) (before : File) (p : Nat)
    (other : ∀ c ∈ ops, p < c.base ∨ c.base+c.input.length ≤ p) :
    queue before (ops.flatMap Copy.writes) p = before p := by
  apply Store.frame
  intro w mem
  obtain ⟨c,h,k⟩ := List.mem_flatMap.mp mem
  obtain ⟨lo,hi⟩ := ranges c.base c.input (((checked safe).1 c h).2.1) k
  have := other c h
  unfold stop at hi
  omega

/-- Only this contribution can touch this address. In particular the
old value seen in a relocation window is from the preceding publication,
regardless of how the workers split up the surrounding copies. -/
theorem inside {n} (safe : prepare n ops) (before : File) {c : Copy} (m : c ∈ ops)
    (i : Nat) (inside : i < c.input.length) :
    queue before (ops.flatMap Copy.writes) (c.base+i) = if protectedAt c.windows i then before (c.base+i)
      else c.input[i] := by
  obtain ⟨pass,sep⟩ := checked safe
  have ready : ∀ x ∈ ops, x.ready n := fun x h =>
    (Bool.and_eq_true ..).mpr ⟨decide_eq_true (pass x h).1,(pass x h).2.1⟩
  have member : c ∈ tasks ops := List.mem_filter.mpr ⟨m,by
    have ne : c.input ≠ [] := fun h => by simp [h] at inside
    simp [ne]⟩
  obtain ⟨pre,post,order⟩ := List.append_of_mem member
  have skip (xs : List Copy) (part : ∀ x ∈ xs, x ∈ tasks ops)
      (apart : ∀ x ∈ xs, Separated c x ∨ Separated x c) (f : File) :
      queue f (xs.flatMap Copy.writes) (c.base+i) = f (c.base+i) := by
    apply Store.frame
    intro w hw
    obtain ⟨x,h,k⟩ := List.mem_flatMap.mp hw
    obtain ⟨lo,hi⟩ := ranges x.base x.input (pass x (List.mem_filter.mp (part x h)).1).2.1 k
    have := apart x h
    unfold Separated at this
    unfold stop at hi
    omega
  rw [order,List.pairwise_append,List.pairwise_cons] at sep
  rw [← active ops ready,order,List.flatMap_append,List.flatMap_cons,
    queue_append,queue_append,skip post (fun _ h => by rw [order]; simp [h])
      (fun x h => .inl (sep.2.1.1 x h)),Copy.writes,
    LinkPatch.byte _ _ _ (pass c m).2.1 i inside,skip pre (fun _ h => by rw [order]; simp [h])
      (fun x h => .inr (sep.2.2 x h _ List.mem_cons_self))]
  simp

theorem Result.outside (r : Result old data out ops) (p : Nat)
    (other : ∀ c ∈ ops, p < c.base ∨ c.base+c.input.length ≤ p) :
    bytes out p = bytes old p := by
  rw [r.contents,untouched r.safe _ p other]

theorem Result.byte (r : Result old data out ops) {c : Copy} (m : c ∈ ops)
    (i : Nat) (inside : i < c.input.length) :
    bytes out (c.base+i) = if protectedAt c.windows i then bytes old (c.base+i)
      else c.input[i] := by
  rw [r.contents,Parallel.inside r.safe _ m i inside]

end LinkPatch.Parallel
