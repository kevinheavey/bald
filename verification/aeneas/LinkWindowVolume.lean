import LinkWindowBudget
import LinkPatchPartition

/-! Fold the translated saturating arithmetic over the validated
contributions. Compare against the size of the actual stores. -/
namespace LinkPatch.Workers
open Aeneas Aeneas.Std Result Parallel Partition

def index (n : Nat) : Std.Usize :=
  if h : n ≤ Std.Usize.max then Std.Usize.ofNatCore n (by scalar_tac) else 0#usize

theorem value {n} (h : n ≤ Std.Usize.max) : (index n).val = n := by
  simp only [index,h,↓reduceDIte]
  scalar_tac

def accumulate : List Copy → Std.Usize → Aeneas.Std.Result Std.Usize
  | [], n => ok n
  | c::cs, n => do
    let k ← PatchSplit.copy_total n (index c.input.length) (index (holes c.windows))
    accumulate cs k

private theorem count {cs : List Copy}
    (safe : ∀ c ∈ cs, c.input.length ≤ Std.Usize.max ∧ valid c.input.length 0 c.windows)
    (k : Std.Usize) :
    ∃ n, accumulate cs k = ok n ∧ n.val = min Std.Usize.max (k.val + work cs) := by
  induction cs generalizing k with
  | nil =>
    have h : k.val ≤ Std.Usize.max := by scalar_tac
    exact ⟨k,rfl,by simp [work,h]⟩
  | cons c cs ih =>
    obtain ⟨room,ok⟩ := safe c List.mem_cons_self
    have ml := measure ok
    obtain ⟨m,step,hm⟩ := total k (index c.input.length) (index (holes c.windows))
    rw [value room,value (show holes c.windows ≤ Std.Usize.max by omega)] at hm
    obtain ⟨n,steps,hn⟩ := ih (fun x h => safe x (List.mem_cons_of_mem c h)) m
    refine ⟨n,by simp [accumulate,step,steps],?_⟩
    rw [hn,hm]
    simp only [work,List.map_cons,List.sum_cons]
    omega

def enough (ops : List Copy) := do
  let bytes ← accumulate ops 0#usize
  PatchSplit.enough_work (index (tasks ops).length) bytes

theorem counted {size : Nat} {ops : List Copy} (pass : prepare size ops)
    (host : size ≤ Std.Usize.max) (fits : ops.length ≤ Std.Usize.max) :
    enough ops = ok (decide (32 ≤ (tasks ops).length ∧
      4194304 ≤ volume (ops.flatMap Copy.writes))) := by
  have bound : (tasks ops).length ≤ Std.Usize.max :=
    Nat.le_trans (List.length_filter_le ..) fits
  have args : ∀ c ∈ ops, c.input.length ≤ Std.Usize.max ∧ valid c.input.length 0 c.windows := by
    intro c h
    obtain ⟨limit,w,_⟩ := (checked pass).1 c h
    exact ⟨by omega,w⟩
  obtain ⟨n,steps,sizeEq⟩ := count args 0#usize
  have large : 4194304 ≤ Std.Usize.max := by scalar_tac
  simp [enough,steps,cutoff,value bound,sizeEq,workload pass,large]

end LinkPatch.Workers
#print axioms LinkPatch.Workers.counted
