import LinkPatchDecision

/-! Validate the decisions before comparing any result bytes.
The first plan includes comparisons which left no operation at all.
The second plan comes from the validated writer. -/
namespace LinkPatch.Decision
open Relr Relr.Store Relr.Elf LinkObjects LinkObjects.Observed

def Choice.tag : Choice → Nat
  | .unchanged => 0
  | .window => 1
  | .gaps _ => 2

def report (f : File) (s : Source) : Nat :=
  (if s.executable then 3 else 0) + (decideFor f s).tag

def run (old raw flags data : ByteArray) : Except String ByteArray := do
  let copies ← readPlan raw old.size
  let tags := read (bytes flags) 0 flags.size
  need (Parallel.prepare old.size copies) "invalid comparison regions"
  need (decide (tags.length = copies.length)) "missing comparison result"
  let src := copies.zipWith (fun c t => Source.mk c (decide (3 ≤ t))) tags
  need (decide (tags = src.map (report (bytes old)))) "wrong comparison result"
  let writes ← program data old.size
  need (decide (writes = select (bytes old) src)) "wrong comparison writes"
  let some out := ByteStore.batch old writes | throw "invalid comparison write"
  return out

structure Verified (old raw flags data out : ByteArray) (src : List Source) : Prop where
  decisions : read (bytes flags) 0 flags.size = src.map (report (bytes old))
  whole : Parallel.Result old raw out (src.map Source.copy)
  validated : program data old.size = .ok (select (bytes old) src)
  wrote : ByteStore.batch old (select (bytes old) src) = some out

variable {old raw flags data out : ByteArray} {src : List Source}

private theorem zipped (ops : List Copy) (tags : List Nat) (same : tags.length = ops.length) :
    (ops.zipWith (fun c t => Source.mk c (decide (3 ≤ t))) tags).map Source.copy = ops := by
  induction ops generalizing tags with
  | nil => simp
  | cons c cs ih =>
    cases tags with
    | nil => contradiction
    | cons t ts => simp [ih ts (Nat.succ.inj same)]

theorem sound (ran : run old raw flags data = .ok out) :
    ∃ src, Verified old raw flags data out src := by
  obtain ⟨ops,decoded,rest⟩ := bind_read ran
  obtain ⟨_,safe,rest⟩ := bind_read rest
  obtain ⟨_,length,rest⟩ := bind_read rest
  obtain ⟨_,decision,rest⟩ := bind_read rest
  obtain ⟨ws,planned,rest⟩ := bind_read rest
  obtain ⟨_,selected,rest⟩ := bind_read rest
  let tags := read (bytes flags) 0 flags.size
  let xs := ops.zipWith (fun c t => Source.mk c (decide (3 ≤ t))) tags
  have eq : xs.map Source.copy = ops := zipped _ _ (of_decide_eq_true (LinkObjects.checked length))
  have pass : Parallel.prepare old.size (xs.map Source.copy) := eq.symm ▸ LinkObjects.checked safe
  have isPlan : ws = select (bytes old) xs := of_decide_eq_true (LinkObjects.checked selected)
  cases applied : ByteStore.batch old ws with
  | none => simp [applied] at rest
  | some b =>
    simp only [applied,pure,Except.pure,Except.ok.injEq] at rest
    subst b
    rw [isPlan] at planned applied
    obtain ⟨y,made,fullWrite,_⟩ := exact old xs pass
    rw [applied] at made
    cases made
    obtain ⟨z,_,result⟩ := Parallel.total old (eq.symm ▸ decoded) pass
    unfold full at fullWrite
    rw [result.wrote] at fullWrite
    cases fullWrite
    exact ⟨xs,of_decide_eq_true (LinkObjects.checked decision),result,planned,applied⟩

theorem Verified.publication (h : Verified old raw flags data out src) :
    Produced (some old) .patch (.patch old data) out ∧
    Produced (some old) .patch (.patch old raw) out :=
  ⟨.patch rfl h.validated h.wrote,h.whole.produced⟩

theorem Verified.byte (h : Verified old raw flags data out src)
    {s : Source} (mem : s ∈ src) (i : Nat) (bound : i < s.copy.input.length) :
    bytes out (s.copy.base+i) =
      if protectedAt s.copy.windows i then bytes old (s.copy.base+i)
      else s.copy.input[i] :=
  h.whole.byte (List.mem_map_of_mem mem) i bound

end LinkPatch.Decision
