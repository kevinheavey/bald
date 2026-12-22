import LinkPatchLaunch

/-! Compare actual and predicted operations without assuming any order
of section enumeration. A difference in protected bytes matters to
this test even when no worker would copy them to the output. -/
namespace LinkPatch.Queue
open Relr Relr.Elf Relr.Store LinkObjects Partition

private def key (c : Copy) :=
  (c.base,c.input,c.windows.map fun w => (w.start,w.stop))

private def recover (p : Nat × List Nat × List (Nat × Nat)) : Copy :=
  ⟨p.1,p.2.1,p.2.2.map fun w => ⟨w.1,w.2⟩⟩

def ordered (xs : List Copy) := xs.mergeSort fun x y => x.base ≤ y.base

def same (xs ys : List Copy) := (ordered xs).map key == (ordered ys).map key

theorem permutation {xs ys : List Copy} (h : same xs ys) : xs.Perm ys := by
  have eq := congrArg (List.map recover) (eq_of_beq h)
  have round : recover ∘ key = id := by
    funext c
    simp [recover,key,List.map_map,Function.comp_def]
  simp only [List.map_map,round,List.map_id] at eq
  have left : (ordered xs).Perm xs := List.mergeSort_perm ..
  have right : (ordered ys).Perm ys := List.mergeSort_perm ..
  rw [eq] at left
  exact left.symm.trans right

theorem safe {xs ys : List Copy} {n} (p : xs.Perm ys) (ok : Parallel.prepare n ys) :
    Parallel.prepare n xs := by
  simp only [Parallel.prepare,Bool.and_eq_true,List.all_eq_true,
    LinkReference.Intervals.separated,List.pairwise_map] at ok ⊢
  refine ⟨fun c mem => ok.1 c (p.mem_iff.mp mem),?_⟩
  exact ((p.filter _).pairwise_iff (R := Parallel.Separated) (fun h => Or.symm h)).mpr ok.2

theorem branch {xs ys : List Copy} (p : xs.Perm ys) (here : Bool) (k : Nat) :
    eligible here k true xs = eligible here k true ys := by
  have task : (Parallel.tasks xs).length = (Parallel.tasks ys).length := (p.filter _).length_eq
  have bytes : work xs = work ys := (p.map (fun c : Copy => c.input.length - holes c.windows)).sum_nat
  rw [eligible,eligible,pool,pool,p.length_eq,task,bytes]

private def push (b : ByteArray) (n : Nat) :=
  (List.range 8).foldl (fun acc i => acc.push ((n >>> (8*i)).toUInt8)) b

private def emit (b : ByteArray) (c : Copy) :=
  let header := push (push (push b c.base) c.input.length) c.windows.length
  let body := c.input.foldl (fun acc x => acc.push x.toUInt8) header
  c.windows.foldl (fun acc w => push (push acc w.start) w.stop) body

def encode (n : Nat) (ops : List Copy) :=
  ops.foldl emit (push (push .empty n) ops.length)

/-- Read back the encoding before using it as a forecast. The same
test also compares a differently ordered native program. -/
def verify (n : Nat) (ops : List Copy) (data : ByteArray) : Except String Unit := do
  let xs ← readPlan data n
  need (same xs ops) "different window queue"

theorem checked {n ops data} (valid : verify n ops data = .ok ()) :
    ∃ xs, readPlan data n = .ok xs ∧ xs.Perm ops := by
  obtain ⟨xs,read,ok⟩ := bind_read valid
  exact ⟨xs,read,permutation (LinkObjects.checked ok)⟩

def compare (size : Nat) (forecast observed : ByteArray) : Except String Unit := do
  let expected ← readPlan forecast size
  verify size expected observed

theorem transfer {n ops predicted captured} (issued : verify n ops predicted = .ok ())
    (observed : compare n predicted captured = .ok ()) : verify n ops captured = .ok () := by
  obtain ⟨a,read,first⟩ := bind_read issued
  obtain ⟨_,sameRead,second⟩ := bind_read observed
  cases Except.ok.inj (sameRead.symm.trans read)
  obtain ⟨b,found,ok⟩ := bind_read second
  have match₁ := eq_of_beq (LinkObjects.checked first)
  have match₂ := eq_of_beq (LinkObjects.checked ok)
  have pass : same b ops := beq_iff_eq.mpr (match₂.trans match₁)
  simp [verify,found,pass,need,Bind.bind,Except.bind]

variable {old : ByteArray} {before now : List ByteArray} {p : Predict.Prediction}
    {hashed : Bool} {data : ByteArray}

/-- Every matching queue is executable, chooses the same worker
branch and realizes the predicted publication exactly. -/
theorem applied (made : Predict.predict old before now hashed = .ok p)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (valid : verify old.size (Launch.windows (bytes old) p.edits) data = .ok ()) :
    let ops := Launch.windows (bytes old) p.edits
    Parallel.run old data = .ok p.out ∧
    ∃ xs, Parallel.Result old data p.out xs ∧ xs.Perm ops ∧
      ∀ here k, eligible here k true xs = eligible here k true ops := by
  obtain ⟨xs,read,perm⟩ := checked valid
  obtain ⟨ready,_,schedule⟩ := Launch.submitted made pure
  have writes := perm.flatMap_right Copy.writes
  have pieces : (splitAll 8192 (xs.flatMap Copy.writes)).Perm
      (splitAll 8192 ((Launch.windows (bytes old) p.edits).flatMap Copy.writes)) :=
    writes.flatMap_right (fun a : Write => Relr.Store.pieces 8192 a.offset a.bytes)
  have ran := schedule 8192 _ ((List.reverse_perm (l := splitAll 8192 (xs.flatMap Copy.writes))).trans pieces)
  have ok := safe perm ready
  have h : Parallel.run old data = .ok p.out := by
    simp [Parallel.run,read,ok,ran,Bind.bind,Except.bind,Pure.pure,Except.pure]
  obtain ⟨ys,result⟩ := Parallel.sound h
  have eq := Except.ok.inj (result.read.symm.trans read)
  subst ys
  exact ⟨h,xs,result,perm,branch perm⟩

end LinkPatch.Queue
