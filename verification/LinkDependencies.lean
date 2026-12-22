import LinkInvocation

/-! A dependency certificate for the static command subset. The cache
records file notes for regular objects and the archive. A script instead
contributes its name and contents to the command identity. -/
namespace LinkObjects

def dependencies (v : Invocation) (notes : List String) : ResultOf Unit := do
  let cmd ← LinkConfig.parse v.args
  if (cmd.regular ++ cmd.archive.toList).all (fun p => decide (p ∈ notes)) then
    return ()
  else
    throw "missing cache dependency"

private theorem regular_eq {f g : String → ResultOf ByteArray} {xs : List String}
    (same : ∀ p ∈ xs, f p = g p) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.mapM_cons, List.mapM_cons, same p (by simp),
      ih (fun q h => same q (by simp [h]))]

/-- Fix the command, its auxiliary script and the recorded file contents.
All other files can change arbitrarily, even from a read failure to a
success. Decoding sees exactly the same inputs or the same failure.
No assumption about hash collisions or timestamps is embedded here. -/
theorem dependencies_suffice {v w : Invocation} {notes : List String}
    (ok : dependencies v notes = .ok ()) (args : v.args = w.args)
    (files : ∀ p ∈ notes, v.file p = w.file p)
    (script : ∀ cmd, LinkConfig.parse v.args = .ok cmd →
      ∀ p, cmd.script = some p → v.file p = w.file p)
    (seen : Seen) (external : LinkPlan.Cache) :
    CommandRecord.decode ⟨v,seen,external⟩ = CommandRecord.decode ⟨w,seen,external⟩ := by
  cases h : LinkConfig.parse v.args with
  | error e => simp [dependencies,h,Bind.bind,Except.bind] at ok
  | ok cmd =>
    have covers : ∀ p ∈ cmd.regular ++ cmd.archive.toList, p ∈ notes := by
      by_cases test : (cmd.regular ++ cmd.archive.toList).all (fun p => decide (p ∈ notes)) = true
      · exact fun p hp => of_decide_eq_true (List.all_eq_true.mp test p hp)
      · simp [dependencies,h,Bind.bind,Except.bind,test] at ok
    have reg := regular_eq (xs := cmd.regular)
      (fun p hp => files p (covers p (List.mem_append.mpr (.inl hp))))
    have aux : cmd.script.mapM v.file = cmd.script.mapM w.file := by
      cases sc : cmd.script with
      | none => rfl
      | some p => simp [Option.mapM, script cmd h p sc]
    have eq : v.inputs cmd = w.inputs cmd := by
      unfold Invocation.inputs
      simp only [reg, aux]
      cases arc : cmd.archive with
      | none => rfl
      | some name => simp [files name (covers name (by simp [arc]))]
    simp [CommandRecord.decode, ← args, h, Bind.bind, Except.bind, eq]

private theorem bound {α β : Type} {x : ResultOf α} {f : α → ResultOf β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem regular_read {f : String → ResultOf ByteArray} {xs : List String} {bs}
    (ok : xs.mapM f = .ok bs) : ∀ p ∈ xs, ∃ b, f p = .ok b := by
  induction xs generalizing bs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,h,rest⟩ := bound ok
    obtain ⟨_,tail,_⟩ := bound rest
    exact List.forall_mem_cons.mpr ⟨⟨b,h⟩, ih tail⟩

/-- Every input must actually be readable on success. In particular,
changing any one of these to a missing path precludes the same success. -/
theorem dependencies_required {v : Invocation} {cmd : LinkConfig.Command} {i : Inputs}
    (ok : v.inputs cmd = .ok i) :
    ∀ p ∈ cmd.regular ++ cmd.archive.toList ++ cmd.script.toList, ∃ b, v.file p = .ok b := by
  unfold Invocation.inputs at ok
  obtain ⟨bs,reg,rest⟩ := bound ok
  have script {k : Option ByteArray → ResultOf Inputs}
      (ok : (cmd.script.mapM v.file >>= k) = .ok i) :
      ∀ p ∈ cmd.script.toList, ∃ b, v.file p = .ok b := by
    obtain ⟨_,read,_⟩ := bound ok
    cases sc : cmd.script with
    | none => simp
    | some path =>
      cases r : v.file path with
      | ok b => simp [r]
      | error e => simp [sc,r,Option.mapM,Functor.map,Except.map] at read
  simp only [List.forall_mem_append]
  cases arc : cmd.archive with
  | none =>
    rw [arc] at rest
    obtain ⟨_,_,tail⟩ := bound rest
    exact ⟨⟨regular_read reg, by simp⟩, script tail⟩
  | some path =>
    rw [arc] at rest
    obtain ⟨b,h,rest⟩ := bound rest
    obtain ⟨_,_,tail⟩ := bound rest
    exact ⟨⟨regular_read reg, by simp [h]⟩, script tail⟩

end LinkObjects
