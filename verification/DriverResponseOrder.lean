import LinkReferenceInvocation

/-! One GNU response file, from raw driver argv to the exact list of words.
Only the response file needs to be known. Object contents are not read here. -/
namespace DriverResponseOrder
open CoreLink LinkReference

def response (paths : List String) : String :=
  String.ofList (paths.flatMap fun p => Command.quoteUnix p ++ ['\n'])

theorem selected :
    (Invocation.driver "ld.bfd").select ["@objects.rsp"] =
      .ok (⟨.bfd, false⟩, ["@objects.rsp"]) := by rfl

private theorem runBind {α β : Type} {x : Snapshot α} {f : α → Snapshot β}
    {files : Files} {a : α} {b : β} (first : x.run files = .ok a)
    (next : (f a).run files = .ok b) : (x >>= f).run files = .ok b :=
  bind_ok.mpr ⟨a, first, next⟩

-- The inner expansion accumulates chunks in reverse. Keep occurrences,
-- including repeated names, until the outer expansion flattens them.
private theorem chunks {paths : List String} {f : String → Snapshot (List String)}
    (single : ∀ p ∈ paths, f p = pure [p]) (acc : List (List String)) :
    List.mapM.loop f paths acc = pure (acc.reverse ++ paths.map (fun p => [p])) := by
  induction paths generalizing acc with
  | nil => simp [List.mapM.loop]
  | cons p ps ih =>
    rw [List.mapM.loop, single p (by simp)]
    change List.mapM.loop f ps ([p] :: acc) = _
    rw [ih (fun q h => single q (by simp [h]))]
    simp

private theorem decode (s : String) (noZero : 0 ∉ s.toUTF8.data) : Command.Style.gnu.text s.toUTF8 = some s := by
  change String.fromUTF8? ⟨s.toUTF8.data.takeWhile (· != 0)⟩ = _
  have intact (a : Array UInt8) (nz : 0 ∉ a) : a.takeWhile (· != 0) = a := by
    apply Array.toList_inj.mp
    rw [Array.toList_takeWhile]
    replace nz : 0 ∉ a.toList := by simpa using nz
    generalize a.toList = xs at *
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp at nz
      have h : (x != 0) = true := by simpa using Ne.symm nz.1
      simp [List.takeWhile, h, ih nz.2]
  rw [intact _ noZero]
  change String.fromUTF8? s.toByteArray = _
  simp only [String.fromUTF8?, s.isValidUTF8, ↓reduceDIte]
  rfl

/-- GNU stops at a zero byte. Exclude truncation and nested references,
but allow embedded whitespace, quotes, backslashes and repeated paths. -/
theorem ordered {files : Files} {paths : List String}
    (known : files.known "objects.rsp" = true)
    (read : files.read "objects.rsp" = some (response paths).toUTF8)
    (noZero : 0 ∉ (response paths).toUTF8.data)
    (flat : ∀ p ∈ paths, p.startsWith "@" = false) :
    ((Invocation.driver "ld.bfd").expand ["@objects.rsp"] : Snapshot _).run files =
      .ok paths := by
  have present : (Disk.present "objects.rsp" : Snapshot _).run files = .ok true := by
    change (if files.known "objects.rsp" then Except.ok (files.read "objects.rsp").isSome else _) = _
    rw [ite_eq_left known, read]
    rfl
  have bytes : (Disk.read "objects.rsp" : Snapshot _).run files = .ok (response paths).toUTF8 := by
    change (if files.known "objects.rsp" then
      (match files.read "objects.rsp" with | some b => Except.ok b | none => _) else _) = _
    rw [ite_eq_left known, read]
  unfold Invocation.expand
  rw [selected]
  change (Command.expand .gnu 16 ["@objects.rsp"] : Snapshot _).run files = _
  rw [Command.expand]
  refine runBind (a := [paths]) ?_ (by simp [Pure.pure])
  unfold List.mapM
  rw [List.mapM.loop]
  refine runBind (a := paths) ?_ (by rfl)
  refine runBind (a := true) ?_ ?_
  · simp only [show "@objects.rsp".startsWith "@" = true by decide +kernel]
    exact present
  refine runBind bytes ?_
  rw [decode _ noZero]
  change (Command.expand .gnu 15 (Command.splitGnu (response paths)) : Snapshot _).run files = _
  rw [response, Command.splitGnu_quote, Command.expand]
  unfold List.mapM
  rw [chunks (paths := paths)]
  · simp only [List.reverse_nil, List.nil_append]
    change Except.ok (paths.map (fun p => [p])).flatten = _
    rw [← List.flatMap_def, List.flatMap_singleton']
  · intro p hp
    rw [flat p hp]
    rfl

end DriverResponseOrder
