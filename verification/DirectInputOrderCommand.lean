import DirectInputOrderRead
import LinkReferenceDriver

/-! The file-only GNU command, starting at raw argv. No response lookup,
option operand, library spelling or change of root is hidden in the list. -/
namespace DirectInputOrder
open LinkReference LinkReference.Command LinkReference.System
open CoreLink (Snapshot Files)
variable {disk : Files} {ps : List String}

private theorem parts {f : String → Snapshot (List String)}
    (each : ∀ p ∈ ps, f p = pure [p]) (acc : List (List String)) :
    List.mapM.loop f ps acc = pure (acc.reverse ++ ps.map (fun p => [p])) := by
  induction ps generalizing acc with
  | nil => simp [List.mapM.loop]
  | cons p ps ih =>
    rw [List.mapM.loop,each p (by simp)]
    change List.mapM.loop f ps ([p]::acc) = _
    rw [ih (fun q h => each q (by simp [h]))]
    simp

theorem literal (direct : ∀ p ∈ ps, Direct disk p) :
    (CoreLink.Command.expand .gnu 16 ps : Snapshot _) = pure ps := by
  rw [CoreLink.Command.expand]
  unfold List.mapM
  rw [parts (ps := ps)]
  · simp only [List.reverse_nil,List.nil_append]
    change (pure (ps.map (fun p => [p])).flatten : Snapshot _) = _
    rw [← List.flatMap_def,List.flatMap_singleton']
  · intro p h
    rw [(direct p h).literal]
    rfl

private def state (items : List ScriptSource.Item) : State :=
  defaults.link fun j => {j with inputs := items}

private theorem parsed (direct : ∀ p ∈ ps, Direct disk p) (items : List ScriptSource.Item) :
    parse (state items) ps = .ok (state (items ++ ps.map (ScriptSource.Item.input ∘ arg))) := by
  induction ps generalizing items with
  | nil => rw [parse,List.map_nil,List.append_nil]; rfl
  | cons p ps ih =>
    have d := (direct p (by simp)).word
    have double : p.startsWith "--" = false := by
      simp only [String.startsWith_string_eq_false_iff] at d ⊢
      exact fun h => d (.trans (by decide) h)
    have no : longName p = none := by simp [longName,d,double]
    rw [parse]
    · simp only [no,d,Bool.not_false,Bool.true_or,↓reduceIte]
      have rest := ih (fun q h => direct q (by simp [h])) (items ++ [.input (arg p)])
      rw [List.append_assoc,List.singleton_append] at rest
      exact rest
    · rintro rfl
      exact absurd d (by decide +kernel)

theorem interpreted (direct : ∀ p ∈ ps, Direct disk p) {s : State}
    (ok : (Command.interpret ps : Snapshot _).run disk = .ok s) :
    s.job.inputs = ps.map (ScriptSource.Item.input ∘ arg) ∧ s.job.chroot = "" := by
  unfold Command.interpret at ok
  rw [literal direct] at ok
  obtain ⟨raw,h,ok⟩ := snap_ok.mp ok
  cases h
  obtain ⟨t,read,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  cases ok
  have read := lift_ok.mp read
  change (parse (state []) ps >>= State.finish) = .ok s at read
  rw [parsed direct,List.nil_append] at read
  generalize ps.map (ScriptSource.Item.input ∘ arg) = items at read ⊢
  cases read
  exact ⟨rfl,rfl⟩

#print axioms literal
#print axioms interpreted
end DirectInputOrder
