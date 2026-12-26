import LinkReferenceInvocation

/-! Selection precedes response expansion. The profile records two independent
choices: bare bald has GNU quoting even though its ELF semantics are LLD's. -/
namespace LinkReference.DriverLldProfile
open CoreLink (Snapshot Files)
open Invocation (Profile)

def native : Profile := ⟨.native,true⟩
def elf : Profile := ⟨.elf,true⟩

/-- Only a leading separate flag changes the driver. -/
def Bare : List String → Prop
  | [] => True
  | w :: _ => w ≠ "--flavor" ∧ w ≠ "-flavor"

/-- Spellings of the raw invocation, with the unconsumed words as the last index.
An explicit selector can override even an ld.bfd launch name. -/
inductive Launch : String → List String → Profile → List String → Prop
  | bald {ws} : Bare ws → Launch "bald" ws native ws
  | lld {ws} : Bare ws → Launch "ld.lld" ws elf ws
  | flavor {exe flag name ws} : exe ∈ ["bald","ld.lld","ld.bfd"] →
      flag ∈ ["--flavor","-flavor"] →
      String.ofList (name.toList.map Char.toLower) ∈ ["gnu","ld","ld.lld"] → Launch exe (flag :: name :: ws) elf ws

variable {exe : String} {raw ws : List String} {p : Profile}

theorem Launch.lldMode (h : Launch exe raw p ws) : p.lld = true := by
  cases h <;> rfl

theorem Launch.select (h : Launch exe raw p ws) :
    (Invocation.driver exe).select raw = .ok (p,ws) := by
  cases h with
  | bald bare | lld bare =>
    cases raw with
    | nil => rfl
    | cons w ws =>
      obtain ⟨a,b⟩ := bare
      rw [Invocation.select]
      simp only [beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b]
      rfl
  | flavor prog flag name =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at prog flag name
    rcases prog with rfl | rfl | rfl <;> rcases flag with rfl | rfl <;>
      rw [Invocation.select] <;> simp only [List.head?_cons] <;>
      rcases name with eq | eq | eq <;> rw [eq] <;> rfl

/-- This equation also applies to nested response files and expansion failures. -/
theorem Launch.expand (h : Launch exe raw p ws) :
    ((Invocation.driver exe).expand raw : Snapshot _) =
      CoreLink.Command.expand p.style 16 ws := by
  unfold Invocation.expand
  rw [h.select]
  rfl

private theorem loop {f : String → Snapshot (List String)}
    (each : ∀ w ∈ ws, f w = pure [w]) (acc : List (List String)) :
    List.mapM.loop f ws acc = pure (acc.reverse ++ ws.map (fun w => [w])) := by
  induction ws generalizing acc with
  | nil => simp [List.mapM.loop]
  | cons w ws ih =>
    rw [List.mapM.loop,each w (by simp)]
    change List.mapM.loop f ws ([w] :: acc) = _
    rw [ih (fun x hx => each x (by simp [hx]))]
    simp

theorem literal (style : CoreLink.Command.Style) (plain : ∀ w ∈ ws, w.startsWith "@" = false) :
    (CoreLink.Command.expand style 16 ws : Snapshot _) = pure ws := by
  rw [CoreLink.Command.expand]
  unfold List.mapM
  rw [loop (ws := ws)]
  · simp only [List.reverse_nil,List.nil_append]
    change (pure (ws.map (fun w => [w])).flatten : Snapshot _) = _
    rw [← List.flatMap_def,List.flatMap_singleton']
  · intro w hw
    rw [plain w hw]
    rfl

theorem Launch.words (h : Launch exe raw p ws)
    (plain : ∀ w ∈ ws, w.startsWith "@" = false) (disk : Files) :
    ((Invocation.driver exe).expand raw : Snapshot _).run disk = .ok ws := by
  rw [h.expand,literal _ plain]
  rfl

theorem bfd (bare : Bare ws) :
    (Invocation.driver "ld.bfd").select ws = .ok (⟨.bfd,false⟩,ws) := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    obtain ⟨a,b⟩ := bare
    rw [Invocation.select]
    simp only [beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b]
    rfl

theorem missing (flag : String) (h : flag ∈ ["--flavor","-flavor"]) :
    (Invocation.driver "bald").select [flag] = .error s!"{flag} requires a linker name" := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> rfl

theorem badFlavor (flag name : String) (h : flag ∈ ["--flavor","-flavor"])
    (bad : String.ofList (name.toList.map Char.toLower) ∉ ["ld.bfd","gnu","ld","ld.lld"])
    (rest : List String) :
    (Invocation.driver "bald").select (flag :: name :: rest) =
      .error s!"unknown ELF flavor {name}" := by
  have first : String.ofList (name.toList.map Char.toLower) ≠ "ld.bfd" :=
    fun e => bad (List.mem_cons.mpr (.inl e))
  have others : ["gnu","ld","ld.lld"].contains (String.ofList (name.toList.map Char.toLower)) = false :=
    by simpa using (show String.ofList (name.toList.map Char.toLower) ∉ ["gnu","ld","ld.lld"] from
      fun mem => bad (List.mem_cons.mpr (.inr mem)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> rw [Invocation.select] <;>
    simp only [List.head?_cons,beq_eq_false_iff_ne.mpr first,others] <;> rfl

end LinkReference.DriverLldProfile
