import LinkPatchSelection

/-! Compare all admitted bodies, including unchanged ones. Retain
the executable bit and policy as well as all relocation windows and
their raw bytes. These determine whether a comparison can emit gaps. -/
namespace LinkPatch.Selection

private def key (b : Body) :=
  (b.copy.base,b.copy.input,b.copy.windows.map (fun w => (w.start,w.stop)),
    b.source.executable,b.policy)

private def recover (p : Nat × List Nat × List (Nat × Nat) × Bool × Policy) : Body :=
  let (base,input,windows,text,policy) := p
  ⟨⟨⟨base,input,windows.map fun w => ⟨w.1,w.2⟩⟩,text⟩,policy⟩

def same (xs ys : List Body) : Bool := xs.map key == ys.map key

theorem same_iff {xs ys : List Body} : same xs ys ↔ xs = ys := by
  constructor
  · intro h
    have eq := congrArg (List.map recover) (eq_of_beq h)
    have round : recover ∘ key = id := by
      funext b
      simp [recover,key,Body.copy,List.map_map,Function.comp_def]
    simpa only [List.map_map,round,List.map_id] using eq
  · rintro rfl
    simp [same]

end LinkPatch.Selection
