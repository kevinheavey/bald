import DriverBoundLayout
import DriverBoundLayoutPair

/-! The two ordered GNU PC inputs at the diagnostic return. Direct rank
order and the archive load-order test are distinct observations. -/
namespace LinkReference.Equivalence.DriverBoundLayout
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverProductionObserve
open bald_output_apply_types.bald_input_origin.Origin (loaded_before load_order)

theorem direct (a b : SharedTypes.bald_input_origin.Origin)
    (stamp : a.extraction_order = 0#u32) : loaded_before a b = ok false := by
  simp only [loaded_before,load_order,stamp,bind_ok]
  rfl

variable {δ α ε G P L : Type} [Foreign δ] [SharedTypes.Foreign α] [Calls δ]
  {i : Between} {pop : P} {j : Job δ}

/-- Consume the two direct ranks from DriverEagerOriginDirect.occurrence
and the rows and definitions from the same pre-diagnostic job. The
population's own reader supplies both origins. The diagnostic file
projection checks bytes, symbol tables and complete section headers.
Retention here means surviving binding's discard masks, before layout. -/
theorem pc (names : Names δ α) (failure : Observation anyhow.Error → ε)
    (s : Sites (stages i α).types ε G P (Job δ) (Job δ × P) L)
    {u v : BaldStage.Parsed α} {f g base x live}
    (intake : s.objects pop = [u,v]) (produced : s.bind pop = .ok j)
    (same : Projection (⟨x,[u,v],project names j,live⟩ : BaldStage.Program α) j)
    (clear : Clear j)
    (left : BaldStage.ReadsTables u DriverPositiveExample.PC.first f)
    (right : BaldStage.ReadsTables v LinkShared.second g)
    (first : u.file.origin.rank.val = base + 1024)
    (second : v.file.origin.rank.val = base + 2048)
    (aStamp : u.file.origin.extraction_order = 0#u32)
    (bStamp : v.file.origin.extraction_order = 0#u32)
    (plain : j.args.discarded.val = [none,none])
    {entry target : Std.U32} {a b : bald_resolve_types.Global (σ := δ)}
    (rows : j.res.file_globals.val.map (·.val) = [[entry,target],[target]])
    (start : j.res.globals.val[entry.val]? = some a) (startDef : a.def = .Section ⟨0#u32,1#u32⟩)
    (hit : j.res.globals.val[target.val]? = some b) (targetDef : b.def = .Section ⟨1#u32,1#u32⟩) :
    let r := install names failure s
    ∃ d, (r.bind pop).bind (r.diagnose pop) = .ok d ∧
      r.diagnose pop j = .ok d ∧
      r.postBinding d = r.binding j ∧ r.postObjects d = [u,v] ∧
      Projection (⟨x,r.postObjects d,r.postBinding d,live⟩ : BaldStage.Program α) d.1 ∧
      d.1.res.file_globals = j.res.file_globals ∧ d.1.res.globals = j.res.globals ∧
      r.postObjects d ≠ [v,u] ∧
      u.file.origin.rank.val < v.file.origin.rank.val ∧
      loaded_before u.file.origin v.file.origin = ok false ∧
      loaded_before v.file.origin u.file.origin = ok false ∧
      contributions u 3 = expected 8 ∧ contributions v 2 = expected 1 ∧
      textSymbol u 3 [95,115,116,97,114,116] ∧ textSymbol v 2 [102] ∧
      (∀ k t, (show BaldStage.Binding α from r.postBinding d).dropped k t = false) ∧
      (show BaldStage.Binding α from r.postBinding d).files = [[entry,target],[target]] ∧
      owner (r.postBinding d) 0 0 = some (.Section ⟨0#u32,1#u32⟩) ∧
      owner (r.postBinding d) 0 1 = some (.Section ⟨1#u32,1#u32⟩) ∧
      owner (r.postBinding d) 1 0 = some (.Section ⟨1#u32,1#u32⟩) ∧
      owner (r.postBinding d) 0 1 ≠ some (.Section ⟨0#u32,1#u32⟩) := by
  let r := install names failure s
  have ran := ready failure pop clear
  have done : r.diagnose pop j = .ok (j,pop) := ran
  obtain ⟨bound,files⟩ := equations names failure s intake done
  obtain ⟨_,_,_,gs,maps,_⟩ := fields names ran
  obtain ⟨⟨l,caller⟩,⟨rh,provider⟩⟩ := headers left right
  have lt : u.file.origin.rank.val < v.file.origin.rank.val := by omega
  refine ⟨(j,pop),?_,done,bound,files,?_,maps,gs,?_,lt,direct _ _ aStamp,direct _ _ bStamp,
    l,rh,caller,provider,?_,owners names ran rows start startDef hit targetDef⟩
  · change (s.bind pop).bind (r.diagnose pop) = _
    rw [produced]
    exact done
  · rw [files,bound]
    exact aligned failure same ran
  · rw [files]
    intro swap
    have eq : u = v := (List.cons.inj swap).1
    exact lt.ne (congrArg (fun z : BaldStage.Parsed α => z.file.origin.rank.val) eq)
  · intro k t
    change (project names j).dropped k t = false
    match k with
    | 0 | 1 | _+2 => simp [project,binding,plain]

#print axioms direct
#print axioms pc
end LinkReference.Equivalence.DriverBoundLayout
