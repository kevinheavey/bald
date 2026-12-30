import WasmTabled
import WasmSmallOrder

/-! The Lean linker's whole selection of the small link, whose entry is `main`. -/
open WasmLink WasmLink.Meaning CoreLink
open WasmSmallLink (caller' callee' inline' small)
open WasmSmallOrder (inputs)
namespace WasmSmallResolved

/-- `Chosen` is about files, groups and names. -/
theorem same_chosen {l m : Link} (files : l.files = m.files) (groups : l.groups = m.groups) (chosen : ∀ z : String, l.chosen[z]? = m.chosen[z]?) (supplied : ∀ z : String, l.supplied[z]? = m.supplied[z]?)
    (h : Chosen m) : Chosen l := by
  have symbol : ∀ r, l.symbol? r = m.symbol? r := fun r => by simp only [Link.symbol?,files]
  have keeps : ∀ f, l.keeps f = m.keeps f := fun f => by funext p; simp only [Link.keeps,files,groups]
  have offers : ∀ z r, l.offers z r = m.offers z r := fun z r => by simp only [Link.offers,Link.defines,symbol,keeps]
  constructor
  · intro z r e; rw [offers]; rw [chosen] at e; exact h.offered z r e
  · intro z r s e hs
    rw [offers] at e; rw [symbol] at hs
    simp only [chosen,symbol,supplied]
    exact h.best z r s e hs

theorem take_none (is : List Nat) : Pool.take (#[none] : Pool Meaning.Task) is = (#[none],[]) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    unfold Pool.take
    have : Pool.work? (#[none] : Pool Meaning.Task) i = none := by unfold Pool.work?; cases i <;> rfl
    rw [this]; exact ih

/-- Once all members are loaded, asking for names changes neither files nor definitions. -/
theorem asks : ∀ (zs : List String) (s : Loading), ∃ t, WasmReplay.Runs s #[none] (zs.map .need) (t,#[none]) ∧ t.files = s.files ∧ t.groups = s.groups ∧
    ∀ z, (t.names.getD z {}).row = (s.names.getD z {}).row ∧ (t.names.getD z {}).supplied = (s.names.getD z {}).supplied := by
  intro zs
  induction zs with
  | nil => exact fun s => ⟨s,by unfold WasmReplay.Runs Walk.run; rw [List.map_nil,Walk.go.eq_def],rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  | cons z zs ih =>
    intro s
    obtain ⟨t,run,a,b,c⟩ := ih (s.need z).1
    refine ⟨t,?_,a,b,fun w => ?_⟩
    · exact WasmSmallOrder.does (t := (s.need z).1) (asked := (s.need z).2) rfl (by rw [take_none]; exact run)
    · rw [(c w).1,(c w).2]
      simp only [Loading.need,Std.HashMap.getD_insert]
      split
      · rename_i e; rw [beq_iff_eq.mp e]; exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩

/-- **The Lean linker makes this link of the command.** No shared or stub library is there, so `resolved` is about it. -/
theorem resolves : ∃ l, resolveIn [] {entry := some "main"} inputs = .ok l ∧ l.files = small.files ∧ Chosen l := by
  obtain ⟨s,run,files_,groups,chosen⟩ := WasmSmallOrder.taken
  have clean : WasmReplay.Unsupplied s := by
    refine WasmReplay.Unsupplied.run (r := (s,#[none])) (fun z => by simp) run ?_ ?_
    · intro e m z w h
      subst h
      simp [WasmSmallOrder.work,Meaning.read] at m
    · intro i l h
      cases i with
      | zero => cases h; exact WasmReplay.read_quiet _ _
      | succ i => cases h
  obtain ⟨t,run1,a1,b1,c1⟩ := asks ["main"] s
  let last : List String := if t.mentions "__wasm_call_ctors" then [] else ["__wasm_call_dtors"]
  obtain ⟨u,run2,a2,b2,c2⟩ := asks last t
  refine ⟨_,bind_ok.mpr ⟨_,WasmSmallOrder.shelved,bind_ok.mpr ⟨(t,#[none]),?_,bind_ok.mpr ⟨(u,#[none]),?_,bind_ok.mpr ⟨_,WasmReplay.no_stubs (by simp) _ _ _ _,rfl⟩⟩⟩⟩,?_,?_⟩
  · have := WasmReplay.Runs.append (b := ["main"].map .need) run run1
    simpa [WasmSmallOrder.work,WasmReplay.Runs] using this
  · have := run2
    unfold WasmReplay.Runs at this
    rw [← this]
    simp only [last]
    split <;> simp_all
  · show u.files = _
    rw [a2,a1,files_]; rfl
  · refine same_chosen (m := small) (by show u.files = _; rw [a2,a1,files_]; rfl) (by show u.groups = _; rw [b2,b1,groups]) (fun z => ?_) (fun z => ?_) WasmSmallOrder.right
    · refine (WasmReplay.folded (·.row) _ (fun c n k => by cases k.row <;> rfl) u.names z).trans ?_
      rw [← chosen z,← (c1 z).1,← (c2 z).1,Std.HashMap.getD_eq_getD_getElem?]
      cases u.names[z]? <;> rfl
    · refine (WasmReplay.folded (·.supplied) _ (fun c n k => by cases k.supplied <;> rfl) u.names z).trans ?_
      have := clean z
      rw [← (c1 z).2,← (c2 z).2,Std.HashMap.getD_eq_getD_getElem?] at this
      cases h : u.names[z]? with
      | none => simp [small]
      | some k => rw [h] at this; simpa [small] using this

/-- So the general theorem says something of it. -/
theorem linked_so : ∃ (l : Link) (more : Bool), l.files = small.files ∧
    WasmReplay.CommandLine.Links inputs ("main" :: if more then ["__wasm_call_dtors"] else []) l := by
  obtain ⟨l,run,files_,right⟩ := resolves
  obtain ⟨more,links,_⟩ := WasmReplay.resolved run (fun x m a b c e => by subst e; simp [inputs] at m) rfl (by simp) right
  exact ⟨l,more,files_,links⟩

theorem links : WasmReplay.CommandLine.Links inputs [] small := by
  obtain ⟨s,run,files_,groups,chosen⟩ := WasmSmallOrder.taken
  exact ⟨_,_,_,_,_,WasmSmallOrder.shelved,by simpa [WasmSmallOrder.work] using run,files_.symm,groups,fun z => (chosen z).symm,WasmSmallOrder.right⟩

/-- The reference in each file of the small link. -/
def all_ (o : WasmLink.ObjectFile) : WasmLink.ObjectFile := {o with symbols := o.symbols.push (WasmReplay.Tabled.reference 0)}

/-- **The Lean linker selects the same with them.** -/
theorem same_link : WasmReplay.CommandLine.Links (WasmSmallOrder.inputs.map (WasmReplay.Tabled.given all_)) [] {WasmSmallLink.small with files := WasmSmallLink.small.files.map all_} := by
  refine WasmReplay.Tabled.links_so (fun o => .inr ⟨0,rfl⟩) links (fun x m a b c e => by subst e; simp [WasmSmallOrder.inputs] at m) ?_
  have clear : ∀ o ∈ [WasmSmallLink.caller',WasmSmallLink.callee',WasmSmallLink.inline'], WasmReplay.Tabled.Clear o := by unfold WasmReplay.Tabled.Clear; decide +kernel
  intro x m
  simp only [WasmSmallOrder.inputs,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · intro o m
    simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at m
    subst m; exact clear _ (by simp)
  · exact clear _ (by simp)
  · exact clear _ (by simp)

#print axioms resolves
#print axioms linked_so
#print axioms same_link
end WasmSmallResolved
