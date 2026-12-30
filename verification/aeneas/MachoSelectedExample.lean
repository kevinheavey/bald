import MachoSelected
import MachoSmallLink

/-! The assumptions of `MachoSelected` hold together: for the choice of files in `MachoSmallLink`, and for what Bald reads of an object that only refers to a name. -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
open bald_macho_types (Nlist64)
open CoreLink MachoLink MachoLink.Bald MachoLink.Meaning
open MachoSmallLink MachoSelected
namespace MachoSelectedExample

macro "one_more" : tactic => `(tactic| (rw [Walk.go]; simp [Choosing.walk,Choosing.step,Choosing.provided,start,Table.need,Table.add,Table.define,Table.find?,Table.missing,Global.missing,Table.put,
  Table.demand,Table.supplier,Table.offer,Claim.join,Pool.take,Pool.work?,Bind.bind,Except.bind,pure,Except.pure,main_offers,a_offers,b_offers,main_file,a_file,b_file,a_tasks,b_tasks,
  Resolved.reorder,Std.HashMap.getElem?_insert,Std.HashMap.getElem_insert,Std.HashMap.contains_insert]))

set_option linter.unusedSimpArgs false in
theorem whole : ∃ r, Resolved.run start [[main 0],[a 2 1,b 2 2]] ["_main"] {} = .ok r ∧ r.files.toList = [mainFile,aFile,bFile] := by
  suffices h : ∃ x, Choosing.walk.run { resolved := start } #[some (a 2 1).tasks,some (b 2 2).tasks] ([.need ⟨"_main",0,true,true⟩] ++ (main 0).tasks ++ [.offer "_f" 0 2,.offer "_g" 1 2,.offer "_h" 1 2]) = .ok x ∧
      (x.1.resolved.reorder x.1.done).files.toList = [mainFile,aFile,bFile] by
    obtain ⟨x,h,files⟩ := h
    refine ⟨_,(?_ : _ = (do let (c,_) ← (.ok x : CoreLink.Result (Choosing × Pool Task)); return c.resolved.reorder c.done)),files⟩
    rw [← h]; rfl
  simp only [main_tasks,List.cons_append,List.nil_append]
  unfold Walk.run
  repeat one_more

/-- A file without sections has no unwind records. -/
theorem explicit_bare {f : ObjectFile} (bare : f.sections = #[]) : ∃ g, f.explicit = .ok g ∧ g.symbols = f.symbols := by
  unfold ObjectFile.explicit
  rw [bare]
  simp only [List.size_toArray,List.length_nil,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  exact ⟨_,rfl,rfl⟩

/-- **`main.o libx.a`** -/
theorem chosen : ∃ (j : Job) (x : _) (now : List ObjectFile) (to_ : Nat → Nat), MachoLoadRounds.Reads false start ["_main"] (line [[main 0],[a 2 1,b 2 2]]) x ∧ Ordered j false x.read now to_ := by
  obtain ⟨r,ran,files⟩ := whole
  have files : r.files = #[mainFile,aFile,bFile] := Array.toList_inj.mp files
  obtain ⟨fs,each⟩ : ∃ fs, r.files.mapM ObjectFile.explicit = .ok fs := by 
    obtain ⟨g1,h1,_⟩ := explicit_bare (f := mainFile) rfl
    obtain ⟨g2,h2,_⟩ := explicit_bare (f := aFile) rfl
    obtain ⟨g3,h3,_⟩ := explicit_bare (f := bFile) rfl
    exact ⟨#[g1,g2,g3],by rw [files,Array.mapM_eq_mapM_toList]; simp [h1,h2,h3,Bind.bind,Except.bind,pure,Except.pure]⟩
  let j : Job := { (default : Job) with resolved := { Inputs.owned r {} with files := fs } }
  refine ⟨j,chose_reads (j := j) (r := Inputs.owned r {}) (start := start) (chosen := r) (pools := [[main 0],[a 2 1,b 2 2]]) (last := []) (needs := {}) (rules := {}) (names := ["_main"]) ⟨ran,rfl,rfl,rfl,?_,?_,.inl ⟨rfl,rfl⟩⟩ each rfl
    ⟨.inl rfl,fun _ => rfl,fun h => absurd rfl h⟩⟩
  · intro c hc
    have : c = main 0 ∨ c = a 2 1 ∨ c = b 2 2 := by simpa using hc
    rcases this with rfl | rfl | rfl <;> (intro f h; cases h; rfl)
  · rw [show ([[main 0],[a 2 1,b 2 2]].flatten.filter fun c => !c.always) = [a 2 1,b 2 2] from rfl]
    simp [a,b,Candidate.new]

/-- An object that refers to `_x`. -/
def lone : ObjectFile := object "x.o" [] ["_x"]

def row : Nlist64 := ⟨1#u32,1#u8,0#u8,0#u16,0#u64⟩

def held : Held := { arch := lone.arch, atoms := lone.atoms, sections := [], records := [], rows := [⟨"_x",1,0,0,0,none⟩] }

/-- **What Bald reads of it is `Selected.Fits`.** Nothing says what `_x` means here (`dropped`). -/
theorem lone_fits : ∃ (x : Selected) (l : Link) (now : List ObjectFile), x.object 0 = some 0 ∧ x.Fits l ∧ MachoNamesListed.Objects x now _root_.id (fun _ => held) fun _ k => if k = 0 then some row else none := by
  obtain ⟨g,made,symbols⟩ := explicit_bare (f := lone) rfl
  let j : Job := { (default : Job) with resolved := { files := #[g] } }
  let c : Candidate := .new lone.path (.ok lone) true 0
  have o : Ordered j false [c] [g] _root_.id := by
    refine ⟨⟨fun i f h => ?_,fun i f h => ?_,fun _ _ _ _ h => h,fun n => ⟨none,?_,?_⟩⟩,fun i d h => ?_,fun i le lt => ?_⟩
    · cases i with
      | zero => cases h; rfl
      | succ i => cases h
    · match i, h with
      | 0, h => cases h; exact ⟨0,rfl,rfl⟩
      | i+1, h => simp [j] at h
    · have : g.defines.offers = #[] := by
        change (g.symbols.mapIdx _).filterMap id = #[]
        rw [symbols]; rfl
      have : offersOf ([g].map (·.defines)) n = [] := by simp [offersOf,this]
      rw [this]; rfl
    · simp [j,Resolved.chosen,Table.find?]
    · match i, h with
      | 0, h => cases h; exact ⟨lone,g,rfl,rfl,made⟩
      | i+1, h => cases h
    · simp at le lt; omega
  have means : ∀ (i : Nat) (d : Candidate) f, [c][i]? = some d → d.file = .ok f → held.Means f := by
    intro i d f h file
    match i, h with
    | i+1, h => cases h
    | 0, h =>
      cases h; cases file
      refine ⟨rfl,rfl,rfl,rfl,fun n s p h => (by cases h),fun n rs p h => (by cases h),fun k r h _ => ?_,rfl⟩
      match k, h with
      | 0, h => cases h; exact ⟨0,_,rfl,rfl,rfl⟩
      | k+1, h => cases h
  let x : Selected := { object := objectOf _root_.id 1, row := fun _ k => held.number k, names := fun _ => none, dropped := fun _ => True }
  refine ⟨x,{ (default : Link) with job := j },[g],rfl,o.fits rfl means rfl (fun _ _ => rfl) fun _ _ _ _ _ _ _ _ _ _ => .inl trivial,o.stands means rfl (fun o k y h => ?_) fun o k r h => ?_⟩
  · split at h
    · rename_i e; cases h; rw [e]; exact ⟨_,rfl,rfl,rfl⟩
    · cases h
  · match k, h with
    | 0, _ => rfl
    | k+1, h => cases h

#print axioms chosen
#print axioms lone_fits
end MachoSelectedExample
