import PeLinkChosen

/-! An object with the function `f` and the weak name `w` for it, loaded by the Lean linker: `w` counts as a weak definition, and leads to `f`. -/
open CoreLink PeLink PeLink.Link PeLink.Meaning
namespace PeLinkChosenExample

def f : Symbol := ⟨"f",.inside 0,0,2,true,none⟩
def w : Symbol := ⟨"w",.undefined,0,105,false,some ⟨0,3⟩⟩
def object : ObjectFile := ⟨"a.obj",some .x64,#[⟨".text",0x60000020,none,8,⟨.replicate 8 0⟩,#[],none⟩],#[f,w],[],0,#[]⟩
def start : Resolved := {weaks := .single}

theorem offers : object.summary {} = ⟨"a.obj",#[⟨"f",0,.regular⟩,⟨"w",1,.fallback (some "f") false 3⟩],#[]⟩ := by
  simp [ObjectFile.summary,ObjectFile.offer,ObjectFile.leads,object,f,w,Symbol.isGlobal,Symbol.needs,List.range_succ]

theorem lost : object.losers start.table = {} := by simp [ObjectFile.losers,object]

theorem loaded : ∃ r, start.load (.object object) = .ok r ∧ r.files = #[.object object] ∧ r.own = false ∧
    (r.table.find? "w").bind (·.chosen) = some ⟨0,1,.fallback (some "f") false 3⟩ := by
  have words : object.values "include" = [] := by simp [ObjectFile.values,ObjectFile.words,object]
  unfold Resolved.load
  have lost : object.losers {} = {} := lost
  simp only [start,lost,offers]
  simp [words,Resolved.ask,Table.add,Table.need,Table.put,Table.define,Table.find?,bind,Except.bind,pure,Except.pure]

/-- **`w` leads to `f`.** -/
theorem leads : ∃ r o y z w, Resolved.Built r ∧ Weakly r "w" "f" 0 1 o y z w := by
  obtain ⟨r,ran,files,own,chosen⟩ := loaded
  have built : Resolved.Built r := .load (.start false .single) ran
  have silent : r.Silent "w" := by
    refine ⟨fun x mem => ?_,fun h => by rw [own] at h; cases h⟩
    rw [files] at mem
    obtain rfl : x = .object object := by simpa using mem
    intro k s hs _ name
    match k with
    | 0 => cases hs; exact absurd name (by decide)
    | 1 => cases hs; exact .inl rfl
    | _+2 => simp [object] at hs
  obtain ⟨o,y,z,w,h⟩ := weakly_chosen built silent chosen rfl
  exact ⟨r,o,y,z,w,built,h⟩

#print axioms leads
end PeLinkChosenExample
