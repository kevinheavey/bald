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

theorem lost (join : Join Claim) : object.losers join start.table = {} := by simp [ObjectFile.losers,object]

theorem loaded : ∃ r, start.load (.object object) = .ok r ∧ r.files = #[.object object] ∧ r.own = false ∧
    (r.table.find? "w").bind (·.chosen) = some ⟨0,1,.fallback (some "f") false 3⟩ := by
  have words : object.values "include" = [] := by simp [ObjectFile.values,ObjectFile.words,object]
  unfold Resolved.load
  have lost (join : Join Claim) : object.losers join {} = {} := lost join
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

/-! ## Two weak definitions -/

namespace Twice

def n : Symbol := ⟨"n",.undefined,0,105,false,some ⟨1,4⟩⟩
def a : Symbol := ⟨"a",.undefined,0,2,false,none⟩
def n' : Symbol := ⟨"n",.undefined,0,105,false,some ⟨1,3⟩⟩
def b : Symbol := ⟨"b",.undefined,0,2,false,none⟩
def first : ObjectFile := ⟨"a.obj",some .x64,#[],#[n,a],[],0,#[]⟩
def second : ObjectFile := ⟨"b.obj",some .x64,#[],#[n',b],[],0,#[]⟩
def empty : Resolved := {weaks := .alias}

theorem summary1 (l : Std.HashSet Nat) : first.summary l = ⟨"a.obj",#[⟨"n",0,.fallback (some "a") false 4⟩],#[⟨"a",1,true,true⟩]⟩ := by
  simp [ObjectFile.summary,ObjectFile.offer,first,n,a,Symbol.isGlobal,Symbol.needs,List.range_succ,Option.filter]
theorem summary2 (l : Std.HashSet Nat) : second.summary l = ⟨"b.obj",#[⟨"n",0,.fallback (some "b") false 3⟩],#[⟨"b",1,true,true⟩]⟩ := by
  simp [ObjectFile.summary,ObjectFile.offer,second,n',b,Symbol.isGlobal,Symbol.needs,List.range_succ,Option.filter]

theorem loaded : ∃ r1 r, empty.load (.object first) = .ok r1 ∧ r1.load (.object second) = .ok r ∧ r.files = #[.object first,.object second] ∧ r.own = false ∧ r.lax = false ∧
    r.weaks = .alias ∧ (r.table.find? "n").bind (·.chosen) = some ⟨1,0,.fallback (some "b") false 3⟩ := by
  have none1 : first.values "include" = [] := by simp [ObjectFile.values,ObjectFile.words,first]
  have none2 : second.values "include" = [] := by simp [ObjectFile.values,ObjectFile.words,second]
  have one : ∃ r1, empty.load (.object first) = .ok r1 ∧ r1 = {empty with files := #[.object first], table := ⟨#["a.obj"],#[⟨"n",some ⟨0,0,.fallback (some "a") false 4⟩,false,false⟩,⟨"a",none,true,true⟩],(({} : Std.HashMap String Nat).insert "n" 0).insert "a" 1⟩} := by
    simp [Resolved.load,empty,summary1,none1,Resolved.ask,Table.add,Table.need,Table.put,Table.define,Table.demand,bind,Except.bind,pure,Except.pure]
  obtain ⟨r1,ran1,rfl⟩ := one
  refine ⟨_,exists_and_left.mpr ⟨ran1,?_⟩⟩
  simp [Resolved.load,empty,summary2,none2,Resolved.ask,Table.add,Table.need,Table.put,Table.define,Table.demand,Table.find?,Std.HashMap.getElem_insert,Resolved.join,Claim.join,
    WeakRule.join,bind,Except.bind,pure,Except.pure]

/-- By GNU ld's rule the first one counts. -/
theorem loaded_first : ∃ r1 r, Resolved.load {weaks := .first} (.object first) = .ok r1 ∧ r1.load (.object second) = .ok r ∧ r.files = #[.object first,.object second] ∧ r.own = false ∧ r.lax = false ∧
    r.weaks = .first ∧ (r.table.find? "n").bind (·.chosen) = some ⟨0,0,.fallback (some "a") false 4⟩ := by
  have none1 : first.values "include" = [] := by simp [ObjectFile.values,ObjectFile.words,first]
  have none2 : second.values "include" = [] := by simp [ObjectFile.values,ObjectFile.words,second]
  have one : ∃ r1, Resolved.load {weaks := .first} (.object first) = .ok r1 ∧ r1 = {({weaks := .first} : Resolved) with files := #[.object first], table := ⟨#["a.obj"],#[⟨"n",some ⟨0,0,.fallback (some "a") false 4⟩,false,false⟩,⟨"a",none,true,true⟩],(({} : Std.HashMap String Nat).insert "n" 0).insert "a" 1⟩} := by
    simp [Resolved.load,summary1,none1,Resolved.ask,Table.add,Table.need,Table.put,Table.define,Table.demand,bind,Except.bind,pure,Except.pure]
  obtain ⟨r1,ran1,rfl⟩ := one
  refine ⟨_,exists_and_left.mpr ⟨ran1,?_⟩⟩
  simp [Resolved.load,summary2,none2,Resolved.ask,Table.add,Table.need,Table.put,Table.define,Table.demand,Table.find?,Std.HashMap.getElem_insert,Resolved.join,Claim.join,
    WeakRule.join,bind,Except.bind,pure,Except.pure]

end Twice

#print axioms leads
#print axioms Twice.loaded
#print axioms Twice.loaded_first
end PeLinkChosenExample
