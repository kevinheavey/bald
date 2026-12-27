import ShortLazyInputs
import SystemLinkLazyTwice

/-! A member for a late entry point reaches back past another member.
The lazy selector also visits the member that makes a strict link fail. -/
namespace Short.Ahead.Examples
open SystemLink (Input ObjectFile)
open SystemLink.Lazy

private def obj (name use : String) : Object :=
  { (default : Object) with
    member := true
    symbols := #[⟨[],0,0,0,false,0,0,none⟩,⟨ascii name,1,0,0xfff1,false,1,0,none⟩,
      ⟨ascii use,1,0,0,false,0,0,none⟩] }

private def file (name use : String) : ObjectFile :=
  { (default : ObjectFile) with
    path := name
    machine := .x86
    symbols := #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨name,1,0,0,.absolute,1,0,0⟩,
      ⟨use,1,0,0,.undefined,0,0,0⟩] }

private def req : SystemLink.Request := {lld := true, roots := ["e"]}
private def archive : Input := .archive #[file "a" "e",file "b" "a",file "e" "a"] false

set_option maxRecDepth 10000

theorem late :
    ((selectAhead [] [ascii "e"] [] [(obj "a" "e",false),(obj "b" "a",false),(obj "e" "a",false)]).1.toList.map
      fun o => o.symbols[1]!.name) = [ascii "e",ascii "a"] := by decide +kernel

#guard ((run req [archive]).toOption.map fun r => r.1.files.toList.map (·.path)) == some ["e","a"]

/-- The direct object defines e and asks for b.
Loading the member for b introduces a second definition of e. -/
private def conflict : ObjectFile :=
  {file "b" "a" with symbols := (file "b" "a").symbols.push ⟨"e",1,0,0,.absolute,2,0,0⟩}

#guard match run req [.archive #[conflict] false,.object (file "e" "b")] with
  | .error msg => msg.contains "multiple definition of `e'"
  | .ok _ => false

#guard ((run {req with multiple := true}
  [.archive #[conflict] false,.object (file "e" "b")]).toOption.map fun r => r.1.files.toList.map (·.path)) == some ["e","b"]

theorem plain (name use : String) : Plain (obj name use) := by
  refine ⟨by rfl,fun n => ?_⟩
  simp [firstRef,strongRef,obj]

-- Reduce the large section indices after eliminating the symbol projections.
private theorem absolute_flags (s : Symbol) (ext : s.extended = false) (place : s.place = 0xfff1) :
    s.common = false ∧ s.absolute = true := by
  unfold Symbol.common Symbol.absolute
  rw [ext,place]
  decide +kernel

theorem same (name use : String) (a : name.splitOn "@" = [name]) (b : use.splitOn "@" = [use]) :
    SameObject (obj name use) (file name use) := by
  refine ⟨rfl,?_,rfl,?_,rfl,?_,?_,?_,⟨rfl,?_⟩,?_⟩
  · simp [obj]
  · intro i s at_ ne
    have lt := (Array.getElem?_eq_some_iff.mp at_).1
    change i < 3 at lt
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> simp [obj] at at_ <;> subst s
    · refine ⟨rfl,rfl,rfl,rfl,.inr (.inr (.inl ⟨rfl,by change 0xfff1 ≠ 0; decide,?_⟩))⟩
      exact absolute_flags _ rfl rfl
    · exact ⟨rfl,rfl,rfl,rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  · intro i hi
    change i < 3 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change "".splitOn "@" = [""]; cbv
    · exact a
    · exact b
  · intro i hi _ n hn
    change i < 3 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> cases hn
  · intro i s at_ ne
    have lt := (Array.getElem?_eq_some_iff.mp at_).1
    change i < 3 at lt
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> simp [obj] at at_ <;> subst s <;> exact ⟨rfl,rfl⟩
  · simp [obj,show (default : Object).sections = #[] from rfl]
  · simp [obj,show (default : Object).sections = #[] from rfl]

private instance : Tag := ⟨fun o f => o.symbols[1]!.name = ascii f.path⟩

private theorem member (n u : String) (a : n.splitOn "@" = [n]) (b : u.splitOn "@" = [u]) :
    File (obj n u,false) (.object (file n u) false ((file n u).summary {})) :=
  file_of_fits ⟨_,rfl,⟨same n u a b,rfl⟩⟩ (plain n u)

-- Use the order checked by late for both the count and the two file tags.
private theorem paths {x : Inputs} {c : SystemLink.Choosing}
    (order : (x.toList.map fun o => o.symbols[1]!.name) = [ascii "e",ascii "a"])
    (size : c.files.size = x.size) (each : ∀ i < x.size, Labelled x[i]! c.files[i]!) :
    c.files.size = 2 ∧ ascii c.files[0]!.path = ascii "e" ∧ ascii c.files[1]!.path = ascii "a" := by
  obtain ⟨xs⟩ := x
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at order
  obtain ⟨a,_,rfl,ha,b,_,rfl,hb,rfl⟩ := order
  exact ⟨size,(each 0 (by change 0 < 2; decide)).tag.symm.trans ha,
    (each 1 (by change 1 < 2; decide)).tag.symm.trans hb⟩

/-- Instantiate the search theorem with an actual cycle and a skipped member.
The executable guard above also checks that this invocation succeeds. -/
theorem cycle {out : SystemLink.Resolved × Option SystemLink.Scripted.Source} (ok : run req [archive] = .ok out) :
    ∃ c, out = req.finish (req.collect c) ∧ c.files.size = 2 ∧
      ascii c.files[0]!.path = ascii "e" ∧ ascii c.files[1]!.path = ascii "a" := by
  have a : "a".splitOn "@" = ["a"] := by cbv
  have b : "b".splitOn "@" = ["b"] := by cbv
  have e : "e".splitOn "@" = ["e"] := by cbv
  have ea := member "e" "a" e a
  have ba := member "b" "a" b a
  have ae := member "a" "e" a e
  obtain ⟨c,_,_,_,done,_,size,each⟩ := reference_selects (r := req) (xs := [archive]) (a := []) (late := ["e"]) (extra := [])
    (by simp [archive,flatten]) rfl (by simp [req]) rfl (by simp)
    (ms := [(obj "a" "e",false),(obj "b" "a",false),(obj "e" "a",false)])
    (by exact .cons ae (.cons ba (.cons ea .nil))) ok
  exact ⟨c,done,paths (c := c) late size each⟩

#print axioms cycle
end Short.Ahead.Examples
