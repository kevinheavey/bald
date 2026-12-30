import DriverDirectChooseRaw

/-! The file and library comparisons of the selection claim, before any
agreement on symbol homes or retention. -/
namespace LinkReference.Equivalence.DriverDirectChoose
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverGnuDomain DriverStripParity DriverDirectLibPair
open CoreLink (bind_ok)

private theorem allocated (r : Resolved) :
    ((Linkage.allocate r).files.toList.map ObjectFile.path).filter Chosen.regularPath =
      (r.files.toList.map ObjectFile.path).filter Chosen.regularPath := by
  unfold Linkage.allocate
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  generalize (forIn (m := Id) (List.range' 0 r.globals.size) _ _).run = result
  split
  · rfl
  · simp only [Id.run_pure,Array.toList_push,List.map_append,List.filter_append]
    simp
    decide +kernel

variable {o : Options} {fs : List ObjectFile} {ns : List Nat} {p : Selection}

/-- Remove synthetic names only after numbering the resolved files.
Filtering by path preserves ordinals, including on repeated operands. -/
theorem files (h : Plain o) (ok : Chosen.choose o (fs.map Input.object) ns = .ok p)
    (c : Chosen) (extra : List Section) :
    c.sameFiles (p.grown extra) = true ↔
      c.files.Perm (Chosen.numbered ((fs.map ObjectFile.path).filter Chosen.regularPath)) := by
  rw [Chosen.sameFiles_iff_perm,Chosen.units,List.toList_toArray,← Chosen.numbered_filter,
    Array.toList_map]
  rw [choose h] at ok
  unfold direct at ok
  obtain ⟨t,chosen,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  have same := allocated {t with outside := []}
  rw [← (names_order h chosen).1]
  exact iff_of_eq (congrArg (fun xs => c.files.Perm (Chosen.numbered xs)) same)

private theorem regularName {s : String} (path : DriverGnuDomain.path s = true) :
    Chosen.regularPath s = true := by
  simp only [DriverGnuDomain.path,Bool.and_eq_true] at path
  have first := path.1.2
  have prefixFree : s.startsWith "<" = false := by
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨tail,e⟩
    rw [← e] at first
    change false = true at first
    contradiction
  have different : s ≠ "--defsym" := by
    rintro rfl
    contradiction
  simp [Chosen.regularPath,prefixFree,different]

variable {disk : CoreLink.Files} {paths : List String} {strip : Bool}
  {src : ScriptSource.State} {xs : List Input}

/-- The report reads filenames and libraries from the command and disk.
For every settled selection it passes both comparisons. Static linking
also discharges visibility. The remaining three rows are exact. -/
theorem rows (domain : Domain disk (argv strip paths))
    (opened : (job strip paths >>= System.opened).run disk = .ok (src,options,xs))
    (settled : Chosen.Settled options xs ns p) (c : Chosen) (extra : List Section) :
    let seen := report disk src c
    let grown := p.grown extra
    (c.sameFiles grown = true ↔ c.files.Perm (Chosen.numbered paths)) ∧
    (c.sameLibraries grown = true ↔ c.libraries = []) ∧
    (seen.Fits grown ↔ c.moved grown = [] ∧ c.misexported grown = [] ∧ c.lost grown = []) := by
  obtain ⟨os,rfl,ps,ids,_,empty,_⟩ := DriverDirectInputs.ordered domain opened c
  have keep : paths.filter Chosen.regularPath = paths :=
    List.filter_eq_self.mpr fun s mem => regularName (DriverDomainOpen.directOfDomain domain s mem).1
  have compare (d : Chosen) := files plain settled.1 d extra
  simp only [ps,keep] at compare
  obtain ⟨opts,libs,_⟩ := slots plain settled.1
  let g := p.grown extra
  let seen := report disk src c
  have static : g.options.static = true := by
    change p.options.static = true
    simp [Options.static,opts,plain.exec]
  have vis : seen.shown g = [] := by simp [Chosen.shown,exportable,exportedFor,static]
  have same := (compare seen).mpr (List.Perm.of_eq ids)
  have loaded := (DriverNoLibChoice.exactLoads (p := g) libs seen).mpr empty
  refine ⟨compare c,DriverNoLibChoice.exactLoads libs c,?_⟩
  change seen.Fits g ↔ seen.moved g = [] ∧ seen.misexported g = [] ∧ seen.lost g = []
  simp [Chosen.Fits,Chosen.conditions,vis,same,loaded,g]

#print axioms files
#print axioms rows
end LinkReference.Equivalence.DriverDirectChoose
