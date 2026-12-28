import DriverDomainNamesSelection
import DriverDomainSymbolKindsSelection
import DriverStrongHome
import DriverGnuDomainPositive

/-! The two ordinary GNU inputs of the live PC32 example. Compute a candidate
table independently of the reference globals, then check every defining row. -/
namespace LinkReference.Equivalence.DriverHomePair
open DriverPositiveExample.PC DriverGnuDomain DriverStrongHome
open SystemLink SystemLink.Meaning SystemLink.Stages
open SystemExample (b read_b)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 100000000
attribute [local cbv_opaque] LinkReference.System.named

theorem pair : program.link.source.files = #[a,b] := by kernel_rfl

private theorem direct : ∀ o ∈ program.link.source.files,
    Direct files o.path ∧ files.read o.path = some o.bytes := by
  rw [pair]
  intro o mem
  simp at mem
  rcases mem with rfl | rfl
  · exact ⟨⟨by decide +kernel,by decide +kernel,rfl,first,by kernel_rfl,caller⟩,
      by change _ = some one; rw [one_is]; kernel_rfl⟩
  · exact ⟨⟨by decide +kernel,by decide +kernel,rfl,LinkShared.second,by kernel_rfl,callee⟩,
      by change _ = some LinkShared.Run.two; rw [LinkShared.Run.two_is]; kernel_rfl⟩

theorem ordinary : DriverFileNoFrames.Absent program ∧ DriverNoResolvers.NoIFunc program := by
  constructor
  · apply (DriverDomainNames.selected bfd.1 ?_).2
    intro o mem
    obtain ⟨⟨_,_,_,bytes,found,reg⟩,disk⟩ := direct o mem
    exact Option.some.inj (found.symm.trans disk) ▸ reg
  · apply DriverDomainSymbolKinds.noIFunc asked unexcused direct
    rw [pair]
    intro o mem original read
    simp at mem
    rcases mem with rfl | rfl
    · change ObjectFile.read "a.o" one = _ at read
      rw [one_is,read_a] at read
      cases read
      exact Nat.le_refl _
    · change ObjectFile.read "b.o" LinkShared.Run.two = _ at read
      rw [LinkShared.Run.two_is,read_b] at read
      cases read
      exact Nat.le_refl _

/-- Check the actual offers after group removal, including alias expansion.
The caller demands f at row 2 and only the second file offers it. -/
theorem summaries :
    let src := program.link.source
    let caller := src.files[0]!.summary src.dropped[0]!
    let provider := src.files[1]!.summary src.dropped[1]!
    caller.demands = #[⟨"f",2,true,true⟩] ∧
    caller.offers = #[⟨"_start",1,.regular false⟩] ∧
    provider.offers = #[⟨"f",1,.regular false⟩] := by
  cbv

/-- Only for the ordinary pair. Inserting a later row would mask a
collision, so uniqueness below is checked on the inputs themselves. -/
noncomputable def binding : Binding :=
  let objects := #[a,b]
  ⟨objects, (List.range objects.size).foldl (fun table f =>
    let rows := objects[f]!.symbols
    (List.range rows.size).foldl (fun acc j =>
      let y := rows[j]!
      if y.binding == 1 && (y.location matches .inside _ | .absolute) then
        acc.insert y.name (f,j)
      else acc) table) {}⟩

noncomputable def entry : Key := program.link.key 0 1
noncomputable def target : Key := program.link.key 0 2

/-- Follow the spelling index as well as both per-object tables. -/
theorem lookup :
    program.link.source.index["f"]? = some target ∧
    program.link.source.names[0]![2]! = some target ∧
    program.link.source.names[1]![1]! = some target ∧
    program.link.name target = "f" ∧
    program.link.source.globals[target]!.owner = .regular 1 1 ∧
    binding.winners["f"]? = some (1,1) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · cbv
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · cbv

/-- Even weak, local and tentative rows are included in this exclusion. -/
theorem defined {f j : Nat} (hf : f < program.link.source.files.size)
    (hj : j < program.link.source.files[f]!.symbols.size)
    (loc : program.link.source.files[f]!.symbols[j]!.location ≠ .undefined) :
    (f = 0 ∧ j = 1) ∨ (f = 1 ∧ j = 1) := by
  rw [pair] at hf hj loc
  change f < 2 at hf
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
  · change j < 3 at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact (loc rfl).elim
    · exact .inl ⟨rfl,rfl⟩
    · exact (loc rfl).elim
  · change j < 2 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact (loc rfl).elim
    · exact .inr ⟨rfl,rfl⟩

/-- A second definition of f cannot be hidden by either table insertion
or by a different binding class. There are no shared providers either. -/
theorem noCompetitor :
    program.link.source.libraries = #[] ∧
    (List.range program.link.source.globals.size).filter
      (fun k => program.link.name k == "f") = [target] ∧
    ∀ f j, f < program.link.source.files.size →
      j < program.link.source.files[f]!.symbols.size →
      program.link.source.files[f]!.symbols[j]!.name = "f" →
      program.link.source.files[f]!.symbols[j]!.location ≠ .undefined →
      f = 1 ∧ j = 1 := by
  refine ⟨by kernel_rfl,by kernel_rfl,?_⟩
  intro f j hf hj name loc
  rcases defined hf hj loc with ⟨rfl,rfl⟩ | pos
  · rw [pair] at name
    exact absurd name (by decide +kernel)
  · exact pos

theorem unique {name : String} {f j g s : Nat}
    (x : Strong program.link.source.files name f j)
    (y : Strong program.link.source.files name g s) : f = g ∧ j = s := by
  have pos {i n} (z : Strong program.link.source.files name i n) :=
    defined z.file z.row (by
      intro undef
      have d := z.defined
      simp [undef] at d)
  have same := x.spelling.trans y.spelling.symm
  rw [pair] at same
  rcases pos x with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases pos y with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | exact ⟨rfl,rfl⟩ | exact absurd same (by decide +kernel)

private theorem boundAt {k f : Nat}
    (global : program.link.isGlobal k = true)
    (owner : program.link.source.globals[k]!.owner = .regular f 1)
    (win : binding.winners[program.link.name k]? = some (f,1))
    (strong : Strong binding.files (program.link.name k) f 1)
    (path : binding.files[f]!.path ≠ "<common>")
    (label : Chosen.called program f = (binding.files[f]!.path,0)) :
    Bound program binding k := by
  have eq : program.link.source.files = binding.files := pair
  refine ⟨global,⟨f,1,owner,eq.symm ▸ strong⟩,⟨f,1,?_⟩,fun _ _ _ _ => unique⟩
  exact ⟨win,strong,by rw [eq]; exact strong.file,by rw [eq]; exact strong.row,
    by rw [eq],by rw [eq],by rw [eq]; exact path,by rw [eq]; exact label⟩

theorem pairUnits : Chosen.units program = #[("a.o",0),("b.o",0)] := by
  have paths : (program.link.source.files.map (·.path)).toList = ["a.o","b.o"] := by kernel_rfl
  rw [Chosen.units,paths]
  simp [Chosen.numbered,Std.HashMap.getD_insert]

theorem boundEntry : Bound program binding entry := by
  refine boundAt (k := entry) (f := 0) (by kernel_rfl) (by kernel_rfl) (by cbv) ?_ (by decide +kernel)
    (by rw [Chosen.called,pairUnits]; rfl)
  exact ⟨by decide +kernel,by decide +kernel,by kernel_rfl,rfl,.inl ⟨1,rfl⟩⟩

theorem boundTarget : Bound program binding target := by
  obtain ⟨_,_,_,name,owner,win⟩ := lookup
  refine boundAt (k := target) (f := 1) (by kernel_rfl) owner (by rw [name]; exact win)
    ?_ (by decide +kernel) (by rw [Chosen.called,pairUnits]; rfl)
  exact ⟨by decide +kernel,by decide +kernel,by kernel_rfl,rfl,.inl ⟨1,rfl⟩⟩

#print axioms summaries
#print axioms lookup
#print axioms noCompetitor
#print axioms ordinary
#print axioms boundEntry
#print axioms boundTarget
end LinkReference.Equivalence.DriverHomePair
