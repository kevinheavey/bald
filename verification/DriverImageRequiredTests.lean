import DriverImageRequiredPilot

/-! Change the root triggers of the pair. Quantify over the file because
the required-section predicate does not inspect its contents. -/
namespace LinkReference.Equivalence.DriverImageRequired.Tests
open SystemLink SystemLink.Meaning DriverPositiveExample
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Add a -u alias for the actual first global definition. -/
private def named : Selection :=
  let p := PC.program
  let src := p.link.source
  {p with
    options := {p.options with undefined := ["forced"]},
    link := {p.link with source := {src with index := src.index.insert "forced" (p.link.key 0 1)}}}

private def mark (a : Atom) : Atom :=
  if a.file == 1 && a.data.index == 1 then
    {a with data := {a.data with flags := a.data.flags ||| 0x200000}}
  else a

private def retained : Selection :=
  {PC.program with atoms := PC.program.atoms.map mark}

private def rows (file : Nat) (addr : Option Nat) : Rows :=
  ⟨fun f n => if f == file && n == 1 then some (2,9) else none,
   fun i => if i == 2 then addr else none⟩

private def check (p : Selection) (file : Nat) (addr : Option Nat) (live : Bool) (f : File) :=
  Case.mk p ((rows file addr).install (fun _ _ => live) p {}) f

theorem noPlacement (f : File) :
    (Case.mk (PC.program.grown []) {} f).required = true :=
  required rfl _ f

private theorem member (i : Nat) (lt : i < PC.program.atoms.size) :
    PC.program.atoms[i]! ∈ PC.program.atoms := by
  rw [getElem!_pos PC.program.atoms i lt]
  exact Array.getElem_mem ..

theorem address (f : File) (base : Nat) :
    (check named 0 (some base) true f).places.base[((0,1) : Section)]? = some (base + 9) := by
  have mem : PC.program.atoms[0]! ∈ named.atoms := member 0 (by decide +kernel)
  exact (placed (rows 0 (some base)) (fun _ _ => true) {} mem).trans (by rfl)

private theorem missing {p : Selection} {a : Atom} (mem : a ∈ p.atoms) (need : Needed p a)
    (f : File) (file : Nat) (addr : Option Nat) (live : Bool)
    (absent : (rows file addr).address (fun _ _ => live) (a.file,a.data.index) = none) :
    (check p file addr live f).required = false := by
  rw [Bool.eq_false_iff]
  intro ok
  obtain ⟨v,hit⟩ := (required_iff _).mp ok a mem need
  erw [placed (rows file addr) (fun _ _ => live) {} mem,absent] at hit
  contradiction

theorem retainedControls (f : File) :
    (check retained 1 (some 4096) true f).required = true ∧
    (check retained 0 (some 4096) true f).required = false ∧
    (check retained 1 none true f).required = false ∧
    (check retained 1 (some 4096) false f).required = false := by
  have mem : mark PC.program.atoms[3]! ∈ retained.atoms :=
    Array.mem_map.mpr ⟨_,member 3 (by decide +kernel),rfl⟩
  have need : Needed retained (mark PC.program.atoms[3]!) :=
    ⟨by decide +kernel,by kernel_rfl,by kernel_rfl,.inl (by kernel_rfl)⟩
  refine ⟨?_,missing mem need f _ _ _ rfl,missing mem need f _ _ _ rfl,missing mem need f _ _ _ rfl⟩
  apply (rows_iff _ _ _ _ _).mpr
  intro a member root
  obtain ⟨b,original,rfl⟩ := Array.mem_map.mp member
  unfold mark at root ⊢
  split
  · next h => exact ⟨rfl,2,9,4096,by simp only [rows,h,ite_true],rfl⟩
  · rename_i absent
    rw [ite_eq_right absent] at root
    have none := noRoots (extra := []) rfl
    rw [unchanged rfl] at none
    exact (none b original root).elim

theorem namedControls (f : File) :
    (check named 0 (some 0) true f).required = true ∧
    (check named 1 (some 0) true f).required = false ∧
    (check named 0 none true f).required = false ∧
    (check named 0 (some 0) false f).required = false := by
  have mem : PC.program.atoms[0]! ∈ named.atoms := member 0 (by decide +kernel)
  have here : named.link.source.index["forced"]? = some (PC.program.link.key 0 1) := by
    simp [named]
  have loc : PC.program.link.place (PC.program.link.key 0 1) = .inside 0 1 0 := by kernel_rfl
  have need : Needed named PC.program.atoms[0]! :=
    ⟨by decide +kernel,by kernel_rfl,by kernel_rfl,
      .inr ((forced_iff _ _).mpr ⟨"forced",by simp [named],_,0,here,loc⟩)⟩
  refine ⟨?_,missing mem need f _ _ _ rfl,missing mem need f _ _ _ rfl,missing mem need f _ _ _ rfl⟩
  apply (rows_iff _ _ _ _ _).mpr
  intro a member root
  rcases root.2.2.2 with imp | forcedName
  · exact (noRoots (extra := []) rfl a (by rw [unchanged rfl]; exact member)
      (by rw [unchanged rfl]; exact ⟨root.1,root.2.1,root.2.2.1,.inl imp⟩)).elim
  obtain ⟨name,arg,k,off,hit,atKey⟩ := (forced_iff _ _).mp forcedName
  simp [named] at arg
  subst name
  cases Option.some.inj (hit.symm.trans here)
  obtain ⟨file,sec,_⟩ := Place.inside.inj (atKey.symm.trans loc)
  exact ⟨rfl,2,9,0,by simp [rows]; exact ⟨file,sec⟩,rfl⟩

#print axioms address
#print axioms namedControls
#print axioms retainedControls
end
end LinkReference.Equivalence.DriverImageRequired.Tests
