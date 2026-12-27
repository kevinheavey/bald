import DriverBoundLayoutReturn
import DriverPositiveExampleInput

/-! File-qualified input slots of the GNU PC32 pair, before binning.
Use the two disk reads to identify the section indices and extents.
A present, zero-sized NOBITS slot still has an identity. -/
namespace LinkReference.Equivalence.DriverBoundLayout
open Aeneas Aeneas.Std Result bald_undefined_diagnose DriverProductionRefusal
open Relr.Elf.Objects (FileInfo readInfoAs)

variable {α δ : Type} [SharedTypes.Foreign α] [Foreign δ]

private def sizes (f : FileInfo) :=
  f.sections.toList.map fun h => (h.kind,h.flags,h.size)

private def triple (xs : List (Nat × Nat × Nat)) (data : Nat) :=
  (xs[1]?,xs[data]?,xs[data+1]?)

def contributions (u : BaldStage.Parsed α) (data : Nat) :=
  triple (u.file.sections.val.map fun h => (h.sh_type.val,h.sh_flags.val,h.sh_size.val)) data

def expected (n : Nat) :=
  (some (1,6,n),some (1,3,1),some (8,3,0))

private theorem fromDisk {u : BaldStage.Parsed α} {b f k n}
    (read : BaldStage.ReadsTables u b f)
    (disk : (readInfoAs 8 1 b).toOption.map (fun i => triple (sizes i) k) = some (expected n)) :
    contributions u k = expected n := by
  rw [read.read] at disk
  have hs := read.sections
  unfold contributions
  suffices (u.file.sections.val.map fun h => (h.sh_type.val,h.sh_flags.val,h.sh_size.val)) =
      sizes f by rw [this]; exact Option.some.inj disk
  unfold sizes
  generalize u.file.sections.val = xs, f.sections.toList = ys at hs ⊢
  induction hs with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,h.kind,h.flags,h.size,ih]

private def marks (f : FileInfo) :=
  (LinkObjects.orderedBindings f, f.symbols.size, f.symbols[0]?.map (·.binding),
    f.symbols[1]?.map fun s => (s.binding,s.sect,s.name))

/-- The selected Section payload stores a symbol number. Resolve it
through the parsed file's own sym_shndx before reading the section. -/
def textSymbol (u : BaldStage.Parsed α) (count : Nat) (nm : List Nat) : Prop :=
  u.file.first_global.val = 1 ∧ u.file.symbols.val.length = count ∧
  ∃ x n k, u.file.symbols.val[1]? = some x ∧ BaldStage.text u.file.strtab x.st_name.val = nm ∧
    n.val = 1 ∧ u.file.sym_shndx n = ok k ∧ k.val = 1

private theorem textFromDisk {u : BaldStage.Parsed α} {b f count nm}
    (read : BaldStage.ReadsTables u b f)
    (disk : (readInfoAs 8 1 b).toOption.map marks =
      some (true,count,some 0,some (1,1,nm))) : textSymbol u count nm := by
  rw [read.read] at disk
  change some (marks f) = _ at disk
  simp only [marks,Option.some.injEq,Prod.mk.injEq,Option.map_eq_some_iff] at disk
  obtain ⟨ordered,size,⟨z,hz,bz⟩,s,hs,bs,sect,spelling⟩ := disk
  have pos := (read.globals ordered 0 z hz).mp bz
  have upper := (read.globals ordered 1 s hs).mpr
  have first : u.file.first_global.val = 1 := by omega
  have len := read.symbols.1
  have lt : 1 < f.symbols.size := Array.getElem?_eq_some_iff.mp hs |>.choose
  have hx : u.file.symbols.val[1]? = some (u.file.symbols.val[1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  let x := u.file.symbols.val[1]'(by omega)
  have same := read.symbols.2 1 x s hx hs
  obtain ⟨n,k,hn,run,idx⟩ := same.sect
  refine ⟨first,len.trans size,x,n,k,hx,same.spelling.trans spelling,hn,run,?_⟩
  rw [sect] at idx
  change BaldStage.index x k.val = 1 at idx
  unfold BaldStage.index at idx
  split at idx <;> omega

private theorem fromBoth {u : BaldStage.Parsed α} {b f k n count nm}
    (read : BaldStage.ReadsTables u b f)
    (disk : (readInfoAs 8 1 b).toOption.map (fun i => (triple (sizes i) k, marks i)) =
      some (expected n,true,count,some 0,some (1,1,nm))) :
    contributions u k = expected n ∧ textSymbol u count nm := by
  rw [read.read] at disk
  obtain ⟨sections,syms⟩ := Prod.mk.inj (Option.some.inj disk)
  exact ⟨fromDisk read (by rw [read.read]; exact congrArg some sections),
    textFromDisk read (by rw [read.read]; exact congrArg some syms)⟩

/- Check each ELF read once for both the slot identities and the
symbol that selects text. The two names are _start and f. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem headers {u v : BaldStage.Parsed α} {f g}
    (left : BaldStage.ReadsTables u DriverPositiveExample.PC.first f)
    (right : BaldStage.ReadsTables v LinkShared.second g) :
    (contributions u 3 = expected 8 ∧ textSymbol u 3 [95,115,116,97,114,116]) ∧
    (contributions v 2 = expected 1 ∧ textSymbol v 2 [102]) :=
  ⟨fromBoth left (by kernel_rfl),fromBoth right (by kernel_rfl)⟩

/-- Read a nonlocal slot and then the selected definition from one
binding. A file ID is part of the identity, even at equal symbol indices. -/
def owner (b : BaldStage.Binding α) (file offset : Nat) := do
  let row ← b.files[file]?
  let id ← row[offset]?
  let g ← b.globals[(show Std.U32 from id).val]?
  return g.def

variable [Calls δ] {P ε : Type} {failure : Observation anyhow.Error → ε}
  {pop : P} {j : Job δ} {d : Job δ × P}

/-- The two actual maps have respectively two and one nonlocal slots.
The caller's second slot and the provider's first select the same f.
Global IDs are supplied by resolution, with no hard-coded numbering. -/
theorem owners (names : Names δ α) (ran : handoff failure pop j = .ok d)
    {entry target : Std.U32} {a b : bald_resolve_types.Global (σ := δ)}
    (rows : j.res.file_globals.val.map (·.val) = [[entry,target],[target]])
    (start : j.res.globals.val[entry.val]? = some a) (startDef : a.def = .Section ⟨0#u32,1#u32⟩)
    (hit : j.res.globals.val[target.val]? = some b) (targetDef : b.def = .Section ⟨1#u32,1#u32⟩) :
    let binding := project names d.1
    binding.files = [[entry,target],[target]] ∧
    owner binding 0 0 = some (.Section ⟨0#u32,1#u32⟩) ∧
    owner binding 0 1 = some (.Section ⟨1#u32,1#u32⟩) ∧
    owner binding 1 0 = some (.Section ⟨1#u32,1#u32⟩) ∧
    owner binding 0 1 ≠ some (.Section ⟨0#u32,1#u32⟩) := by
  rw [(fields names ran).1]
  have maps : (project names j).files = [[entry,target],[target]] := rows
  have l : (project names j).globals[entry.val]? = some (global names a) := by
    simp [project,binding,start]
  have r : (project names j).globals[target.val]? = some (global names b) := by
    simp [project,binding,hit]
  refine ⟨maps,?_,?_,?_,?_⟩
  all_goals simp [owner,maps,l,r,global,startDef,targetDef,definition]

/-- Transport every retained section, including the two empty .bss
entries, with its complete header, origin, and associated relocation
reader. Position is the occurrence index, never a path lookup. -/
theorem retained (names : Names δ α) (objects : P → List (BaldStage.Parsed α))
    (ran : handoff failure pop j = .ok d)
    (plain : j.args.discarded.val = [none,none]) (f s : Nat)
    {u h} (atFile : (objects pop)[f]? = some u)
    (atHeader : u.file.sections.val[s]? = some h) :
    (objects d.2)[f]? = some u ∧
    ((objects d.2)[f]?.bind fun v => v.file.sections.val[s]?) = some h ∧
    (project names d.1).dropped f s = false := by
  obtain ⟨same,rfl,_⟩ := fields names ran
  refine ⟨atFile,by rw [atFile]; exact atHeader,?_⟩
  rw [same]
  match f with
  | 0 | 1 | _+2 => simp [project,binding,plain]

#print axioms headers
#print axioms owners
#print axioms retained
end LinkReference.Equivalence.DriverBoundLayout
