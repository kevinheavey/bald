import SelectionStage

/-! The definitions check for ordinary objects with distinct paths. The two
binders supply positions independently. Uniqueness concerns input rows,
not addresses, so even two definitions at equal offsets must be ruled out. -/
namespace DriverStrongHome
open Std SystemLink SystemLink.Meaning SystemLink.Stages

/-- Selected objects in input order and the result of binding by name.
The positions are object index and symbol table index, not section index. -/
structure Binding where
  files : Array ObjectFile
  winners : HashMap String (Nat × Nat)

/-- Decode a winner without consulting the reference globals or places. -/
def Binding.read (b : Binding) (pos : Nat × Nat) : Home :=
  if pos.1 < b.files.size ∧ pos.2 < b.files[pos.1]!.symbols.size then
    let file := b.files[pos.1]!
    let y := file.symbols[pos.2]!
    match y.location with
    | .inside n => .inside (file.path,0) n y.value
    | .absolute => .absolute y.value
    | _ => .missing
  else .missing

def Binding.homes (b : Binding) : HashMap String Home :=
  b.winners.map fun _ pos => b.read pos

/-- STB_GLOBAL definitions in sections or at absolute addresses.
In particular a global undefined row does not compete with its provider. -/
structure Strong (files : Array ObjectFile) (name : String) (f j : Nat) : Prop where
  file : f < files.size
  row : j < files[f]!.symbols.size
  spelling : files[f]!.symbols[j]!.name = name
  binding : files[f]!.symbols[j]!.binding = 1
  defined : (∃ n, files[f]!.symbols[j]!.location = .inside n) ∨
    files[f]!.symbols[j]!.location = .absolute

/-- Only the winning row needs positional correspondence. The file label
premise leaves path numbering upstream and restricts this case to occurrence zero. -/
structure Winner (p : Selection) (b : Binding) (name : String) (f j : Nat) : Prop where
  lookup : b.winners[name]? = some (f,j)
  strong : Strong b.files name f j
  file : f < p.link.source.files.size
  row : j < p.link.source.files[f]!.symbols.size
  same : b.files[f]!.symbols[j]! = p.link.source.files[f]!.symbols[j]!
  path : b.files[f]!.path = p.link.source.files[f]!.path
  ordinary : p.link.source.files[f]!.path ≠ "<common>"
  label : Chosen.called p f = (p.link.source.files[f]!.path,0)

/-- No agreement of owner indices is assumed. -/
structure Bound (p : Selection) (b : Binding) (k : Key) : Prop where
  global : p.link.isGlobal k = true
  owner : ∃ g s, p.link.source.globals[k]!.owner = .regular g s ∧
    Strong p.link.source.files (p.link.name k) g s
  winner : ∃ f j, Winner p b (p.link.name k) f j
  unique : ∀ f j g s, Strong p.link.source.files (p.link.name k) f j →
    Strong p.link.source.files (p.link.name k) g s → f = g ∧ j = s

variable {p : Selection} {b : Binding} {k : Key} {c : Chosen}

theorem Bound.position (h : Bound p b k) :
    ∃ f j, Winner p b (p.link.name k) f j ∧ p.link.source.globals[k]!.owner = .regular f j := by
  obtain ⟨f,j,w⟩ := h.winner
  obtain ⟨g,s,owner,strong⟩ := h.owner
  have ref : Strong p.link.source.files (p.link.name k) f j := by
    refine ⟨w.file,w.row,?_,?_,?_⟩ <;> rw [← w.same]
    · exact w.strong.spelling
    · exact w.strong.binding
    · exact w.strong.defined
  obtain ⟨hg,hs⟩ := h.unique g s f j strong ref
  rw [hg,hs] at owner
  exact ⟨f,j,w,owner⟩

theorem Bound.homeIn (h : Bound p b k) :
    b.homes[p.link.name k]? = some (Chosen.homeIn p (Chosen.units p) k) := by
  obtain ⟨f,j,w,owner⟩ := h.position
  have label := w.label
  unfold Chosen.called at label
  have loc := w.strong.defined
  rw [w.same] at loc
  rcases loc with ⟨n,inside⟩ | absolute
  · simp [Binding.homes,w.lookup,Binding.read,ite_eq_left (And.intro w.strong.file w.strong.row),
      w.same,w.path,Chosen.homeIn,
      Linkage.place,Linkage.definition,h.global,owner,inside,w.ordinary,label]
  · simp [Binding.homes,w.lookup,Binding.read,ite_eq_left (And.intro w.strong.file w.strong.row),
      w.same,Chosen.homeIn,
      Linkage.place,Linkage.definition,h.global,owner,absolute]

/-- Covers roots and relocation uses, including repeated uses of one key. -/
theorem moved (report : c.homes = b.homes) (all : ∀ k ∈ c.used p, Bound p b k) :
    c.moved p = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro k used
  simp [report,(all k used).homeIn]

theorem definitions (report : c.homes = b.homes) (all : ∀ k ∈ c.used p, Bound p b k) :
    (c.conditions p)[2]? = some ("definitions",true) := by
  simp [Chosen.conditions,moved report all]

/-- If the caller has just one global row of this spelling and it is
undefined, the provider must be another object. Follow the names table
of the relocation, without requiring the name to be a root. -/
theorem crossFile {f : Nat} {r : Reloc}
    (use : (f,r) ∈ c.uses p)
    (_file : f < p.link.source.files.size)
    (_row : r.symbol < p.link.source.files[f]!.symbols.size)
    (undef : p.link.source.files[f]!.symbols[r.symbol]!.location = .undefined)
    (spelling : p.link.source.files[f]!.symbols[r.symbol]!.name = p.link.name k)
    (onlyRow : ∀ j, j < p.link.source.files[f]!.symbols.size →
      p.link.source.files[f]!.symbols[j]!.binding = 1 →
      p.link.source.files[f]!.symbols[j]!.name =
        p.link.source.files[f]!.symbols[r.symbol]!.name → j = r.symbol)
    (key : p.link.source.names[f]![r.symbol]! = some k)
    (h : Bound p b k) (report : c.homes = b.homes) :
    k ∈ c.used p ∧ k ∉ c.moved p ∧
    ∃ g j, g ≠ f ∧ p.link.definition k = some (g,p.link.source.files[g]!.symbols[j]!) ∧
      b.winners[p.link.name k]? = some (g,j) ∧
      c.homes[p.link.name k]? = some (b.read (g,j)) := by
  have used : k ∈ c.used p := by
    refine List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨(f,r),use,?_⟩),h.global⟩
    simp [Linkage.key,key]
  refine ⟨used,?_,?_⟩
  · simp [Chosen.moved,report,h.homeIn]
  obtain ⟨g,j,w,owner⟩ := h.position
  refine ⟨g,j,?_,by simp [Linkage.definition,h.global,owner],w.lookup,?_⟩
  · rintro rfl
    have s := w.strong
    have name := s.spelling
    have bind := s.binding
    have loc := s.defined
    rw [w.same] at name bind loc
    rw [onlyRow j w.row bind (name.trans spelling.symm),undef] at loc
    simp at loc
  · simp [report,Binding.homes,w.lookup]

end DriverStrongHome
