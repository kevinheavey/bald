/-! What a patch must do when an edit changes which names files define or use.

A *full link* reads files, decides what each name means and which sections stay, and writes addresses into
the fields of those sections. A *patch* starts from the file of an earlier full link or patch. It writes some
objects again (it *repairs* them) and leaves the others where they are, with the addresses that they hold.
`Right` says that nobody who follows a reference can tell the patched file from a full link of the new files:

1. the full link reports no error,
2. each section that the full link keeps is there, and any other one that is there is `Spare`,
3. each reference in a section that the full link keeps leads to what the name means to the full link.

`right` proves this from what a patch checks (`Checked`). About a full link it assumes only `Full`. Nothing here
depends on the kind of output, on the target or on GNU or LLD mode: `rule`, `load` and `root` stand for them.
Edits that change no name are the subject of `PatchedLink`, and the room for sections that of stream 94. -/
namespace ChangedNames
variable {File Name Say : Type}

/-- A section by its file and its index there. Copies of a COMDAT group in several files count as one section if they are
the same: equal bytes, sizes, alignment and unwind records, and relocations that lead to the same things. Bald compares them. -/
abbrev Part (File : Type) := File × Nat

/-- What a reference leads to. -/
inductive Meaning (File : Type) where
  /-- A place in a section: a function, a variable or anything else that an input defines. -/
  | place (part : Part File) (offset : Int)
  /-- A number that is no place, such as an absolute symbol or a symbol that the link itself defines. -/
  | number (value : Int)
  /-- Whatever the loader finds in the library, under a name and version. -/
  | library (file : File) (name : String) (version : Option String)
  /-- Zero, for a weak reference that nothing defines. -/
  | nothing
  /-- A strong reference that nothing defines. It is an error if a section that stays has it. -/
  | missing

/-- What a link reads of a file: an object, a member of an archive or a shared library. -/
structure Input (File Name Say : Type) where
  /-- All that the file says of a name: how it defines it, or that it wants it, with binding, visibility,
  version, size and group. `none` if it does not have the name. -/
  says : Name → Option Say
  /-- The names that relocations of a section refer to. -/
  uses : Nat → Name → Prop
  /-- The sections of the same file that they refer to without a global name. -/
  own : Nat → Nat → Prop

/-- One full link. The command is part of `Full`, since a patch needs the same one. -/
structure Link (File Name Say : Type) where
  input : File → Input File Name Say
  /-- The files that take part: those that the command names, and the members that it loads. -/
  loaded : File → Prop
  /-- `none` if the link reports an error whoever uses the name, such as a second strong definition. -/
  means : Name → Option (Meaning File)
  /-- The sections in the output. -/
  kept : Part File → Prop

/-- What the files that take part say of a name. -/
noncomputable def Link.said (l : Link File Name Say) (n : Name) (f : File) : Option Say :=
  open Classical in if l.loaded f then (l.input f).says n else none

/-- The command's part in a full link. The order of the files is part of `rule` and `load`. -/
structure Command (File Name Say : Type) where
  rule : Name → (File → Option Say) → Option (Meaning File)
  load : (Name → File → Option Say) → File → Prop
  /-- Sections that stay without a reference: the entry, initializers, exported definitions, `KEEP`, `-u` and, without
  `--gc-sections`, all. A definition can be exported because a library says that it wants the name. -/
  root : (Name → Option (Meaning File)) → (Name → File → Option Say) → Part File → Prop

/-- What stays: the roots, and what a section that stays refers to. -/
inductive Reached (c : Command File Name Say) (l : Link File Name Say) : Part File → Prop where
  | root {p} (h : c.root l.means l.said p) : Reached c l p
  | own {p i} (from_ : Reached c l p) (h : (l.input p.1).own p.2 i) : Reached c l (p.1,i)
  | name {p q n k} (from_ : Reached c l p) (h : (l.input p.1).uses p.2 n) (m : l.means n = some (.place q k)) : Reached c l q

/-- **What is assumed of a full link** that succeeds. Streams 80, 81 and 82 prove these for archives, names and sections. -/
structure Full (c : Command File Name Say) (l : Link File Name Say) : Prop where
  /-- Which files take part depends on what files say of names. -/
  loads : ∀ f, l.loaded f ↔ c.load (fun n f => (l.input f).says n) f
  /-- The meaning of a name depends on what the files that take part say of *this* name. -/
  binds : ∀ n, l.means n = c.rule n (l.said n)
  /-- Exactly what a root reaches stays. -/
  keeps : ∀ p, l.kept p ↔ Reached c l p

/-- The file that a patch leaves. -/
structure Patched (File Name : Type) where
  /-- The files whose sections the patch wrote again: the list of objects to repair. -/
  repaired : File → Prop
  has : Part File → Prop
  /-- Where a reader arrives who follows the bytes of a section's references to a name, through the jump that a
  patch leaves at the old address of a function that moved. -/
  leads : Part File → Name → Option (Meaning File)

/-- A section that a full link would drop and a patch may leave: its file was not repaired, it stayed in the link before,
and `quiet`. That means that a loader, a debugger or an unwinder does not meet it: it has no thread-local data,
no unwind record, no place that the loader relocates, and no library is needed for it alone. -/
def Spare (quiet : Part File → Prop) (before : Part File → Prop) (p : Patched File Name) (s : Part File) : Prop :=
  ¬p.repaired s.1 ∧ before s ∧ quiet s

/-- **The claim**, about the full link `new` of the edited files. -/
structure Right (quiet : Part File → Prop) (before : Part File → Prop) (new : Link File Name Say) (p : Patched File Name) : Prop where
  accepts : (∀ n, new.means n ≠ none) ∧ ∀ s n, new.kept s → (new.input s.1).uses s.2 n → new.means n ≠ some .missing
  sections : ∀ s, new.kept s → p.has s
  others : ∀ s, p.has s → new.kept s ∨ Spare quiet before p s
  names : ∀ s n, new.kept s → (new.input s.1).uses s.2 n → p.leads s n = new.means n

/-- A file whose part in the link changes: it was edited, or is loaded now and was not, or the other way round. -/
def Moved (old new : Link File Name Say) (f : File) : Prop :=
  old.input f ≠ new.input f ∨ ¬(old.loaded f ↔ new.loaded f)

/-- A name that such a file has. Only these can change their meaning (`untouched`). -/
def Touched (old new : Link File Name Say) (n : Name) : Prop :=
  ∃ f, Moved old new f ∧ (old.said n f ≠ none ∨ new.said n f ≠ none)

/-- **What a patch checks**, or else Bald links in full. `before` is the file that it starts from. -/
structure Checked (c : Command File Name Say) (quiet : Part File → Prop) (old new : Link File Name Say) (before p : Patched File Name) :
    Prop where
  /-- Every file whose part changes is repaired. -/
  edited : ∀ f, Moved old new f → p.repaired f
  /-- The full link reports no error about a name that may have changed its meaning, nor would it about one that a repaired
  section uses. -/
  clear : ∀ n, Touched old new n → new.means n ≠ none
  found : ∀ s n, p.has s → (new.input s.1).uses s.2 n → p.repaired s.1 ∨ Touched old new n → new.means n ≠ some .missing
  /-- A repaired section leads to what the names mean now. -/
  wrote : ∀ s n, p.has s → p.repaired s.1 → (new.input s.1).uses s.2 n → p.leads s n = new.means n
  /-- The addresses in other sections still lead where they led: the definition stayed, or it left a jump. -/
  stays : ∀ s n, p.has s → ¬p.repaired s.1 → (new.input s.1).uses s.2 n → ¬Touched old new n → p.leads s n = before.leads s n
  /-- If the meaning of the name may have changed, they lead to the new one. Otherwise the section has to be repaired. -/
  reaches : ∀ s n, p.has s → ¬p.repaired s.1 → (new.input s.1).uses s.2 n → Touched old new n → p.leads s n = new.means n
  /-- The roots of the new link are there, and what the sections there refer to. -/
  roots : ∀ s, c.root new.means new.said s → p.has s
  own : ∀ s i, p.has s → (new.input s.1).own s.2 i → p.has (s.1,i)
  names : ∀ s n q k, p.has s → (new.input s.1).uses s.2 n → new.means n = some (.place q k) → p.has q
  /-- No more is there than that, apart from what may stay. -/
  spare : ∀ s, p.has s → Reached c new s ∨ Spare quiet before.has p s
  /-- An unrepaired section was there before. -/
  there : ∀ s, p.has s → ¬p.repaired s.1 → before.has s

theorem said_same {old new : Link File Name Say} {n : Name} (same : ¬Touched old new n) : old.said n = new.said n := by
  funext f
  by_cases h : Moved old new f
  · have none_ := not_or.mp fun q => same ⟨f,h,q⟩
    rw [Classical.not_not.mp none_.1,Classical.not_not.mp none_.2]
  · have ⟨input,loaded⟩ := not_or.mp h
    unfold Link.said
    rw [Classical.not_not.mp input]
    have both := Classical.not_not.mp loaded
    by_cases now : new.loaded f <;> simp [both,now]

/-- A name that no moved file has keeps its meaning. -/
theorem untouched {c : Command File Name Say} {old new : Link File Name Say} (a : Full c old) (b : Full c new) {n : Name}
    (same : ¬Touched old new n) : new.means n = old.means n := by
  rw [a.binds,b.binds,said_same same]

/-- If the files that take part say the same of every name, no member is loaded or dropped. -/
theorem same_members {c : Command File Name Say} {old new : Link File Name Say} (a : Full c old) (b : Full c new)
    (same : ∀ f n, (old.input f).says n = (new.input f).says n) (f : File) : old.loaded f ↔ new.loaded f := by
  rw [a.loads,b.loads]
  have : (fun n f => (old.input f).says n) = fun n f => (new.input f).says n := by funext n f; exact same f n
  rw [this]

/-- What an earlier link or patch leaves for the next one: the references of each section that is there lead to what the
names mean, also in a `Spare` one, and there was no error. -/
structure Sound (l : Link File Name Say) (p : Patched File Name) : Prop where
  clear : ∀ n, l.means n ≠ none
  found : ∀ s n, p.has s → (l.input s.1).uses s.2 n → l.means n ≠ some .missing
  leads : ∀ s n, p.has s → (l.input s.1).uses s.2 n → p.leads s n = l.means n

theorem sound {c : Command File Name Say} {quiet : Part File → Prop} {old new : Link File Name Say} {before p : Patched File Name}
    (a : Full c old) (b : Full c new) (start : Sound old before) (check : Checked c quiet old new before p) : Sound new p := by
  have still : ∀ f, ¬p.repaired f → old.input f = new.input f := fun f fixed =>
    Classical.byContradiction fun h => fixed (check.edited f (Or.inl h))
  refine ⟨fun n => ?_,fun s n has uses => ?_,fun s n has uses => ?_⟩
  · by_cases touched : Touched old new n
    · exact check.clear n touched
    · exact untouched a b touched ▸ start.clear n
  · by_cases h : p.repaired s.1 ∨ Touched old new n
    · exact check.found s n has uses h
    · have ⟨fixed,touched⟩ := not_or.mp h
      exact untouched a b touched ▸ start.found s n (check.there s has fixed) (still _ fixed ▸ uses)
  · by_cases fixed : p.repaired s.1
    · exact check.wrote s n has fixed uses
    · by_cases touched : Touched old new n
      · exact check.reaches s n has fixed uses touched
      · rw [check.stays s n has fixed uses touched,start.leads s n (check.there s has fixed) (still _ fixed ▸ uses),
          untouched a b touched]

/-- **A patch that passes its checks is right**, and leaves a file from which the next patch can start. -/
theorem right {c : Command File Name Say} {quiet : Part File → Prop} {old new : Link File Name Say} {before p : Patched File Name}
    (a : Full c old) (b : Full c new) (start : Sound old before) (check : Checked c quiet old new before p) :
    Right quiet before.has new p ∧ Sound new p := by
  have now := sound a b start check
  have reached : ∀ s, Reached c new s → p.has s := by
    intro s h
    induction h with
    | root h => exact check.roots _ h
    | own _ h ih => exact check.own _ _ ih h
    | name _ h m ih => exact check.names _ _ _ _ ih h m
  have there := fun s h => reached s ((b.keeps s).mp h)
  exact ⟨⟨⟨now.clear,fun s n h => now.found s n (there s h)⟩,there,fun s h => (check.spare s h).imp (b.keeps s).mpr id,
    fun s n h => now.leads s n (there s h)⟩,now⟩

/-- A section refers to another one of its file, or to one that a name means. -/
def Link.refers (l : Link File Name Say) (p s : Part File) : Prop :=
  (s.1 = p.1 ∧ (l.input p.1).own p.2 s.2) ∨ ∃ n k, (l.input p.1).uses p.2 n ∧ l.means n = some (.place s k)

/-- **When a patch may clear a section** of a file that did not change. It asks two questions: whether the chain of references
that the full link recorded is intact (`held`), and whether something else keeps the section (`saved`). If both answers are
no, a full link of the new files drops it too. `holds_exact` in `RecordedChain` is about the first answer in Bald's Rust, and
`walk_exact` in `BrokenChain` about the second. -/
theorem dropped {c : Command File Name Say} {new : Link File Name Say} (full : Full c new) {changed : File → Prop}
    {held saved : Part File → Prop}
    (roots : ∀ s, ¬changed s.1 → c.root new.means new.said s → held s ∨ saved s)
    (used : ∀ p s, changed p.1 → new.kept p → new.refers p s → saved s)
    (callers : ∀ p s, ¬changed p.1 → held p ∨ saved p → new.refers p s → saved s) :
    ∀ s, ¬changed s.1 → ¬held s → ¬saved s → ¬new.kept s := by
  have found : ∀ s, Reached c new s → ¬changed s.1 → held s ∨ saved s := by
    intro s h
    have on : ∀ {p s}, Reached c new p → (¬changed p.1 → held p ∨ saved p) → new.refers p s → held s ∨ saved s :=
      fun {p s} from_ ih edge => .inr <| Classical.byCases (fun moved : changed p.1 => used p s moved ((full.keeps p).mpr from_) edge)
        fun same => callers p s same (ih same) edge
    induction h with
    | root h => exact fun same => roots _ same h
    | own from_ h ih => exact fun _ => on from_ ih (.inl ⟨rfl,h⟩)
    | name from_ h m ih => exact fun _ => on from_ ih (.inr ⟨_,_,h,m⟩)
  exact fun s same no none_ kept => (found s ((full.keeps s).mp kept) same).elim no none_

/-- A full link leaves a file from which a patch can start, if its fields hold what the names mean. -/
theorem first {l : Link File Name Say} {p : Patched File Name} (clear : ∀ n, l.means n ≠ none)
    (found : ∀ s n, l.kept s → (l.input s.1).uses s.2 n → l.means n ≠ some .missing) (has : ∀ s, p.has s ↔ l.kept s)
    (fields : ∀ s n, l.kept s → (l.input s.1).uses s.2 n → p.leads s n = l.means n) : Sound l p :=
  ⟨clear,fun s n h => found s n ((has s).mp h),fun s n h => fields s n ((has s).mp h)⟩

/-! The assumptions hold together, here for the smallest edit of a definition. File `false` calls the only name from its
section 0, which is a root, and has a section 1 that nothing uses. File `true` defines the name, and is edited. -/
namespace Example

def input (value : Nat) : Bool → Input Bool Unit Nat
  | false => ⟨fun _ => none,fun i _ => i = 0,fun _ _ => False⟩
  | true => ⟨fun _ => some value,fun _ _ => False,fun _ _ => False⟩

def command : Command Bool Unit Nat where
  rule _ said := some (if said true = none then .missing else .place (true,0) 0)
  load _ _ := True
  root _ _ p := p = (false,0)

def link (value : Nat) : Link Bool Unit Nat := ⟨input value,fun _ => True,fun _ => some (.place (true,0) 0),fun p => p.2 = 0⟩

theorem kept (value : Nat) (p : Part Bool) : p.2 = 0 ↔ Reached command (link value) p := by
  have main : Reached command (link value) (false,0) := .root rfl
  constructor
  · obtain ⟨f,i⟩ := p
    rintro rfl
    cases f
    · exact main
    · exact .name main (n := ()) (k := 0) rfl rfl
  · intro h
    induction h with
    | root h => exact h ▸ rfl
    | @own p i _ h _ => obtain ⟨f,_⟩ := p; cases f <;> exact h.elim
    | name _ _ m _ => cases m; rfl

theorem full (value : Nat) : Full command (link value) where
  loads _ := Iff.rfl
  binds _ := by simp [command,link,Link.said,input]
  keeps := kept value

/-- The file with the definition is written again. -/
def file (repaired : Bool → Prop) : Patched Bool Unit := ⟨repaired,fun p => p.2 = 0,fun _ _ => some (.place (true,0) 0)⟩

theorem checked : Checked command (fun _ => True) (link 1) (link 2) (file fun _ => False) (file (· = true)) where
  edited f h := by
    cases f
    · exact absurd rfl (h.resolve_right (by simp [link]))
    · rfl
  clear _ _ := by simp [link]
  found _ _ _ _ _ := by simp [link]
  wrote _ _ _ _ _ := rfl
  stays _ _ _ _ _ _ := rfl
  reaches _ _ _ _ _ _ := rfl
  roots _ h := h ▸ rfl
  own s _ _ h := by obtain ⟨f,_⟩ := s; cases f <;> exact h.elim
  names _ _ _ _ _ _ m := by cases m; rfl
  spare s h := .inl ((kept 2 s).mp h)
  there _ h _ := h

/-- What `right` assumes. The name is among those that can have changed. -/
example : Touched (link 1) (link 2) () ∧ Right (fun _ => True) (file fun _ => False).has (link 2) (file (· = true)) := by
  refine ⟨⟨true,.inl fun h => ?_,.inl (by simp [Link.said,link,input])⟩,(right (full 1) (full 2) ?_ checked).1⟩
  · have := congrArg (·.says ()) h
    simp [link,input] at this
  · exact ⟨by simp [link],by simp [link],fun _ _ _ _ => rfl⟩

/-- What `dropped` assumes, for the section that nothing uses. -/
example : ¬(link 2).kept (false,1) :=
  dropped (full 2) (changed := (· = true)) (held := (· = (false,0))) (saved := (· = (true,0)))
    (fun _ _ h => .inl h) (fun p s moved _ edge => by
      obtain ⟨f,_⟩ := p; obtain rfl : f = true := moved
      rcases edge with ⟨_,h⟩ | ⟨_,_,h,_⟩ <;> exact h.elim)
    (fun p s _ _ edge => by
      rcases edge with ⟨_,h⟩ | ⟨_,_,_,m⟩
      · obtain ⟨f,_⟩ := p; cases f <;> exact h.elim
      · cases m; rfl) _ (by simp) (by simp) (by simp)

end Example

end ChangedNames

#print axioms ChangedNames.right
#print axioms ChangedNames.dropped
