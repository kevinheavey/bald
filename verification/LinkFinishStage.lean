import LinkFinish
import LinkEditSelect
import LinkEditArchive
import LinkEditNames
import LinkFinishMap
import LinkMovedNames
import LinkMovedRows

/-! The two ends of the finishing stage: the edits of the inputs before a
link, and the finished file after it. Both are functions of the files. -/
namespace LinkFinish
open LinkObjects Relr.Elf LinkEdit

/-! ## Before the link -/

/-- What a static link has to remember about the inputs that it read. -/
structure Inputs where
  /-- The first object decides the target of synthetic inputs. -/
  target : Option (Nat × Nat) := none
  /-- Marked inputs, by marker number. -/
  marked : Array (String × Object) := #[]
  /-- An object which only this stage failed to read. The linker normally
  reports the same problem first, with its own message. -/
  failure : Option String := none
  /-- Names of inputs that have no markers. -/
  names : Std.HashMap ByteArray String := {}
  /-- The length of the longest section name that looks like the one for the linker's own note. -/
  carriers : Nat := 0

abbrev Edit := StateT Inputs (Except String)

def isObject (b : ByteArray) : Bool :=
  b.size ≥ 52 && number b 0 4 == 0x464c457f && (Format.of b).number b 16 2 == 1

/-- True for the archives named by `--exclude-libs`. -/
def Options.excluded (o : Options) (archive : String) : Bool :=
  o.excludeLibs.contains "ALL" || o.excludeLibs.contains ((System.FilePath.mk archive).fileName.getD archive)

/-- The edits that every link of this object sees. -/
def Options.change (o : Options) (hide : Bool) (x : Object) : ResultOf Object := do
  let x := if o.wrap.isEmpty then x else (if o.wrapOwn then x.detach o.wrap else x).wrap o.wrap o.wrapOwn
  (if hide then x.hide else x).mergeFrames

/-- An unchanged object keeps its file. -/
def unchanged (old new : Object) : Bool :=
  old.symbols == new.symbols && old.sections.size == new.sections.size &&
    (List.range old.sections.size).all fun i =>
      (old.sections[i]?.map (·.data.size)) == (new.sections[i]?.map (·.data.size))

/-- What the check of an edited file says when it fails. -/
def blame (ok : Bool) (b new : ByteArray) : String :=
  if ok then "" else if LinkReference.Edited.movedSections b new then "the edit of an object changed a symbol" else
    "the edit of an object changed a section"

/-- The edited file. The claims about Bald need its sections to hold what they held before. -/
def Options.edited (o : Options) (marked : Bool) (b : ByteArray) (x : Object) : ResultOf (Option ByteArray) := do
  let new ← LinkEdit.encode x
  let ok := if o.wrap.isEmpty then LinkReference.Edited.moved b new else LinkReference.Edited.movedNames o.wrap o.wrapOwn marked b new
  need ok (blame ok b new)
  need (!o.wrap.isEmpty || LinkReference.Edited.keptRows b new) "the edit of an object changed a relocation"
  return some new

/-- Edit an input without markers: the linker records the placement itself,
or there is none, as in a relocatable link. -/
def Options.plain (o : Options) (name : String) (hide : Bool) (b : ByteArray) : ResultOf (Option ByteArray) := do
  if !isObject b then return none
  -- The linker reports unreadable objects itself, unless an option needs an edit.
  let x ← match LinkEdit.decode b with
    | .ok x => pure x
    | .error e =>
      if o.wrap.isEmpty && !hide then return none
      throw s!"{name}: {e}"
  let y ← o.change hide x
  if unchanged x y then return none
  o.edited false b y

/-- Edit a static input, then add the markers that recover its placement.
Nothing changes in an object without debug information or comments,
unless an option asks for it. -/
def Options.object (o : Options) (name : String) (hide : Bool) (b : ByteArray) : Edit (Option ByteArray) := do
  if o.relocatable || o.icf.isSome then
    let new ← o.plain name hide b
    modify fun s => {s with names := s.names.insertIfNew (new.getD b) name}
    return new
  if !isObject b then return none
  modify fun s => {s with target := s.target <|> some ((Format.of b).number b 18 2,(Format.of b).flags b)}
  match LinkEdit.decode b with
  | .error e =>
    modify fun s => {s with failure := s.failure <|> some s!"{name}: {e}"}
    return none
  | .ok x =>
    let longest := x.sections.foldl (fun n c => if hasPrefix c.name idCarrier then max n c.name.size else n) 0
    modify fun s => {s with carriers := max s.carriers longest}
    let y ← o.change hide x
    let all := o.map.isSome || o.emitRelocs
    if !all && !x.sections.any (carried false) then
      if unchanged x y then return none
      return ← o.edited false b y
    -- Debug sections still describe the names in the source.
    let id := (← get).marked.size
    modify fun s => {s with marked := s.marked.push (name,x)}
    return ← o.edited true b (mark id y all)

def Options.file (o : Options) (name : String) (b : ByteArray) : Edit ByteArray := do
  return (← o.object name false b).getD b

def Options.archive (o : Options) (name : String) (a : LinkReference.Archive) : Edit LinkReference.Archive :=
  LinkEdit.Archives.edit a fun member b => o.object s!"{name}({member})" (o.excluded name) b

/-- The synthetic object with the build ID note of a static link. -/
def Inputs.note (s : Inputs) (o : Options) : ResultOf (Option ByteArray) := do
  let some id := o.buildId | return none
  let some (machine,flags) := s.target | return none
  need (id.size % 4 == 0) "--build-id needs a multiple of four bytes for this output"
  let b ← LinkEdit.encode (idObject (carrierName s.carriers) machine flags id.size)
  need (machine != 62 || noteReads b id.size) "cannot read the build ID note back"
  return some b

/-! ## After the link -/

/-- The finishing stage of one link. -/
structure Stage where
  options : Options := {}
  /-- Find the placement of the inputs in the image. -/
  linked : Image → ResultOf (Linked × Array Symbol) := fun _ => throw "no placement"
  /-- The linker's own file is the output. -/
  idle : Bool := true

def Inputs.stage (s : Inputs) (o : Options) : Stage where
  options := o
  linked x := do
    if let some e := s.failure then throw e
    recover x s.marked
  idle := s.marked.isEmpty && !o.active

/-- An image as the linker laid it out, and the result of finishing it. -/
structure Outcome where
  own : ByteArray
  result : Option Result := none
  map : Option String := none

def Outcome.file (x : Outcome) : ByteArray := (x.result.map (·.file)).getD x.own

/-- `random` supplies the 16 bytes of a build ID in the `uuid` style. -/
def Stage.run (s : Stage) (random own : ByteArray) : ResultOf Outcome :=
  if s.idle then .ok ⟨own,none,none⟩ else do
    let x ← Image.read own
    let l ← s.linked x
    let r ← x.finish s.options random l
    return ⟨own,some r,s.options.map.map fun _ => linkMap x l.1⟩

/-! ## What the stage preserves -/

/-- The programs `own` and `new` are the same. The kernel and the dynamic
loader read what the program headers of `own` name, which lies below the
cut. There, only the place of the section headers and the value of
the build ID can differ. -/
def Extends (own new : ByteArray) : Prop :=
  new = own ∨ ∃ x, Image.read own = .ok x ∧ ∀ i < x.cut, ¬ directoryField (Format.of own) i →
    (∀ p n, x.identity = some (p,n) → i < p ∨ p+n ≤ i) → new.data[i]? = own.data[i]?

instance (f : Format) (i : Nat) : Decidable (directoryField f i) := by unfold directoryField; infer_instance

/-- Whether byte `i` belongs to the value of the build ID. -/
def within (id : Option (Nat × Nat)) (i : Nat) : Bool :=
  match id with
  | some (p,n) => decide (p ≤ i ∧ i < p+n)
  | none => false

/-- Decide `Extends` from the two files. -/
def extended (own new : ByteArray) : Bool :=
  decide (new.data = own.data) || match Image.read own with
    | .error _ => false
    | .ok x =>
      let id := x.identity
      (List.range x.cut).all fun i =>
        decide (directoryField (Format.of own) i) || within id i || decide (new.data[i]? = own.data[i]?)

theorem extended_sound {own new : ByteArray} (ok : extended own new = true) : Extends own new := by
  unfold extended at ok
  rcases (Bool.or_eq_true _ _).mp ok with same | ok
  · exact .inl (congrArg ByteArray.mk (of_decide_eq_true same))
  · split at ok
    · cases ok
    · next x read =>
      refine .inr ⟨x,read,fun i here other apart => ?_⟩
      have each := List.all_eq_true.mp ok i (List.mem_range.mpr here)
      simp only [Bool.or_eq_true,decide_eq_true_eq] at each
      rcases each with (field | inside) | same
      · exact absurd field other
      · unfold within at inside
        split at inside
        · next p n found =>
          have away := apart p n found
          simp only [decide_eq_true_eq] at inside
          omega
        · cases inside
      · exact same

theorem read_file {b : ByteArray} {y : Image} (ok : Image.read b = .ok y) : y.file = b := by
  unfold Image.read at ok
  repeat
    first
    | (obtain ⟨_,_,ok⟩ := bind_read ok)
    | (simp only [pure,Except.pure,Except.ok.injEq] at ok; subst ok; rfl)

theorem finish_identity {x : Image} {o : Options} {random : ByteArray} {l : Linked × Array Symbol}
    {r : Result} (ok : x.finish o random l = .ok r) : ∀ v, r.identity = some v → x.identity = some v := by
  unfold Image.finish at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨b,_,ok⟩ := bind_read ok
  unfold Image.sealWith at ok
  intro v
  split at ok
  · simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst r
    intro h; cases h
  · split at ok
    · next found =>
      obtain ⟨_,_,ok⟩ := bind_read ok
      simp only [pure,Except.pure,Except.ok.injEq] at ok
      subst r
      intro h
      rw [found]
      exact h
    · cases ok

theorem Stage.run_extends {s : Stage} {random own : ByteArray} {o : Outcome}
    (ok : s.run random own = .ok o) : Extends own o.file := by
  unfold Stage.run at ok
  split at ok
  · cases ok
    exact .inl rfl
  · obtain ⟨x,read,ok⟩ := bind_read ok
    obtain ⟨l,_,ok⟩ := bind_read ok
    obtain ⟨r,done,ok⟩ := bind_read ok
    simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst o
    refine .inr ⟨x,read,fun i here other apart => ?_⟩
    have other : ¬ directoryField x.format i := by unfold Image.format; rwa [read_file read]
    have same := (finish_loaded done).2 i here other fun p n h => apart p n (finish_identity done _ h)
    rw [read_file read] at same
    exact same

/-! ## Checking a finished file -/

/-- The bytes of a `uuid` build ID in the file to check. -/
def identityOf (b : ByteArray) : Option ByteArray :=
  match Image.read b with
  | .error _ => none
  | .ok x => (x.rows.find? (·.name == ascii idName)).map fun r => b.extract (r.start+16) (r.start+32)

/-- A finished file to check: the image for the linker's own audit, then the
comparison of the metadata. Layout errors come first, as they say more. -/
structure Opened where
  image : ByteArray
  metadata : Bool

def Outcome.open (r : Outcome) (candidate : ByteArray) : Opened :=
  match r.result with
  | none => ⟨candidate,true⟩
  | some x => ⟨x.reopen r.own candidate,x.sameMetadata candidate⟩

end LinkFinish
