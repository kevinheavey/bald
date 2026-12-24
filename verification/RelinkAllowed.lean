/-! When Bald may patch the output of an earlier link instead of linking again.

The earlier link left a cache with its command, the output and every file that it read (`Cached`).
Stream 92 proves that the cache reads back as it was written. Bald compares it with the command
and the files of today. `Allowed` is what it knows when it tries a patch, and `Trust` what it takes
on trust: that times and hashes tell contents apart. Together they give `Stays`: the two links have
the same command and read the same bytes, apart from the inputs that the patch was given. -/
namespace RelinkAllowed

/-- The times that a cache keeps of an input. `stamp` mixes the inode with the time of the last
change. It is zero if the file could still change without moving its times. -/
structure Times where
  modified : Nat
  stamp : Nat
  deriving DecidableEq

/-- A file, or a directory that a script or a linker setting names. The bytes of a directory are its
list of names, and its size is a number that no file has. -/
structure Seen where
  size : Nat
  bytes : ByteArray
  times : Times

/-- An output, with the identity that a cache keeps of it. -/
structure Image where
  bytes : ByteArray
  inode : Nat
  device : Nat
  modified : Nat
  changed : Nat

/-- An argument: an input named on the command line, or anything else that decides the output,
such as an option, the linker itself, the directory or the mode of new files. -/
inductive Word (Path : Type) where
  | input (path : Path)
  | other (text : String)

/-- An argument without the name of an input. -/
def Word.unnamed {Path : Type} : Word Path → Option String
  | input _ => none
  | other text => some text

/-- One link: its command, its output and the files that it could read. -/
structure Link (Path : Type) where
  command : List (Word Path)
  file : Path → Option Seen
  output : Image

/-- How a cache identifies contents and commands. -/
structure Hashes (Path : Type) where
  contents : ByteArray → Nat
  command : List (Word Path) → Nat
  /-- Of a command without the names of its inputs. -/
  unnamed : List (Option String) → Nat
  /-- Of what `rest` leaves. -/
  units : List String → Nat
  image : ByteArray → Nat

/-- What a cache keeps of an input. -/
structure Note (Path : Type) where
  path : Path
  size : Nat
  hash : Nat
  times : Times

structure Cached (Path : Type) where
  command : Option Nat
  /-- Absent if the output depends on the names of inputs in a way that the command does not show. -/
  unnamed : Option Nat
  /-- Of the command without rustc's codegen units, which come and go as a crate is edited. -/
  units : Option Nat
  notes : List (Note Path)
  /-- Where the link looked for a file in vain. -/
  absent : List Path
  /-- A compiler plugin saw the inputs. -/
  plugin : Bool
  /-- The output: its size, identity and hash. -/
  size : Nat
  inode : Nat
  device : Nat
  modified : Nat
  changed : Nat
  /-- The times of the output are coarse, or it is all that the cache describes. -/
  sealed : Bool
  image : Option Nat

/-- The cache describes the link `old`. Stream 92 has to prove this of a cache that opens. -/
structure Describes {Path : Type} (hashes : Hashes Path) (rest : List (Word Path) → List String)
    (cached : Cached Path) (old : Link Path) : Prop where
  command : ∀ hash, cached.command = some hash → hash = hashes.command old.command
  unnamed : ∀ hash, cached.unnamed = some hash → hash = hashes.unnamed (old.command.map Word.unnamed)
  units : ∀ hash, cached.units = some hash → hash = hashes.units (rest old.command)
  notes : ∀ note ∈ cached.notes, ∃ seen, old.file note.path = some seen ∧ note.size = seen.size ∧
    note.hash = hashes.contents seen.bytes ∧ (note.times = seen.times ∨ note.times.stamp = 0)
  image : cached.size = old.output.bytes.size ∧ cached.inode = old.output.inode ∧
    cached.device = old.output.device ∧ cached.modified = old.output.modified ∧ cached.changed = old.output.changed
  digest : ∀ hash, cached.image = some hash → hash = hashes.image old.output.bytes

/-- The changes that a patch is made for. -/
structure Edit (Path : Type) where
  /-- Where each input of the old link is now. -/
  moved : Path → Path
  /-- The inputs, by their old paths, that are gone or whose new bytes the patch was given. -/
  changed : List Path

/-- What Bald decides from names, options and the first bytes of a file. -/
structure Rules (Path : Type) where
  /-- Not a `crtbegin` or `crtend`, whose names decide where their constructors go. -/
  plain : Path → Prop
  /-- The bytes are an object or an ordinary archive. A shared library can be known by its path, and
  a thin archive finds its members beside itself. -/
  object : ByteArray → Prop
  /-- A codegen unit by its name. -/
  unit : Path → Prop
  /-- This kind of patch can follow the options of the command. -/
  takes : List (Word Path) → Prop
  /-- What is left of a command without its codegen units, where neighbouring `.rlib`s have no order.
  Two that swapped places have no symbol in common (`RelinkOrder.reordered_known`). -/
  rest : List (Word Path) → List String

/-- The name of an input cannot reach the output. -/
structure Nameless {Path : Type} (rules : Rules Path) (now : Link Path) (old new : Path) : Prop where
  before : rules.plain old
  after : rules.plain new
  kind : ∃ seen, now.file new = some seen ∧ rules.object seen.bytes

/-- How Bald knows that a file still has the bytes of the note. -/
inductive Same {Path : Type} (hashes : Hashes Path) (note : Note Path) (seen : Seen) : Prop where
  | times (size : seen.size = note.size) (times : seen.times = note.times)
  | hash (size : seen.size = note.size) (hash : hashes.contents seen.bytes = note.hash)

/-- How Bald knows that the output is the one of the old link. `copied` says that the output was
gone and that a copy beside the cache took its place, `linked` that only a second name of the
output, which Bald made, moved the time of its last change. -/
structure Kept {Path : Type} (hashes : Hashes Path) (cached : Cached Path) (copied linked : Prop)
    (output : Image) : Prop where
  identity : copied ∨ (output.bytes.size = cached.size ∧ output.inode = cached.inode ∧
    output.device = cached.device ∧ output.modified = cached.modified ∧ (output.changed = cached.changed ∨ linked))
  digest : cached.sealed = true → cached.image = some (hashes.image output.bytes)

/-- What Bald knows whenever it tries a patch. -/
structure Allowed {Path : Type} (hashes : Hashes Path) (rules : Rules Path) (copied linked : Prop)
    (cached : Cached Path) (now : Link Path) (edit : Edit Path) : Prop where
  /-- The command is the same, or only names of inputs differ, or only codegen units. -/
  command : (cached.command = some (hashes.command now.command) ∧ edit.moved = id) ∨
    cached.unnamed = some (hashes.unnamed (now.command.map Word.unnamed)) ∨
    cached.units = some (hashes.units (rules.rest now.command))
  output : Kept hashes cached copied linked now.output
  inputs : ∀ note ∈ cached.notes, note.path ∉ edit.changed →
    ∃ seen, now.file (edit.moved note.path) = some seen ∧ Same hashes note seen
  absent : ∀ path ∈ cached.absent, now.file (edit.moved path) = none
  names : ∀ note ∈ cached.notes, edit.moved note.path ≠ note.path →
    Nameless rules now note.path (edit.moved note.path) ∨ rules.unit note.path ∧ rules.unit (edit.moved note.path)
  /-- A plugin may have used any byte of any input. -/
  plugin : cached.plugin = true → edit.changed = []
  /-- The options are ones that this kind of patch can follow. -/
  options : rules.takes now.command

/-- What Bald takes on trust. None of it can be proved from the program. -/
structure Trust {Path : Type} (hashes : Hashes Path) (rest : List (Word Path) → List String) (copied linked : Prop)
    (cached : Cached Path) (old now : Link Path) : Prop where
  /-- A write moves the times of a file, once they have settled. -/
  times : ∀ p q a b, old.file p = some a → now.file q = some b → a.size = b.size →
    a.times = b.times → a.times.stamp ≠ 0 → a.bytes = b.bytes
  /-- A stamp of zero stands for times that have not settled. No file shows it. -/
  settled : ∀ q b, now.file q = some b → b.times.stamp ≠ 0
  /-- Two files of these links with the same size and hash are equal. -/
  contents : ∀ p q a b, old.file p = some a → now.file q = some b → a.size = b.size →
    hashes.contents a.bytes = hashes.contents b.bytes → a.bytes = b.bytes
  command : hashes.command old.command = hashes.command now.command → old.command = now.command
  unnamed : hashes.unnamed (old.command.map Word.unnamed) = hashes.unnamed (now.command.map Word.unnamed) →
    old.command.map Word.unnamed = now.command.map Word.unnamed
  units : hashes.units (rest old.command) = hashes.units (rest now.command) → rest old.command = rest now.command
  /-- A write to the output moves its identity, or changes its hash where the times are too coarse
  to tell. A copy that took its place was checked. -/
  output : (cached.sealed = true → hashes.image now.output.bytes = hashes.image old.output.bytes) →
    (copied ∨ (now.output.bytes.size = old.output.bytes.size ∧ now.output.inode = old.output.inode ∧
    now.output.device = old.output.device ∧ now.output.modified = old.output.modified ∧
    (now.output.changed = old.output.changed ∨ linked))) → now.output.bytes = old.output.bytes

/-- The link that a patch has to reproduce differs from the old one only in the edit. -/
structure Stays {Path : Type} (rest : List (Word Path) → List String) (cached : Cached Path)
    (old now : Link Path) (edit : Edit Path) : Prop where
  command : old.command = now.command ∨ old.command.map Word.unnamed = now.command.map Word.unnamed ∨
    rest old.command = rest now.command
  output : now.output.bytes = old.output.bytes
  inputs : ∀ note ∈ cached.notes, note.path ∉ edit.changed →
    ∃ a b, old.file note.path = some a ∧ now.file (edit.moved note.path) = some b ∧ b.bytes = a.bytes
  absent : ∀ path ∈ cached.absent, now.file (edit.moved path) = none

/-- An input that Bald takes for unchanged has the bytes that the old link read. -/
theorem input_same {Path : Type} {hashes : Hashes Path} {rest : List (Word Path) → List String}
    {cached : Cached Path} {copied linked : Prop} {old now : Link Path} (describes : Describes hashes rest cached old)
    (trust : Trust hashes rest copied linked cached old now)
    {note : Note Path} (mem : note ∈ cached.notes) {q : Path} {b : Seen} (found : now.file q = some b)
    (same : Same hashes note b) : ∃ a, old.file note.path = some a ∧ b.bytes = a.bytes := by
  obtain ⟨a,read,size,hash,times⟩ := describes.notes note mem
  refine ⟨a,read,?_⟩
  cases same with
  | times count moment =>
    have settled := trust.settled q b found
    rcases times with same | zero
    · exact (trust.times _ _ a b read found (by omega) (by rw [← same,moment])
        (by rw [← same,← moment]; exact settled)).symm
    · exact absurd (moment ▸ zero) settled
  | hash count equal =>
    exact (trust.contents _ _ a b read found (by omega) (by rw [← hash,equal])).symm

/-- Whenever Bald tries a patch, nothing but the edit differs from the link that left the output. -/
theorem stays {Path : Type} {hashes : Hashes Path} {rules : Rules Path} {copied linked : Prop}
    {cached : Cached Path} {old now : Link Path} {edit : Edit Path} (describes : Describes hashes rules.rest cached old)
    (trust : Trust hashes rules.rest copied linked cached old now)
    (allowed : Allowed hashes rules copied linked cached now edit) : Stays rules.rest cached old now edit where
  command := by
    rcases allowed.command with ⟨same,_⟩ | same | same
    · exact .inl (trust.command (describes.command _ same).symm)
    · exact .inr (.inl (trust.unnamed (describes.unnamed _ same).symm))
    · exact .inr (.inr (trust.units (describes.units _ same).symm))
  output := by
    obtain ⟨size,inode,device,modified,changed⟩ := describes.image
    refine trust.output (fun sealed => describes.digest _ (allowed.output.digest sealed)) ?_
    rw [← size,← inode,← device,← modified,← changed]
    exact allowed.output.identity
  inputs note mem same := by
    obtain ⟨b,found,known⟩ := allowed.inputs note mem same
    obtain ⟨a,read,equal⟩ := input_same describes trust mem found known
    exact ⟨a,b,read,found,equal⟩
  absent := allowed.absent

/-- An object that an earlier patch laid out again, as the file beside the cache keeps it. Everything
else is where the full link put it. -/
structure Placed (Path : Type) where
  name : String
  /-- The input that has it, by the path that the cache knows, and its name in an archive. -/
  file : Path
  member : Option String

/-- The names in that file are those by which the next link looks an object up. `stable` leaves out what
rustc changes in a path at each link. Bald keeps this in `Renames::follow`, which has tests but no proof. -/
structure Follows {Path : Type} (stable : Path → Option String → String) (placed : List (Placed Path)) : Prop where
  names : ∀ object ∈ placed, object.name = stable object.file object.member
  single : ∀ a ∈ placed, ∀ b ∈ placed, a.name = b.name → a = b

/-- What the lookup of an object finds is the record of that object. -/
theorem placed_found {Path : Type} {stable : Path → Option String → String} {placed : List (Placed Path)}
    (follows : Follows stable placed) {object found : Placed Path} (mem : object ∈ placed) (at_ : found ∈ placed)
    (same : found.name = stable object.file object.member) : found = object :=
  follows.single found at_ object mem (same.trans (follows.names object mem).symm)

/-- If it finds none, no patch has moved the object. An object under an old name would break this: the
next edit of it would go to where the full link had put it. -/
theorem placed_missing {Path : Type} {stable : Path → Option String → String} {placed : List (Placed Path)}
    (follows : Follows stable placed) {file : Path} {member : Option String}
    (none : ∀ found ∈ placed, found.name ≠ stable file member) :
    ∀ object ∈ placed, ¬(object.file = file ∧ object.member = member) := by
  rintro object mem ⟨rfl,rfl⟩
  exact none object mem (follows.names object mem)

end RelinkAllowed

#print axioms RelinkAllowed.stays
#print axioms RelinkAllowed.placed_found
#print axioms RelinkAllowed.placed_missing
