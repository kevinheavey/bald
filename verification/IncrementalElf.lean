import RelinkAllowed
import ReplacedLink
import ChangedNames

/-! Successful incremental ELF links. A revision records the full link **at the chosen layout**
separately from the bytes actually published. Only a full fallback supplies their equality.
The wire reader here is the projection needed from CacheStage.written_opens (stream 92).
Connecting the persisted Rust record to these notes and to the retained layout remains a premise. -/
namespace IncrementalElf
open RelinkAllowed
open PatchedLink (Piece Mends stamped)
open ReplacedLink (Layout Placed)

def bytes (b : ByteArray) : PatchedLink.Image UInt8 := fun i => b.data.toList[i]?

theorem bytes_injective {a b : ByteArray} (h : bytes a = bytes b) : a = b := by
  have same : a.data.toList = b.data.toList := List.ext_getElem? (congrFun h)
  cases a
  cases b
  simp_all

/-- Logical contents projected from the opened cache. The layout includes the old
contributions used to interpret the placement record. -/
structure Retained (F N : Type) where
  notes : Cached String
  layout : Layout N UInt8
  record : ChangedNames.Patched F N

structure Model (F N S : Type) where
  hashes : Hashes String
  rules : Rules String
  read : ByteArray → Option (Retained F N)
  command : ChangedNames.Command F N S
  quiet : ChangedNames.Part F → Prop

structure Revision (F N S : Type) where
  link : Link String
  saved : ByteArray
  cache : Cached String
  layout : Layout N UInt8
  fresh : ByteArray
  names : ChangedNames.Link F N S
  record : ChangedNames.Patched F N

variable {F N S : Type} {m : Model F N S} {a b : Revision F N S}

/-- Full-link inputs to the argument, independent of patch success. -/
structure Spec (m : Model F N S) (b : Revision F N S) : Prop where
  written : bytes b.fresh = b.layout.written.image
  names : ChangedNames.Full m.command b.names

/-- Required of the writer, including after a patch. In particular, a stale cache cannot
be silently substituted for the one the next step opens. -/
structure Saved (m : Model F N S) (b : Revision F N S) : Prop where
  opens : m.read b.saved = some ⟨b.cache,b.layout,b.record⟩
  notes : Describes m.hashes m.rules.rest b.cache b.link

structure Ready (m : Model F N S) (b : Revision F N S) : Prop extends Spec m b, Saved m b where
  exactFile : b.link.output.bytes = b.fresh
  placed : ReplacedLink.Sound b.layout
  sound : ChangedNames.Sound b.names b.record

/-- Stream 93 or 94. The last equality accounts for the actual build ID write. -/
inductive Writes (old new : Layout N UInt8) (before result : ByteArray) : Prop
  | inplace {pairs : List (Piece UInt8 × Piece UInt8)} {after}
      (keeps : PatchedLink.Keeps old.written new.written pairs)
      (placed : ReplacedLink.Sound new)
      (mends : ∀ x ∈ pairs, Mends new.fill (bytes before) after x.1 x.2)
      (outside : ∀ j, (∀ p ∈ new.written.pieces, ¬p.Has j) →
        (∀ s ∈ new.stamp, ¬(s.start ≤ j ∧ j < s.stop)) → after j = bytes before j)
      (finish : bytes result = stamped new.zero new.stamp after)
  | move {kept gone fresh : List (Placed N UInt8)} {after}
      (moves : ReplacedLink.Moves old new kept gone fresh)
      (free : ReplacedLink.Free new kept fresh)
      (follows : ReplacedLink.Follows old new kept)
      (did : ReplacedLink.Did new gone fresh (bytes before) after)
      (finish : bytes result = stamped new.zero new.stamp after)

theorem Writes.exact {old new : Layout N UInt8} {before result : ByteArray}
    (did : Writes old new before result) (placed : ReplacedLink.Sound old)
    (start : bytes before = old.written.image) :
    ReplacedLink.Sound new ∧ bytes result = new.written.image := by
  cases did with
  | inplace keeps sound mends outside finish =>
    exact ⟨sound,finish.trans (PatchedLink.patched keeps placed.image start mends outside)⟩
  | move moves free follows writes finish =>
    obtain ⟨sound,h⟩ := ReplacedLink.replaced moves placed free follows start writes
    exact ⟨sound,finish.trans h⟩

inductive Mode where
  | patch
  | fallback

/-- The candidate sees today's inputs but the old output (possibly a retained copy).
The two implications are the remaining Rust obligations about planning and execution.
They do not assume equality of the patched and full files. -/
inductive Step (m : Model F N S) (a b : Revision F N S) : Mode → Prop
  | fallback (linked : b.link.output.bytes = b.fresh) (placed : ReplacedLink.Sound b.layout)
      (sound : ChangedNames.Sound b.names b.record) : Step m a b .fallback
  | patch {seen : Image} {retained : Retained F N} {edit : Edit String} {copied linked : Prop}
      (opened : m.read a.saved = some retained)
      (trust : Trust m.hashes m.rules.rest copied linked retained.notes a.link { b.link with output := seen })
      (allowed : Allowed m.hashes m.rules copied linked retained.notes { b.link with output := seen } edit)
      (coverage : Stays m.rules.rest retained.notes a.link { b.link with output := seen } edit →
        ChangedNames.Checked m.command m.quiet a.names b.names retained.record b.record)
      (plan : ChangedNames.Right m.quiet retained.record.has b.names b.record →
        Writes retained.layout b.layout seen.bytes b.link.output.bytes) : Step m a b .patch

theorem advance {mode : Mode} (old : mode = .patch → Ready m a) (spec : Spec m b) (saved : Saved m b) (step : Step m a b mode) :
    Ready m b := by
  cases step with
  | fallback linked placed sound => exact ⟨spec,saved,linked,placed,sound⟩
  | @patch seen retained edit copied linked opened trust allowed coverage plan =>
    have old := old rfl
    obtain rfl := Option.some.inj (opened.symm.trans old.opens)
    have same := stays old.notes trust allowed
    obtain ⟨right,sound⟩ := ChangedNames.right old.names spec.names old.sound (coverage same)
    have start : seen.bytes = a.fresh := same.output.trans old.exactFile
    obtain ⟨placed,file⟩ := (plan right).exact old.placed ((congrArg bytes start).trans old.written)
    exact ⟨spec,saved,bytes_injective (file.trans spec.written.symm),placed,sound⟩

/-- Only successful publications are counted. A failed attempt can precede a full
fallback without proving any of the patch obligations. No crash atomicity is assumed or proved. -/
inductive History (m : Model F N S) : Revision F N S → List (Revision F N S) → List Mode → Prop
  | nil (a : Revision F N S) : History m a [] []
  | cons {a b : Revision F N S} {rest mode modes} :
      Spec m b → Saved m b → Step m a b mode → History m b rest modes → History m a (b :: rest) (mode :: modes)

/-- Only an initial patch needs a valid prior publication. -/
theorem History.ready {rest modes} (run : History m a rest modes)
    (start : modes.head? = some .patch → Ready m a) :
    ∀ b ∈ rest, Ready m b := by
  induction run with
  | nil => simp
  | cons spec saved step _ ih =>
    have next := advance (fun h => start (congrArg some h)) spec saved step
    exact List.forall_mem_cons.mpr ⟨next,ih (fun _ => next)⟩

#print axioms advance
#print axioms History.ready

end IncrementalElf
