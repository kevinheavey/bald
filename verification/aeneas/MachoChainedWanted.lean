import SharedTypes
import MachoStore
import MachoLinkBaldChained

/-! What Bald's caller sees to when it asks for chained fixups, and what dyld then has to find. bald-macho-chained owes the second for the first. -/
open Aeneas Aeneas.Std
open MachoLink (Origin Pointer View)
open MachoLink.Tables (Holds)
open MachoOctets (octets)
open MachoStore (whole)
open SharedTypes.bald_macho_chain_encoding (Fixup Import SegmentSpan)
namespace MachoChainedWanted

/-- A segment has the place that a fixup is for. -/
def Within (s : SegmentSpan) (f : Fixup) : Prop := s.offset.val ≤ f.offset.val ∧ f.offset.val < s.offset.val+s.size.val

/-- A fixup's position in the file. -/
def place (s : SegmentSpan) (f : Fixup) : Nat := f.offset.val-s.offset.val+s.file_offset.val

/-- The places of fixups in different segments don't overlap. -/
def Separate (segs : List SegmentSpan) (fixups : List Fixup) : Prop := ∀ (i j : Nat) s t f g, segs[i]? = some s → segs[j]? = some t → i ≠ j → f ∈ fixups → g ∈ fixups →
  Within s f → Within t g → place s f+8 ≤ place t g ∨ place t g+8 ≤ place s f

def textOf (v : List Std.U8) : String := MachoLink.Image.letters (octets v)

/-- Where dyld looks for a name. -/
def originOf (library : Std.I64) : Origin := match MachoLink.Image.origin library.val with
  | .ok o => o
  | .error _ => .self

/-- An import that the table can describe. -/
structure Good (i : Import) : Prop where
  clean : 0#u8 ∉ i.name.val
  known : ∃ o, MachoLink.Image.origin i.lib_ordinal.val = .ok o

/-- How a pointer is signed. -/
def signOf (a : Option SharedTypes.bald_macho_chain_encoding.Auth) : Option MachoLink.Auth := a.map fun a => ⟨a.key.val%4,a.diversity.val,a.addr_div⟩

/-- The pointer that a fixup asks for, in an image at `base`. -/
def aimed (base : Nat) (imports : List Import) (f : Fixup) : Pointer := match f.kind with
  | .Rebase t => { address := base+f.offset.val, word := .rebase ((t.val+base)%2^64%2^56), high := (t.val+base)%2^64/2^56, auth := signOf f.auth }
  | .Bind i d => { address := base+f.offset.val, auth := signOf f.auth, word := match imports[i.val]? with
      | some i => .bind (originOf i.lib_ordinal) (textOf i.name.val) d.val i.weak
      | none => default }

/-- What the caller sees to: only arm64e has signed pointers, and segments don't share places in the file. -/
structure Sound (segs : List SegmentSpan) (fixups : List Fixup) (imports : List Import) (arm : Bool) : Prop where
  alone : arm = false → ∀ f ∈ fixups, f.auth = none
  apart_ : Separate segs fixups
  good : ∀ i ∈ imports, Good i
  few : segs.length ≤ 2^13

/-- The segments of the finished file are those that Bald chains, and its bytes for the pointers stay. `start` is where the part begins that Bald changes here. -/
structure Placed (v : View) (b : ByteArray) (image : Slice Std.U8) (segs : List SegmentSpan) (fixups : List Fixup) (start : Nat) : Prop where
  count : v.segments.toList.length = segs.length
  each : ∀ (i : Nat) s g, segs[i]? = some s → v.segments.toList[i]? = some g → ∀ f ∈ fixups, Within s f →
    g.region.address = v.base+s.offset.val ∧ g.region.offset = start+s.file_offset.val ∧ s.size.val ≤ g.region.size ∧
      f.offset.val-s.offset.val+8 ≤ min g.region.size g.region.stored
  kept : ∀ s ∈ segs, ∀ f ∈ fixups, Within s f → ∀ l : List UInt8, l.length = 8 → Holds (whole image) (place s f) l → Holds b (start+place s f) l

/-- **dyld finds each pointer that Bald was asked for, once, and no other.** `image` has the chains, and `out` is the table for the file. Older formats have
addresses instead of distances, and need the `base` for that. -/
def Reads (image : Slice Std.U8) (segs : List SegmentSpan) (fixups : List Fixup) (imports : List Import) (page : Nat) (arm : Bool) (base : Option Std.U64) (out : List Std.U8) : Prop :=
  Sound segs fixups imports arm → ∀ (v : View) (b : ByteArray) (t : MachoLink.Table) (start : Nat), arm = decide (v.arch = .arm64e) → page = v.arch.page → v.base < 2^55 →
    (∀ c, base = some c → c.val = v.base) → Holds b t.offset (octets out) → out.length ≤ t.size → t.offset+t.size ≤ b.size → Placed v b image segs fixups start →
      ∃ ps, MachoLink.Image.chains b v t = .ok ps ∧ ps.toList.Perm (fixups.map (aimed v.base imports))

end MachoChainedWanted
