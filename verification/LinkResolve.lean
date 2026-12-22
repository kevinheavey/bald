import Std
import LinkIndex
import LinkFirst

/-!
Ordinary ELF names, regular files followed by one indexed archive.
Keys and sections denote interned names and globally distinct section IDs.
See clanker-docs/link-resolve.md for the correspondence to Bald.
-/

namespace LinkResolve

structure Defn where
  key : Nat
  sectionId : Nat
  value : Nat
  /-- Preserve the ELF binding for publication. Only STB_WEAK loses to a strong row. -/
  binding : Nat
  size : Nat
  kind : Nat
  /-- Raw COMMON declarations carry a name and use value for alignment.
  After allocation the winner is an ordinary object at offset zero. -/
  common : Option (List Nat)
  deriving Repr, DecidableEq

def Defn.weak (d : Defn) : Bool := d.binding == 2

structure Ref where
  key : Nat
  weak : Bool
  deriving Repr, DecidableEq

structure Group where
  signature : Nat
  sections : List Nat
  deriving Repr, DecidableEq

/-- GNU compares a legacy section against a single-member COMDAT by
suffix, section type and the multiset of non-section symbols. -/
structure LinkOnceShape where
  signature : Nat
  kind : Nat
  symbols : List (List Nat × Nat × Nat)
  deriving Repr, DecidableEq

def LinkOnceShape.matches (x y : LinkOnceShape) :=
  x.signature == y.signature && x.kind == y.kind && !x.symbols.isEmpty &&
    x.symbols.isPerm y.symbols

structure LinkOnceEntry where
  name : Nat
  members : List Nat
  shape : LinkOnceShape
  deriving Repr, DecidableEq

structure LinkOnce where
  entries : List LinkOnceEntry := []
  singles : List LinkOnceShape := []
  deriving Repr, DecidableEq

structure Object where
  /-- COMDAT groups participate in signature-based selection. -/
  groups : List Group
  defs : List Defn
  /-- Command-line requirements and certificate obligations survive GC. -/
  required : List Ref
  /-- Input position distinguishes even files with identical declarations.
  Synthetic command-line definitions have no file slot. -/
  fileSlot : Option Nat
  /-- Non-default ELF visibility requests, including undefined references.
  They affect publication only after archive selection. -/
  visibility : List (List Nat × Nat)
  /-- Checked GNU property descriptors. A missing property has
  different semantics from an unselected archive member. -/
  properties : List (Nat × Nat)
  /-- Groups without GRP_COMDAT tie members together only for GC. -/
  ordinaryGroups : List Group
  /-- Undefined ELF declarations drive archive extraction. Only live
  relocation targets need a final address. -/
  undefined : List Ref
  linkonce : LinkOnce
  deriving Repr, DecidableEq

def Object.refs (o : Object) := o.required ++ o.undefined

def Object.sectionGroups (o : Object) := o.groups ++ o.ordinaryGroups

inductive ArchiveMode where
  /-- Demand order, with tentative definitions satisfying ordinary references. -/
  | lazy
  /-- LLD --fortran-common only upgrades from a later archive position. -/
  | fortran
  /-- GNU map order, including non-function upgrades on rescans. -/
  | gnu
  deriving Repr, DecidableEq

structure Input where
  regular : List Object
  archive : List Object
  mode : ArchiveMode
  deriving Repr, DecidableEq

/-! ## Demand and extraction

A weak reference alone does not pull an archive member. Either kind of
definition can answer a strong reference. A pull appends all the member's
references, and can also satisfy other pending requests.
-/

def provides (key : Nat) (o : Object) : Bool :=
  o.defs.any (fun d => d.key == key)

structure Demand where
  owner : Object
  ref : Ref
  upgrade : Bool
  deriving DecidableEq

def demands (mode : ArchiveMode) (live : List Object) : List Demand :=
  live.flatMap fun o =>
    let uses := o.refs.map fun r => Demand.mk o r false
    if mode == .lazy then uses else
      uses ++ o.defs.filterMap fun d =>
        if d.common.isSome then some ⟨o,⟨d.key,false⟩,true⟩ else none

/-- The default trace services the first pending reference and uses
archive order to break ties. With COMMON upgrades, scan the archive
map first so a member can override a tentative definition before
a later member is requested by name. -/
def probes (mode : ArchiveMode) (live pool : List Object) :=
  let ds := demands mode live
  if mode == .lazy then ds.flatMap fun d => pool.map (d, ·)
  else pool.flatMap fun o => ds.map (·, o)

def answers (d : Demand) (x : Defn) : Bool :=
  x.key == d.ref.key && (!d.upgrade || (!x.weak && x.common.isNone))

def availableLater (mode : ArchiveMode) (d : Demand) (o : Object) : Bool :=
  mode != .fortran || !d.upgrade ||
    decide (d.owner.fileSlot.getD 0 < o.fileSlot.getD 0)

def eligible (mode : ArchiveMode) (live : List Object) (p : Demand × Object) : Bool :=
  let (d,o) := p
  !d.ref.weak && !(live.any fun x => x.defs.any (answers d)) &&
    availableLater mode d o &&
    o.defs.any (fun x => answers d x && (!d.upgrade || mode != .gnu || x.kind != 2))

/-- Keep the product of archive members and reference sites out of the
executable. The proof compares this nested search to that product. -/
def choose (mode : ArchiveMode) (live pool : List Object) :=
  let ds := demands mode live
  let test := eligible mode live
  if mode == .lazy then ds.findSome? fun d =>
    (pool.find? fun o => test (d,o)).map (d, ·)
  else pool.findSome? fun o =>
    (ds.find? fun d => test (d,o)).map (·, o)

def next (mode : ArchiveMode) (live pool : List Object) : Option Object :=
  (choose mode live pool).map Prod.snd

def drain (mode : ArchiveMode) : Nat → List Object → List Object → List Object
  | 0, live, _ => live
  | n + 1, live, pool =>
    match next mode live pool with
    | none => live
    | some o => drain mode n (live ++ [o]) (pool.erase o)

def select (i : Input) : List Object :=
  drain i.mode i.archive.length i.regular i.archive

/-! ## Whole-group elimination after extraction -/

def losers : List Nat → List Group → List Nat
  | _, [] => []
  | seen, g :: rest =>
    if g.signature ∈ seen then g.sections ++ losers seen rest
    else losers (g.signature :: seen) rest

private def maskedRows (seen : Std.HashSet Nat) (acc : List Nat) : List Group → List Nat
  | [] => acc.reverse
  | g :: gs =>
    if g.signature ∈ seen then maskedRows seen (g.sections.reverse ++ acc) gs
    else maskedRows (seen.insert g.signature) acc gs

private theorem maskedRows_eq (gs : List Group) (acc keys : List Nat) (seen : Std.HashSet Nat)
    (same : ∀ k, k ∈ seen ↔ k ∈ keys) :
    maskedRows seen acc gs = acc.reverse ++ losers keys gs := by
  induction gs generalizing acc keys seen with
  | nil => simp [maskedRows,losers]
  | cons g gs ih =>
    rw [maskedRows,losers]
    by_cases hit : g.signature ∈ keys
    · rw [ite_eq_left ((same _).mpr hit),ite_eq_left hit,ih _ _ _ same]
      simp
    · rw [ite_eq_right (mt (same _).mp hit),ite_eq_right hit]
      apply ih
      intro k
      simp [same]
      exact or_congr eq_comm Iff.rfl

def indexedLosers (seen : List Nat) (gs : List Group) :=
  maskedRows (Std.HashSet.ofList seen) [] gs

/-- Preserve every masked section ID and the order in which the
file and group walks encounter it, including repeated IDs. -/
@[csimp] theorem losers_indexed : losers = indexedLosers := by
  funext seen gs
  exact (maskedRows_eq gs [] seen _ (by simp)).symm

/-- A losing copy cannot claim another key. Compare the first legacy
section of this name with the first group signed by the suffix. In
particular a second, better matching group cannot replace its winner. -/
def LinkOnceEntry.related (x : LinkOnceEntry) (first : Option LinkOnceEntry) (owner : Option Object) :=
  first == some x && owner.any fun o =>
    (o.groups.find? fun g => g.signature == x.shape.signature).any (fun g => g.sections.length == 1) &&
      (o.linkonce.singles.find? fun y => y.signature == x.shape.signature).any (x.shape.matches ·)

def LinkOnceEntry.shared (os : List Object) (x : LinkOnceEntry) : Bool :=
  let sections := os.flatMap (fun o => o.linkonce.entries)
  x.related (sections.find? fun y => y.name == x.name)
    (os.find? fun o => o.groups.any fun g => g.signature == x.shape.signature)

/-- Keep the physical SHT_GROUP rows separate from the deduplication
keys. A companion read-only table can be discarded with a legacy
function without forming a group for garbage collection. -/
def LinkOnceEntry.keys (x : LinkOnceEntry) (extra : Bool) : List Group :=
  let full : Group := ⟨x.name,x.members⟩
  if extra then [full,⟨x.shape.signature,x.members⟩] else [full]

def LinkOnceEntry.claims (os : List Object) (x : LinkOnceEntry) := x.keys (x.shared os)

def competing (os : List Object) :=
  os.flatMap fun o => o.groups ++ o.linkonce.entries.flatMap (LinkOnceEntry.claims os)

/-- Build both lookup tables once for the selected files. Jobs with
only physical groups do not need either table. -/
private def indexedCompeting (os : List Object) :=
  let entries := os.flatMap (fun o => o.linkonce.entries)
  if entries.isEmpty then os.flatMap Object.groups else
  let names := LinkFirst.build LinkOnceEntry.name entries
  let owners := LinkFirst.owners Object.groups Group.signature os
  os.flatMap fun o => o.groups ++ o.linkonce.entries.flatMap fun x =>
    x.keys (x.related (names.find x.name) (owners.find x.shape.signature))

@[csimp] theorem competing_indexed : competing = indexedCompeting := by
  funext os
  unfold competing indexedCompeting
  dsimp only
  split
  · rename_i missing
    simp only [List.isEmpty_iff,List.flatMap_eq_nil_iff] at missing
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro o m
    simp [missing o m]
  · simp only [LinkFirst.exact,LinkFirst.owners_exact]
    rfl

def discarded (i : Input) : List Nat :=
  losers [] (competing (select i))

def unmasked (i : Input) : List Defn :=
  let mask := discarded i
  ((select i).flatMap Object.defs).filter fun d => !(mask.contains d.sectionId)

/-- Tentative definitions provide a name during lazy extraction.
After group selection, merge requests for each name unless a strong
definition supersedes them. A weak definition loses to allocated storage. -/
structure Common where
  key : Nat
  name : List Nat
  size : Nat
  alignment : Nat
  /-- An ordinary request needs storage addressable by the small code model. -/
  large : Bool
  deriving Repr, DecidableEq

def Common.defn (c : Common) : Defn :=
  ⟨c.key, LinkIndex.inputCommon + LinkIndex.stride * c.key, 0, 1, c.size, 1, none⟩

def ordinaryDefs (ds : List Defn) := ds.filter fun d => d.common.isNone

def requests (ds : List Defn) (k : Nat) :=
  ds.filter fun d => d.common.isSome && d.key == k

def aggregate (ds : List Defn) (k : Nat) (name : List Nat) : Common :=
  let rs := requests ds k
  ⟨k,name,(rs.map Defn.size).foldl max 0,(rs.map Defn.value).foldl max 0,
    rs.all fun d => d.sectionId % LinkIndex.stride == LinkIndex.inputLargeCommon⟩

def allocations (ds : List Defn) :=
  let names := (ds.filterMap fun d => d.common.map (d.key, ·)).eraseDups
  let needed := names.filter fun (k,_) => !(ordinaryDefs ds).any fun d => !d.weak && d.key == k
  needed.map fun (k,name) => aggregate ds k name

def normalizeDefs (ds : List Defn) := ordinaryDefs ds ++ (allocations ds).map Common.defn

def surviving (i : Input) := normalizeDefs (unmasked i)

def candidates (i : Input) (k : Nat) : List Defn :=
  (surviving i).filter fun d => d.key == k

/-! ## Ordinary default-visible definitions in effective load order

The previous winner survives a duplicate strong definition even though
the collision makes this strict link invalid. Weak ties keep the first.
-/

structure Binding where
  winner : Option Defn
  collision : Bool
  deriving Repr, DecidableEq

def bind (s : Binding) (d : Defn) : Binding :=
  match s.winner with
  | none => ⟨some d, s.collision⟩
  | some old =>
    if d.weak then s
    else if old.weak then ⟨some d, s.collision⟩
    else ⟨some old, true⟩

def resolve (ds : List Defn) : Binding :=
  ds.foldl bind ⟨none, false⟩

def lookup (i : Input) (k : Nat) : Option Defn :=
  (resolve (candidates i k)).winner

def address (i : Input) (k : Nat) : Nat :=
  ((lookup i k).map Defn.value).getD 0

/-- Even if its use is collected, a strong declaration in a selected
object prevents a live weak reference to the same name from using zero. -/
def weakOnly (i : Input) (k : Nat) :=
  !((select i).flatMap Object.refs).contains ⟨k,false⟩

def valid (i : Input) : Bool :=
  (surviving i).all (fun d => !(resolve (candidates i d.key)).collision) &&
    ((select i).flatMap Object.required).all (fun r => r.weak || (lookup i r.key).isSome)

end LinkResolve
