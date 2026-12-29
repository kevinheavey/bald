import DriverOriginPair
import DriverNumberedOriginsBatch
import DriverClashOffersRows
import DriverBoundPairRead

/-! For repeated bytes a single strong row supplies both offers. Construct
the file slice in raw order so the numbering scan cannot silently reuse
the first stamped file at the second position. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverOriginPair
open DriverBindTables (Object walk walkFile)
open DriverProductionCarry (Kept across)
open DriverProductionRoot.Groups (InputsOf)
open DriverBindOrigins DriverNumberedOrigins DriverProductionNames
open Relr.Elf.Objects (readInfoAs)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev World := Kept Sample.World

def objects (u v : Object Sample.World) : Slice (Object Sample.World) :=
  Slice.from [u,v] (by simp; scalar_tac)

variable {ρ δ K G : Type} [bald_input_rank.Foreign ρ] [bald_resolve_shards.Foreign δ]
  {c : DriverReadRanks.Context Sample.World World} {disk : CoreLink.Files}
  {p q : String} {xs : InputsOf ρ} {strip : Bool} {a : ByteArray}
  {u v : Object Sample.World} {keys : bald_input_name.NameHashKeys}
  {settings : LinkReference.Command.State → BaldStage.Settings}
  {i : BaldStage.Inner} {tail : LinkRoutes.Calls (i.types World)}
  {keyOf : KeyFn K} {source : Nat → bald_resolve_shards.FileRows (σ := δ) K}
  {extra : List ReadAt} {order : Order} {alloc : Nat → Option (List G)}

/-- No equal-path premise. Both file identities survive conversion to
the walk translation, independently of equality of the symbol tables. -/
theorem walkIdentity {b} (made : Pair settings i tail c disk strip p q xs a b u v keys) :
    let files := (walk (objects u v)).files.val
    files = [walkFile u,walkFile v] ∧
    files.map (fun f => f.origin.rank.val) = [1024,2048] ∧
    ((walkFile u).name = (walkFile v).name ↔ p = q) := by
  obtain ⟨_,_,x⟩ := made.left.origin
  obtain ⟨_,_,y⟩ := made.right.origin
  refine ⟨rfl,?_,(identities made.left made.right).1⟩
  change [u.file.origin.rank.val,v.file.origin.rank.val] = _
  rw [x,y]
  rfl

theorem numbered (made : Pair settings i tail c disk strip p q xs a a u v keys)
    {info} {j : Nat} {sym : Relr.Elf.Objects.Symbol}
    (read : readInfoAs 8 1 a = .ok info) (row : info.symbols[j]? = some sym)
    (global : sym.binding = 1) (pos : 0 < sym.sect) (low : sym.sect < 0xff00)
    (home : ∃ h, info.sections[sym.sect]? = some h)
    (occ : DriverBindNumbering.Occurrences) (estimates : Std.Array Std.Usize 16#usize)
    (ahead : Nat → Bool) (enabled exclude : Bool)
    (storage : bald_resolve_walk.region.Names (σ := World))
    (pass : DriverProductionNames.check keys [u,v] extra = true)
    (aligned : Aligned occ [u,v] (decoded (raw p q a a u v)) (walk (objects u v))
      (region storage ((lookOf keys).route sym.name) exclude 0#u32) keyOf source)
    (ready : DriverNumberedOrigins.Ready ⟨c.storage,across BaldStage.Parsed.file (objects u v),occ,estimates,ahead⟩
      [u,v] (region storage ((lookOf keys).route sym.name) exclude 0#u32) order alloc) :
    Numbered ⟨c.storage,across BaldStage.Parsed.file (objects u v),occ,estimates,ahead⟩
      order alloc enabled [u,v] (decoded (raw p q a a u v)) (walk (objects u v))
      (region storage ((lookOf keys).route sym.name) exclude 0#u32) keys sym.name 0 j 1 j := by
  have batch := made.ordered.batch
  have offer (n : Nat) (lt : n < [p,q].length) (src : disk.read [p,q][n] = some a) :
      Offer [u,v] (decoded (raw p q a a u v)) (walk (objects u v)) sym.name n j :=
    ((DriverClashOffers.atRow made.laws made.domain batch (us := objects u v) rfl
      lt src read row global pos low home).1 sym.name).mpr rfl
  exact batch_twice batch made.small made.laws.layouts made.hash
    (across BaldStage.Parsed.file (objects u v)) rfl occ estimates ahead enabled exclude
    (walk (objects u v)) storage pass aligned ready
    (offer 0 (by simp) made.readA) (offer 1 (by simp) made.readB) (by simp)

/-- On the repeated provider in the disk scope no symbol, section,
spelling or survival premise remains at either occurrence. -/
theorem provider (made : Pair settings i tail c disk strip p q xs LinkShared.second LinkShared.second u v keys)
    (occ : DriverBindNumbering.Occurrences) (estimates : Std.Array Std.Usize 16#usize)
    (ahead : Nat → Bool) (enabled exclude : Bool)
    (storage : bald_resolve_walk.region.Names (σ := World))
    (pass : DriverProductionNames.check keys [u,v] extra = true)
    (aligned : Aligned occ [u,v] (decoded (raw p q LinkShared.second LinkShared.second u v)) (walk (objects u v))
      (region storage ((lookOf keys).route [102]) exclude 0#u32) keyOf source)
    (ready : DriverNumberedOrigins.Ready ⟨c.storage,across BaldStage.Parsed.file (objects u v),occ,estimates,ahead⟩
      [u,v] (region storage ((lookOf keys).route [102]) exclude 0#u32) order alloc) :
    Numbered ⟨c.storage,across BaldStage.Parsed.file (objects u v),occ,estimates,ahead⟩
      order alloc enabled [u,v] (decoded (raw p q LinkShared.second LinkShared.second u v)) (walk (objects u v))
      (region storage ((lookOf keys).route [102]) exclude 0#u32) keys [102] 0 1 1 1 := by
  obtain ⟨f,h⟩ := DriverBoundPair.callee
  have row : f.symbols[1]? = some DriverBoundPair.provider := by
    rw [← Array.getElem?_toList,h.symbols]; rfl
  obtain ⟨header,home,_⟩ := h.text
  exact numbered made h.read row (by decide) (by decide) (by decide) ⟨header,home⟩
    occ estimates ahead enabled exclude storage pass aligned ready

#print axioms provider
#print axioms walkIdentity
#print axioms numbered
end LinkReference.Equivalence.DriverOriginPair
