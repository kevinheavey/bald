import DriverPollFreshEntry
import LinkBytes

/-! Unix load at a path already resolved in the caller's namespace.
The path names the file passed to open. Each OS operation can fail
independently. Dereferencing and retaining one mapping preserve its
immutable slice and address on normal paths. -/
open Aeneas Aeneas.Std
namespace LinkReference.Equivalence.DriverCacheLoad
abbrev Header := bald_input_cache_writer.bald_input_cache_format.CacheHeader
abbrev Record (σ : Type) [bald_input_cache_store.Foreign σ] :=
  bald_input_cache_store.bald_input_cache_format.Loaded (σ := σ)
abbrev Identity := bald_input_cache_store.bald_input_name.MetadataIdentity

structure OS where
  Storage : Type
  File : Type
  Mapping : Type
  Metadata : Type
  Error : Type
  openFile : String → Except Error File
  mmap : File → Except Error Mapping
  metadata : File → Except Error Metadata
  identity : Metadata → Identity
  view : Mapping → Slice Std.U8
  address : Mapping → Std.Usize

/-- The cut after header acceptance. Arbitrary rejection or remaining
fields from the suffix. The record is a template, with entries, file,
base and the directly forwarded header fields overwritten by the MIR
projection. No post-header check is assumed to pass. -/
abbrev Suffix (io : OS) (σ : Type) [bald_input_cache_store.Foreign σ] :=
  io.Storage → io.Mapping → Slice Std.U8 → Header → Option (Record σ)

/-- Only successful mappings of this handle need to match the disk
snapshot. An unreadable path may still open before the map fails. -/
def Stable (io : OS) (fs : CoreLink.Files) (path : String) : Prop :=
  ∀ f, io.openFile path = .ok f → ∀ m, io.mmap f = .ok m →
    fs.read path = some (LinkBytes.bytes (io.view m).val)

theorem Stable.length {io : OS} {fs path f m} (h : Stable io fs path)
    (opened : io.openFile path = .ok f) (mapped : io.mmap f = .ok m) :
    ∀ b, fs.read path = some b → (io.view m).val.length = b.size := by
  intro b read
  rw [Option.some.inj (read.symm.trans (h f opened m mapped)),LinkBytes.bytes_size]

#print axioms Stable.length
end LinkReference.Equivalence.DriverCacheLoad
