import RelinkRecord
import RelinkAllowed

/-! The shipped checks give the parts of `RelinkAllowed.Allowed` about the command, the output and the
inputs. `Disk` is what this assumes of the filesystem. -/
open Aeneas Aeneas.Std Result
namespace bald_fast_relink_cache
variable {σ : Type} [Foreign σ] [Calls σ]
open RelinkAllowed (Seen Times Note Same Hashes Image Kept Cached)

def times (time : bald_input_name.NoteTime) : Times := ⟨time.mtime_ns.val,time.stamp.val⟩

/-- An input of the cached link as a relink checks it, by its path in the cache. -/
def note (check : bald_fast_relink_plan.input.FileCheck) : Note Str :=
  ⟨check.cache_path,check.size.val,check.chash.val,times ⟨check.mtime_ns,check.stamp⟩⟩

/-- What the operating system says of an input, `seen`, is true. -/
structure Disk (hashes : Hashes Str) (check : bald_fast_relink_plan.input.FileCheck) (seen : Seen) : Prop where
  file : ∀ {path stat identity named time}, alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref
      Str.Insts.AllocBorrowToOwnedString check.disk_path = ok path →
    std.fs.metadata (core.convert.AsRefShared Str.Insts.CoreConvertAsRefPath) path = ok (.Ok stat) →
    std.fs.Metadata.is_file stat = ok true → bald_input_cache_io.stat_id stat = ok identity →
    bald_input_generation_note.path_note named stat = ok time →
    seen.size = identity.size.val ∧ seen.times = times time
  directory : ∀ {size text path listing}, bald_input_cache_notes.directory.SIZE = ok size →
    alloc.borrow.Cow.deref Str.Insts.AllocBorrowToOwnedString check.disk_path = ok text →
    std.path.Path.new Str.Insts.CoreConvertAsRefOsStr text = ok path →
    bald_input_cache_notes.directory.read path = ok (.Ok listing) →
    seen.size = size.val ∧ hashes.contents seen.bytes = listing.hash.val

/-- An input that the sweep takes for unchanged is `Same`. -/
theorem swept_same {hashes check seen fixed elf identity} (disk : Disk hashes check seen)
    (run : stat_sweep.file_verdict check fixed elf = ok (some (.Unchanged,identity))) : Same hashes (note check) seen := by
  rcases input_known run with ⟨size,marker,here,_,text,path,listing,spelled,named,read,hash,_⟩ |
      ⟨path,stat,identity,named,spelled,look,regular,known,size,time,_⟩
  · obtain ⟨count,equal⟩ := disk.directory marker spelled named read
    exact .hash (by rw [count,← here]; rfl) (by rw [equal,hash]; rfl)
  · obtain ⟨count,moment⟩ := disk.file spelled look regular known time
    exact .times (by rw [count,size]; rfl) moment

omit [Calls σ] in
/-- So is one whose bytes were read and hashed again. -/
theorem read_same {hashes : Hashes Str} {check kind len hash} {seen : Seen} (count : seen.size = len.val)
    (digest : hashes.contents seen.bytes = hash.val)
    (run : bald_fast_relink_inspect.contents kind check len hash = ok .Recorded) : Same hashes (note check) seen := by
  obtain ⟨_,size,same⟩ := contents_known run
  exact .hash (by rw [count,size]; rfl) (by rw [digest,same]; rfl)

/-- The command agrees with the cache, exactly or up to the names of its inputs. -/
theorem command_same {cached : Cached Str} {recorded strict rename found}
    (exact_ : cached.command = (recordedStrict recorded).map fun hash => (value hash).val)
    (names : cached.unnamed = (recordedRename recorded).map fun hash => (value hash).val)
    (run : manifest.CommandMatch.check recorded strict rename = ok (.Ok found)) :
    match found with
    | .Strict => cached.command = some strict.val
    | .Rename _ _ => cached.unnamed = some rename.val := by
  have known := command_known run
  cases found with
  | Strict => simpa [exact_,Function.comp_def] using congrArg (Option.map UScalar.val) known.1
  | Rename now other => simpa [names,Function.comp_def] using congrArg (Option.map UScalar.val) known.2.2.2.1

/-- The cache's record of the output. -/
structure Records (cached : Cached Str) (loaded : bald_input_cache_format.Loaded) : Prop where
  size : cached.size = loaded.out_size.val
  inode : cached.inode = loaded.out_ino.val
  device : cached.device = loaded.out_dev.val
  modified : cached.modified = loaded.out_mtime_ns.val
  changed : cached.changed = loaded.out_ctime_ns.val

/-- The output is the one of the earlier link. `sealed` is what a successful comparison of the digest
says. -/
theorem output_kept {hashes : Hashes Str} {cached : Cached Str} {par cache loaded output copied} {image : Image}
    (records : Records cached loaded)
    (disk : ∀ {stat}, bald_output_stat.stat_output output = ok (some stat) →
      image.bytes.size = stat.identity.size.val ∧ image.inode = stat.identity.inode.val ∧
      image.device = stat.identity.device.val ∧ image.modified = stat.identity.mtime_ns.val ∧
      image.changed = stat.change_ns.val)
    (sealed : ∀ {digests}, bald_input_cache_io.output_digest.matches_cached par loaded output digests = ok true →
      cached.sealed = true → cached.image = some (hashes.image image.bytes))
    (run : prove_output par cache loaded output = ok (.Ok copied)) :
    Kept hashes cached
      (bald_output_retain.restored cache output = ok true ∨ bald_output_retain.restore_in_link par cache output = ok true)
      (∃ stat path recorded, bald_output_stat.stat_output output = ok (some stat) ∧
        bald_input_cache_io.spare_note.moved_by_spare path recorded stat = ok true) image := by
  obtain ⟨⟨digests,whole⟩,known⟩ := output_known run
  refine ⟨?_,sealed whole⟩
  cases copied with
  | true => exact .inl (by simpa using known)
  | false =>
    obtain ⟨stat,seen,path,_,now⟩ := by simpa using known
    obtain ⟨size,inode,device,modified,changed⟩ := disk seen
    refine .inr ⟨by rw [size,records.size,now.size],by rw [inode,records.inode,now.inode],
      by rw [device,records.device,now.device],by rw [modified,records.modified,now.modified],?_⟩
    rcases now.changed with same | ⟨path,recorded,_,_,moved⟩
    · exact .inl (by rw [changed,records.changed,same])
    · exact .inr ⟨stat,path,recorded,seen,moved⟩

#print axioms swept_same
#print axioms read_same
#print axioms command_same
#print axioms output_kept
end bald_fast_relink_cache
