import RelinkRecord
import RelinkAllowed
import RelinkManifest
import RelinkSweep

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
    (run : bald_fast_relink_sweep.file_verdict check fixed elf = ok (some (.Unchanged,identity))) : Same hashes (note check) seen := by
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

/-- What a relink finds out about the inputs is true of the files of today, `now`, and the cache was
read as it was written. `Disk` has the part about sizes and times. -/
structure Present (hashes : Hashes Str) (cached : Cached Str) (now : Str → Option Seen)
    (loaded : bald_input_cache_format.Loaded) (manifest : bald_fast_relink_plan.input.InputManifest) : Prop where
  /-- The notes of the cache are the ones that Bald decodes. -/
  notes : ∀ {region decoded views rest},
    bald_input_cache_format.Loaded.Insts.CoreOpsDerefDerefNotesRegion.deref loaded = ok region →
    bald_input_cache_notes.NotesRegion.decode_notes region = ok (some decoded) →
    RelinkManifest.Notes decoded.cursor views rest → views.length = decoded.counts.notes.val →
    cached.notes = views.map fun view => ⟨view.path,view.size.val,view.content_hash.val,times ⟨view.mtime_ns,view.stamp⟩⟩
  swept : ∀ check ∈ manifest.files.val, ∀ {fixed elf identity},
    bald_fast_relink_sweep.file_verdict check fixed elf = ok (some (.Unchanged,identity)) →
    ∃ seen, now check.path = some seen ∧ Disk hashes check seen
  read : ∀ check ∈ manifest.files.val, ∀ {data bytes hash}, RelinkInspect.Got check data →
    bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref data = ok bytes →
    RelinkInspect.Hashes check data hash →
    ∃ seen, now check.path = some seen ∧ seen.size = bytes.val.length ∧ hashes.contents seen.bytes = hash.val
  /-- The comparison piece by piece says that size and hash are the recorded ones. -/
  streamed : ∀ check ∈ manifest.files.val, ∀ {identity time},
    bald_fast_relink_rehash.unchanged check identity = ok (some time) →
    ∃ seen, now check.path = some seen ∧ seen.size = check.size.val ∧ hashes.contents seen.bytes = check.chash.val
  absent : ∀ {pool}, bald_fast_relink_absent.hold pool (alloc.vec.Vec.deref manifest.misses) = ok true →
    ∀ path ∈ cached.absent, now path = none
  plugin : cached.plugin = true → manifest.null_only = true

/-- The patch was made from new bytes of this input. -/
def Patched {P : Type} (build : bald_fast_relink_inspect.Build P) (patches : List P)
    (check : bald_fast_relink_plan.input.FileCheck) : Prop :=
  ∃ patch ∈ patches, ∃ par data hash time, RelinkInspect.Got check data ∧ RelinkInspect.Hashes check data hash ∧
    build.patch par check data hash time = ok (.Ok patch)

/-- One input: it is `Same`, or it has a patch and no plugin saw it. -/
theorem input_allowed {P : Type} {hashes : Hashes Str} {cached : Cached Str} {now loaded manifest fixed elf check}
    {build : bald_fast_relink_inspect.Build P} {patches : List P} (present : Present hashes cached now loaded manifest)
    (mem : check ∈ manifest.files.val) (checked : RelinkSweep.Checked manifest.null_only build patches fixed elf check) :
    (∃ seen, now check.path = some seen ∧ Same hashes (note check) seen) ∨
      manifest.null_only = false ∧ Patched build patches check := by
  cases checked with
  | swept run =>
    obtain ⟨seen,here,disk⟩ := present.swept check mem run
    exact .inl ⟨seen,here,swept_same disk run⟩
  | read is settled given =>
    subst is
    cases settled with
    | streamed _ same =>
      obtain ⟨seen,here,size,hash⟩ := present.streamed _ mem same
      exact .inl ⟨seen,here,.hash size hash⟩
    | hashed _ got view size hash =>
      obtain ⟨seen,here,count,digest⟩ := present.read _ mem got view hash
      exact .inl ⟨seen,here,.hash (count.trans size) digest⟩
    | patched free got hash built => exact .inr ⟨free,_,given _ rfl,_,_,_,_,got,hash,built⟩

open Classical in
/-- Where the command is unchanged, a relink that goes ahead is `Allowed`: the inputs that it takes for
changed are the ones that it has a patch for. -/
theorem relink_allowed {P : Type} (order : RelinkInspect.InOrder σ) {hashes : Hashes Str} {rules : RelinkAllowed.Rules Str}
    {copied linked : Prop} {cached : Cached Str} {now : RelinkAllowed.Link Str}
    {par cache loaded root direct inputs reads retry} {build : bald_fast_relink_inspect.Build P} {plan patches}
    (present : Present hashes cached now.file loaded inputs)
    (command : cached.command = some (hashes.command now.command))
    (output : Kept hashes cached copied linked now.output) (options : rules.takes now.command)
    (decoded : manifest.decode loaded root .Strict direct = ok (some inputs))
    (run : prove_inputs par cache loaded inputs reads retry build = ok (.Ok (plan,patches))) :
    ∃ changed, RelinkAllowed.Allowed hashes rules copied linked cached now ⟨id,changed⟩ ∧
      ∀ path ∈ changed, ∃ check, check.cache_path = path ∧ Patched build patches.val check := by
  obtain ⟨_,region,found,notes,rest,entered,opened,past,count,checks⟩ := RelinkManifest.decode_known decoded
  obtain ⟨_,⟨pool,held⟩,fixed,elf,all⟩ := RelinkSweep.inputs_proved order run
  have listed := present.notes entered opened past count
  let same (kept : Note Str) : Prop := ∃ seen, now.file kept.path = some seen ∧ Same hashes kept seen
  have known : ∀ kept ∈ cached.notes, same kept ∨ inputs.null_only = false ∧
      ∃ check, check.cache_path = kept.path ∧ Patched build patches.val check := by
    intro kept mem
    rw [listed,List.mem_map] at mem
    obtain ⟨view,here,rfl⟩ := mem
    obtain ⟨i,inside,rfl⟩ := List.getElem_of_mem here
    have fits : i < inputs.files.val.length := by rw [← checks.length_eq]; exact inside
    obtain ⟨of,_⟩ := checks.get inside fits
    simp only [List.get_eq_getElem] at of
    have mine := List.getElem_mem fits
    obtain ⟨seen,exists_,is⟩ | ⟨free,patched⟩ := input_allowed present mine (all _ mine)
    · refine .inl ⟨seen,by rw [← of.path]; exact exists_,?_⟩
      simpa [note,times,of.cached,of.size,of.hash,of.modified,of.stamp] using is
    · exact .inr ⟨free,_,of.cached,patched⟩
  refine ⟨(cached.notes.filter fun kept => ¬same kept).map (·.path),⟨.inl ⟨command,rfl⟩,output,?_,?_,?_,?_,options⟩,?_⟩
  · intro kept mem unchanged
    by_contra no
    exact unchanged (List.mem_map.mpr ⟨kept,List.mem_filter.mpr ⟨mem,by simpa [same] using no⟩,rfl⟩)
  · exact present.absent held
  · exact fun kept _ moved => absurd rfl moved
  · intro plugin
    have closed := present.plugin plugin
    simp only [List.map_eq_nil_iff,List.filter_eq_nil_iff]
    intro kept mem no
    obtain yes | ⟨free,_⟩ := known kept mem
    · simp [yes] at no
    · simp [closed] at free
  · intro path mem
    obtain ⟨kept,here,rfl⟩ := List.mem_map.mp mem
    obtain ⟨mem,no⟩ := List.mem_filter.mp here
    obtain yes | ⟨_,check⟩ := known kept mem
    · simp [yes] at no
    · exact check

#print axioms swept_same
#print axioms read_same
#print axioms command_same
#print axioms output_kept
#print axioms relink_allowed
end bald_fast_relink_cache
