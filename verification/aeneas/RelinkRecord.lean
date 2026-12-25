import FastRelinkCache
import ParseRun

/-! What Bald's comparison of a relink cache with the present establishes, for each part of
`RelinkAllowed.Allowed`. Reads of the filesystem are arbitrary functions here. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_fast_relink_cache
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_input_cache_format.recorded (RecordedCommand)

/-- A hash as the cache stores it, where zero stands for none. -/
abbrev Hash := core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner

def value (hash : Hash) : Std.U64 := hash.inner.val

def recordedStrict : RecordedCommand → Option Hash
  | .Strict strict | .Renamable strict _ => some strict
  | .Unrecorded | .RenameOnly _ => none

def recordedRename : RecordedCommand → Option Hash
  | .Renamable _ rename | .RenameOnly rename => some rename
  | .Unrecorded | .Strict _ => none

/-- The current command has a recorded hash, which is not zero. Its inputs may only have other names
if the cache allows that and the exact hash differs. -/
theorem command_known {recorded : RecordedCommand} {strict rename : Std.U64} {found}
    (run : manifest.CommandMatch.check recorded strict rename = ok (.Ok found)) :
    match (generalizing := false) found with
    | .Strict => (recordedStrict recorded).map value = some strict ∧ strict.val ≠ 0
    | .Rename now names => value now = strict ∧ value names = rename ∧ rename.val ≠ 0 ∧
        (recordedRename recorded).map value = some rename ∧ (recordedStrict recorded).map value ≠ some strict := by
  unfold manifest.CommandMatch.check at run
  by_cases zero : strict.val = 0
  · cases recorded <;> simp [zero,RecordedCommand.strict] at run
  by_cases none : rename.val = 0
  · cases recorded <;>
      simp [zero,none,RecordedCommand.strict,RecordedCommand.rename,core.option.PartialEqOption.eq,
        core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq] at run <;>
      (split at run <;> simp at run) <;> subst run <;> simp_all [recordedStrict,value]
  cases recorded with
  | Unrecorded => simp [zero,none,RecordedCommand.strict,RecordedCommand.rename,core.option.PartialEqOption.eq] at run
  | Strict a =>
    simp [zero,none,RecordedCommand.strict,RecordedCommand.rename,core.option.PartialEqOption.eq,
      core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq] at run
    split at run <;> simp at run
    subst run
    simp_all [recordedStrict,value]
  | RenameOnly b =>
    simp [zero,none,RecordedCommand.strict,RecordedCommand.rename,core.option.PartialEqOption.eq,
      core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq] at run
    split at run <;> simp at run
    subst run
    simp_all [recordedStrict,recordedRename,value]
  | Renamable a b =>
    simp [zero,none,RecordedCommand.strict,RecordedCommand.rename,core.option.PartialEqOption.eq,
      core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq] at run
    split at run
    · simp at run
      subst run
      simp_all [recordedStrict,value]
    split at run <;> simp at run
    subst run
    simp_all [recordedStrict,recordedRename,value]

/-- The file at the output's path is the one that the cache recorded. Only a second name that Bald
itself gave it may have moved the time of its last change. -/
structure Current (loaded : bald_input_cache_format.Loaded) (cache : Option std.path.Path)
    (stat : bald_output_stat.OutputStat) : Prop where
  file : std.fs.Metadata.is_file stat.metadata = ok true
  inode : stat.identity.inode = loaded.out_ino
  device : stat.identity.device = loaded.out_dev
  size : stat.identity.size = loaded.out_size
  modified : stat.identity.mtime_ns = loaded.out_mtime_ns
  changed : stat.change_ns = loaded.out_ctime_ns ∨ ∃ path recorded, cache = some path ∧
    recorded.val = [loaded.out_ino,loaded.out_dev,loaded.out_size,loaded.out_mtime_ns,loaded.out_ctime_ns] ∧
    bald_input_cache_io.spare_note.moved_by_spare path recorded stat = ok true

private theorem pair {a b c d : Std.U64}
    (run : core.tuple.PartialEqPair.eq core.cmp.PartialEqU64 core.cmp.PartialEqU64 (a,b) (c,d) = ok true) :
    a = c ∧ b = d := by
  simp only [core.tuple.PartialEqPair.eq] at run
  peel run with same first
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  · subst yes
    exact ⟨by simpa [core.cmp.PartialEqU64] using first,by simpa [core.cmp.PartialEqU64] using run⟩
  · simp at run

theorem loaded_known {loaded cache stat} (run : bald_input_cache_io.is_loaded_output loaded stat false cache = ok true)
    (file : std.fs.Metadata.is_file stat.metadata = ok true) : Current loaded cache stat := by
  unfold bald_input_cache_io.is_loaded_output at run
  simp only [Bool.false_eq_true,ite_false] at run
  obtain ⟨⟨now,found⟩,same,run⟩ := ParseRun.bind_ok.mp run
  peel same with twin node
  peel same with moved why
  cases ParseRun.same same
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  case' inr => simp at run
  obtain ⟨here,why⟩ | ⟨_,why⟩ := tested why
  case' inr => simp_all
  subst here
  obtain ⟨inode,device⟩ := pair node
  obtain ⟨size,modified⟩ := pair run
  refine ⟨file,inode,device,size,modified,?_⟩
  subst yes
  simp only [ite_true] at why
  obtain ⟨time,_⟩ | ⟨_,why⟩ := tested why
  · exact .inl time
  · cases cache with
    | none => simp [core.option.Option.is_some_and] at why
    | some path => exact .inr ⟨path,_,rfl,rfl,why⟩

/-- Without a second name, exactly the recorded file is accepted. -/
theorem loaded_exact (loaded : bald_input_cache_format.Loaded) (stat : bald_output_stat.OutputStat) :
    bald_input_cache_io.is_loaded_output loaded stat false none = ok (decide (stat.identity.inode = loaded.out_ino ∧
      stat.identity.device = loaded.out_dev ∧ stat.change_ns = loaded.out_ctime_ns ∧
      stat.identity.size = loaded.out_size ∧ stat.identity.mtime_ns = loaded.out_mtime_ns)) := by
  unfold bald_input_cache_io.is_loaded_output
  by_cases a : stat.identity.inode = loaded.out_ino <;> by_cases b : stat.identity.device = loaded.out_dev <;>
    by_cases c : stat.change_ns = loaded.out_ctime_ns <;> by_cases d : stat.identity.size = loaded.out_size <;>
    simp [core.tuple.PartialEqPair.eq,core.option.Option.is_some_and,a,b,c,d]

/-- A patch is only tried on an output that the cache describes. `copied` says that Bald put a copy
of it back. Either way the digest was checked. -/
theorem output_known {par cache loaded output copied} (run : prove_output par cache loaded output = ok (.Ok copied)) :
    (∃ digests, bald_input_cache_io.output_digest.matches_cached par loaded output digests = ok true) ∧
    if copied then bald_output_retain.restored cache output = ok true ∨
        bald_output_retain.restore_in_link par cache output = ok true
      else ∃ stat path, bald_output_stat.stat_output output = ok (some stat) ∧
        bald_input_cache_state.CacheRead.cache_path cache = ok path ∧ Current loaded path stat := by
  unfold prove_output at run
  peel run with back restored
  peel run with copy put
  obtain ⟨yes,run⟩ | ⟨no,run⟩ := tested run
  · peel run with digests noted
    peel run with whole matched
    obtain ⟨holds,run⟩ | ⟨_,run⟩ := tested run
    case' inr => reject run
    subst holds
    cases same run
    subst yes
    refine ⟨⟨digests,matched⟩,?_⟩
    simp only [ite_true]
    obtain ⟨was,put⟩ | ⟨_,put⟩ := tested put
    · exact .inl (was ▸ restored)
    · exact .inr put
  · peel run with path found
    peel run with now is
    obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
    case' inr =>
      peel run with moved times
      split at run <;> simp at run
    peel run with digests noted
    peel run with whole matched
    obtain ⟨holds,run⟩ | ⟨_,run⟩ := tested run
    case' inr => reject run
    subst holds
    cases same run
    cases copied with
    | true => exact absurd rfl no
    | false => ?_
    subst yes
    refine ⟨⟨digests,matched⟩,?_⟩
    unfold output_is_current at is
    peel is with stat seen
    cases stat with
    | none => simp [core.option.Option.is_some_and] at is
    | some stat =>
      simp only [core.option.Option.is_some_and,
        output_is_current.closure.Insts.CoreOpsFunctionFnOnceTupleOutputStatBool.call_once] at is
      peel is with regular file
      obtain ⟨yes,is⟩ | ⟨_,is⟩ := tested is
      case' inr => simp at is
      exact ⟨stat,path,seen,found,loaded_known is (yes ▸ file)⟩

/-- The bytes of the output have the recorded digest, unless its times are fine enough to tell. -/
theorem digest_known {par loaded path keep}
    (run : bald_input_cache_io.output_digest.matches_cached par loaded path keep = ok true) :
    (∃ size digest, bald_input_cache_io.output_digest.holds par path size digest keep = ok true) ∨
    ∃ recorded, bald_input_cache_format.Loaded.output loaded = ok recorded ∧
      bald_cache_output_identity.CacheOutputIdentity.coarse recorded = ok false := by
  unfold bald_input_cache_io.output_digest.matches_cached at run
  peel run with whole filtered
  cases whole with
  | some digest => exact .inl ⟨_,digest,run⟩
  | none =>
    peel run with recorded decoded
    unfold bald_input_cache_io.output_digest.matches at run
    peel run with coarse known
    obtain ⟨yes,run⟩ | ⟨no,run⟩ := tested run
    · peel run with digest kept
      cases digest with
      | none => simp [core.option.Option.is_some_and] at run
      | some digest =>
        simp only [core.option.Option.is_some_and,
          bald_input_cache_io.output_digest.matches.closure.Insts.CoreOpsFunctionFnOnceTupleOutputDigestBool.call_once] at run
        peel run with identity size
        exact .inl ⟨_,digest,run⟩
    · exact .inr ⟨recorded,decoded,by simpa [no] using known⟩

private theorem judged {check size time} (run : bald_fast_relink_sweep.judge check size time = ok .Unchanged) :
    size = check.size ∧ time = ⟨check.mtime_ns,check.stamp⟩ ∧
      (check.renamed = true → bald_fast_relink_sweep.renamed_unit check = ok true) := by
  have same {found} (run : bald_input_name.NoteTime.Insts.CoreCmpPartialEqNoteTime.eq time found = ok true) :
      time = found := by
    unfold bald_input_name.NoteTime.Insts.CoreCmpPartialEqNoteTime.eq at run
    obtain ⟨first,run⟩ | ⟨_,run⟩ := tested run
    · have second : time.stamp = found.stamp := by simpa using run
      cases time
      cases found
      simp_all
    · simp at run
  unfold bald_fast_relink_sweep.judge at run
  obtain ⟨_,run⟩ | ⟨equal,run⟩ := tested run
  · simp at run
  refine ⟨by simpa [UScalar.eq_equiv] using equal,?_⟩
  obtain ⟨renamed,run⟩ | ⟨plain,run⟩ := tested run
  · peel run with unit known
    obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
    case' inr => simp at run
    peel run with noted read
    peel run with equal matched
    obtain ⟨holds,run⟩ | ⟨_,run⟩ := tested run
    case' inr => simp at run
    cases ParseRun.same read
    exact ⟨same (holds ▸ matched),fun _ => yes ▸ known⟩
  · peel run with noted read
    peel run with equal matched
    obtain ⟨holds,run⟩ | ⟨_,run⟩ := tested run
    case' inr => simp at run
    cases ParseRun.same read
    exact ⟨same (holds ▸ matched),fun yes => absurd yes plain⟩

private theorem swept {check stat size identity seen s}
    (run : (do
      let p ← std.path.Path.new Str.Insts.CoreConvertAsRefOsStr s
      let time ← bald_input_generation_note.path_note p stat
      let verdict ← bald_fast_relink_sweep.judge check size time
      ok (some (verdict,some identity))) =
        ok (some (bald_fast_relink_sweep.FileVerdict.Unchanged,(seen : Option bald_input_name.MetadataIdentity)))) :
    size = check.size ∧ (∃ named, bald_input_generation_note.path_note named stat =
      ok ⟨check.mtime_ns,check.stamp⟩) ∧ (check.renamed = true → bald_fast_relink_sweep.renamed_unit check = ok true) := by
  peel run with p made
  peel run with time noted
  peel run with verdict judge
  simp only [ok.injEq,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨equal,same,unit⟩ := judged (run.1 ▸ judge)
  exact ⟨equal,⟨p,same ▸ noted⟩,unit⟩

/-- What the sweep takes for unchanged, by a look at its size and times alone. -/
theorem input_known {check fixed elf seen}
    (run : bald_fast_relink_sweep.file_verdict check fixed elf = ok (some (.Unchanged,seen))) :
    (∃ size, bald_input_cache_notes.directory.SIZE = ok size ∧ check.size = size ∧ check.renamed = false ∧
      ∃ text path listing, alloc.borrow.Cow.deref Str.Insts.AllocBorrowToOwnedString check.disk_path = ok text ∧
        std.path.Path.new Str.Insts.CoreConvertAsRefOsStr text = ok path ∧
        bald_input_cache_notes.directory.read path = ok (.Ok listing) ∧
        listing.hash = check.chash ∧ listing.hash ≠ 0#u64) ∨
    ∃ path stat identity named, alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref
        Str.Insts.AllocBorrowToOwnedString check.disk_path = ok path ∧
      std.fs.metadata (core.convert.AsRefShared Str.Insts.CoreConvertAsRefPath) path = ok (.Ok stat) ∧
      std.fs.Metadata.is_file stat = ok true ∧ bald_input_cache_io.stat_id stat = ok identity ∧
      identity.size = check.size ∧
      bald_input_generation_note.path_note named stat = ok ⟨check.mtime_ns,check.stamp⟩ ∧
      (check.renamed = true → bald_fast_relink_sweep.renamed_unit check = ok true) := by
  unfold bald_fast_relink_sweep.file_verdict at run
  peel run with size marker
  obtain ⟨here,run⟩ | ⟨_,run⟩ := tested run
  · refine .inl ⟨size,marker,here,?_⟩
    unfold bald_fast_relink_sweep.directory_verdict at run
    peel run with path spelled
    peel run with named converted
    peel run with found listed
    peel run with kept made
    cases found with
    | Err _ =>
      cases ParseRun.same made
      peel run with flow going
      cases ParseRun.same going
      simp [core.option.FromResidual.from_residual] at run
    | Ok listing =>
      cases ParseRun.same made
      peel run with flow going
      cases ParseRun.same going
      dsimp only at run
      peel run with whole test
      simp only [core.bool.Bool.then_some,ok.injEq] at run
      split at run
      case' isFalse => simp at run
      obtain ⟨_,test⟩ | ⟨plain,test⟩ := tested test
      · simp_all
      obtain ⟨some,test⟩ | ⟨_,test⟩ := tested test
      · exact ⟨by simpa using plain,path,named,listing,spelled,converted,listed,by simp_all,by simpa using some⟩
      · simp_all
  · peel run with path spelled
    peel run with found look
    cases found with
    | Err _ => simp at run
    | Ok stat =>
      dsimp only at run
      peel run with regular file
      obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
      case' inr => simp at run
      peel run with identity known
      have found : identity.size = check.size ∧ (∃ named, bald_input_generation_note.path_note named stat =
          ok ⟨check.mtime_ns,check.stamp⟩) ∧ (check.renamed = true → bald_fast_relink_sweep.renamed_unit check = ok true) := by
        obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
        · obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
          · obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
            · peel run with s named
              peel run with macho read
              obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
              · simp at run
              · exact swept run
            · exact swept run
          · exact swept run
        obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
        case' inl =>
          peel run with small resized
          obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
          case' inl => simp at run
        all_goals
          obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
          · obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
            · peel run with s named
              peel run with macho read
              obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
              · simp at run
              · exact swept run
            · exact swept run
          · exact swept run
      obtain ⟨size,⟨named,times⟩,unit⟩ := found
      exact .inr ⟨path,stat,identity,named,spelled,look,yes ▸ file,known,size,times,unit⟩

omit [Calls σ] in
/-- What is taken for unchanged after it was read. -/
theorem contents_known {kind check len hash}
    (run : bald_fast_relink_inspect.contents kind check len hash = ok .Recorded) :
    kind = .SameSize ∧ len = check.size ∧ hash = check.chash := by
  unfold bald_fast_relink_inspect.contents at run
  cases kind <;> simp only at run
  · split at run
    · simp at run
    split at run
    · exact ⟨rfl,UScalar.eq_of_val_eq (by simp_all),‹_›⟩
    · simp at run
  · simp at run

#print axioms command_known
#print axioms loaded_exact
#print axioms output_known
#print axioms digest_known
#print axioms input_known
#print axioms contents_known
end bald_fast_relink_cache
