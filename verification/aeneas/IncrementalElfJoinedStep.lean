import IncrementalElfJoined
import IncrementalElfCoverageEdited
import IncrementalElf

/-! Specialize Step.patch to the strict command path. Coverage only
consults the file ledger, so project away command and negative lookups
for that lemma alone. Step.patch still checks the complete saved cache
and the actual command, output, and changed paths. -/
open Aeneas Aeneas.Std Result
open IncrementalElfNames (Def Patch)
open IncrementalElfCoverage
open bald_fast_relink_cache
namespace IncrementalElfJoined

abbrev Model := IncrementalElf.Model IncrementalElfNames.File IncrementalElfNames.Spelling (List Def)
abbrev Revision := IncrementalElf.Revision IncrementalElfNames.File IncrementalElfNames.Spelling (List Def)

section
open RelinkAllowed (Cached Hashes Note Link Describes Trust)

def ledger (a : Cached String) (notes : List (Note Str)) : Cached Str :=
  ⟨none,none,none,notes,[],a.plugin,a.size,a.inode,a.device,a.modified,a.changed,a.sealed,a.image⟩

def files (decode : Str → String) (a : Link String) : Link Str :=
  ⟨[],a.file ∘ decode,a.output⟩

def checks (h : Hashes String) : Hashes Str :=
  ⟨h.contents,fun _ => 0,h.unnamed,h.units,h.image⟩

def decoded (decode : Str → String) (n : Note Str) : Note String :=
  ⟨decode n.path,n.size,n.hash,n.times⟩

/-- The wire reader supplies the paths in order. No two different
byte spellings may be identified by a lossy conversion. -/
structure Paths (a : Cached String) (decode : Str → String) (notes : List (Note Str)) : Prop where
  read : notes.map (decoded decode) = a.notes
  exact : ∀ n ∈ notes, alloc.string.String.bytes (decode n.path) = n.path.val

variable {h : Hashes String} {a : Cached String} {decode : Str → String} {notes : List (Note Str)}
  {l r : Link String} {rest : List (RelinkAllowed.Word String) → List String} {copied linked : Prop}

theorem describes (paths : Paths a decode notes) (start : Describes h rest a l) :
    Describes (checks h) (fun _ => []) (ledger a notes) (files decode l) := by
  refine ⟨fun _ eq => (nomatch eq),fun _ eq => (nomatch eq),fun _ eq => (nomatch eq),?_,start.image,start.digest⟩
  intro n mem
  exact start.notes (decoded decode n) (paths.read ▸ List.mem_map_of_mem mem)

theorem trusted (trust : Trust h rest copied linked a l r) :
    Trust (checks h) (fun _ => []) copied linked (ledger a notes) (files decode l) (files decode r) :=
  ⟨fun p q => trust.times (decode p) (decode q),fun q => trust.settled (decode q),
    fun p q => trust.contents (decode p) (decode q),fun _ => rfl,fun _ => rfl,fun _ => rfl,trust.output⟩

end

variable {σ : Type} [Foreign σ] [bald_fast_relink_cache.Calls σ]
  {m : Model} {a b : Revision} {d : Data} {prev : Patch}

def edit (batch : List bald_fast_relink_plan.ChangedInput) : RelinkAllowed.Edit String :=
  ⟨id,batch.map (·.cache_path)⟩

/-- A successful ordinary replacement after a ready revision. The plan
still has to justify the actual byte writes. It can use Right, but the
caller supplies neither Right nor Checked nor a coverage implication. -/
theorem patch (start : IncrementalElf.Ready m a) (spec : IncrementalElf.Spec m b)
    {seen : RelinkAllowed.Image} {copied linked : Prop}
    (trust : RelinkAllowed.Trust m.hashes m.rules.rest copied linked a.cache a.link { b.link with output := seen })
    (order : RelinkInspect.InOrder σ)
    {par cache direct batch decode notes} {owners : Key → Files}
    (run : replace_relink par cache direct = ok (.Changed batch))
    (allowed : RelinkAllowed.Allowed m.hashes m.rules copied linked a.cache { b.link with output := seen }
      (edit batch.files.val))
    (copy : ∀ build, bald_fast_relink_inspect.new_bytes = ok build → Copies build)
    (paths : Paths a.cache decode notes)
    (disk : ∀ l cmd manifest, RelinkCalls.Read cache direct l cmd manifest →
      cmd = .Strict ∧ Present (checks m.hashes) (ledger a.cache notes) (b.link.file ∘ decode) id l manifest)
    (inventory : ∀ f, a.names.input f = b.names.input f ∨ ∃ n ∈ a.cache.notes,
      f ∈ owners (alloc.string.String.bytes n.path,alloc.string.String.bytes n.path))
    (parse : ∀ p q x y, a.link.file (decode p) = some x → b.link.file (decode q) = some y → y.bytes = x.bytes →
      ∀ f ∈ owners (p.val,q.val), a.names.input f = b.names.input f)
    {keys left right events} (selection : Selection a.names b.names keys left right)
    (archive : changes keys left right = some events)
    (ordinary : Run d m.command a.names b.names prev (work owners batch.files.val events))
    (prior : a.record = IncrementalElfLeads.before d.out prev)
    (result : b.record = IncrementalElfLeads.after d.out (d.patch (work owners batch.files.val events)))
    (plan : ChangedNames.Right m.quiet a.record.has b.names b.record →
      IncrementalElf.Writes a.layout b.layout seen.bytes b.link.output.bytes) :
    IncrementalElf.Step m a b .patch := by
  refine .patch start.opens trust allowed (fun _ => ?_) plan
  have names : ∀ f, a.names.input f = b.names.input f ∨ ∃ n ∈ (ledger a.cache notes).notes,
      f ∈ owners (n.path.val,n.path.val) := by
    intro f
    rcases inventory f with same | ⟨n,mem,atPath⟩
    · exact .inl same
    rw [← paths.read] at mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact .inr ⟨x,h,by simpa only [decoded,paths.exact x h] using atPath⟩
  have covered := edited order run copy disk (describes paths start.notes)
    (trusted (decode := decode) trust) names parse selection archive
  change ChangedNames.Checked m.command m.quiet a.names b.names a.record b.record
  rw [prior,result]
  exact checked _ start.names spec.names start.sound.clear ordinary covered.1

#print axioms describes
#print axioms trusted
#print axioms patch
end IncrementalElfJoined
