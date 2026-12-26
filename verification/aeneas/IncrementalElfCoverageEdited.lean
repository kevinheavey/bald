import IncrementalElfCoverage
import IncrementalElfCoverageDispatch

/-! From the changed verdict and archive edits to the edited field of
`ChangedNames.Checked`. The work list is observable before any writes. -/
open Aeneas Aeneas.Std Result
open bald_fast_relink_cache
open ChangedNames (Link Moved Touched Patched)
namespace IncrementalElfCoverage

variable {σ : Type} [Foreign σ] [Calls σ]
variable {File Name Say : Type}

private theorem mapped {A B C : Type} {xs : List A} {ys : List B} {f : A → C} {g : B → C}
    (h : List.Forall₂ (fun x y => f x = g y) xs ys) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons eq _ ih => simp only [List.map_cons,eq,ih]

private theorem notes {hashes cached now loaded inputs root direct}
    (disk : Present hashes cached now id loaded inputs)
    (decoded : manifest.decode loaded root .Strict direct = ok (some inputs)) :
    cached.notes = inputs.files.val.map note ∧
      ∀ c ∈ inputs.files.val, c.path = c.cache_path := by
  obtain ⟨_,_,_,_,_,entered,opened,past,count,checks⟩ := RelinkManifest.decode_known decoded
  rw [disk.notes entered opened past count]
  constructor
  · apply mapped
    exact checks.imp fun _ _ h => by
      simp [note,h.1.cached,h.1.size,h.1.hash,h.1.modified,h.1.stamp]
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    have pair := (List.forall₂_iff_get.mp checks).2 i.val (by rw [checks.length_eq]; exact i.isLt) i.isLt
    exact pair.1.path.trans pair.1.cached.symm

/-- All semantic files represented by an input, including archive members.
The lists may contain duplicates. No path normalization is implicit. -/
def different (owners : Key → List File) (old new : Link File Name Say) (k : Key) : Prop :=
  ∃ f ∈ owners k, old.input f ≠ new.input f

/-- Preserve the occurrence list from each source. The two passes have no
assumed relative write order. -/
def work (owners : Key → List File) (files : List bald_fast_relink_plan.ChangedInput)
    (rows : List (Option (Bool × File))) : List File :=
  files.flatMap (fun p => owners (returned p)) ++ rows.filterMap (fun r => r.map Prod.snd)

/-- On the strict command path, every edited input has a returned identity.
The manifest accounts for all mutable inputs. Equal bytes have the same
interpretation for their objects under the common command. -/
theorem detected (order : RelinkInspect.InOrder σ)
    {par cache direct changes hashes rest copied linked cached prior current}
    {old new : Link File Name Say} {owners : Key → List File}
    (run : replace_relink par cache direct = ok (.Changed changes))
    (copy : ∀ b, bald_fast_relink_inspect.new_bytes = ok b → Copies b)
    (disk : ∀ l cmd m, RelinkCalls.Read cache direct l cmd m →
      cmd = .Strict ∧ Present hashes cached current.file id l m)
    (record : RelinkAllowed.Describes hashes rest cached prior)
    (trust : RelinkAllowed.Trust hashes rest copied linked cached prior current)
    (inventory : ∀ f, old.input f = new.input f ∨
      ∃ n ∈ cached.notes, f ∈ owners (n.path.val,n.path.val))
    (parse : ∀ p q a b, prior.file p = some a → current.file q = some b → b.bytes = a.bytes →
      ∀ f ∈ owners (p.val,q.val), old.input f = new.input f) :
    ∃ checks, cached.notes = checks.map note ∧
      (edits (different owners old new) checks).Sublist (changes.files.val.map returned) ∧
      ∀ f, old.input f ≠ new.input f → ∃ p ∈ changes.files.val, f ∈ owners (returned p) := by
  obtain ⟨l,cmd,m,_,build,read,made,proved⟩ := dispatch run
  obtain ⟨rfl,present⟩ := disk l cmd m read
  obtain ⟨root,_,decoded⟩ := read.inputs
  obtain ⟨ledger,paths⟩ := notes present decoded
  have sub := inputs (diff := different owners old new) order proved (copy build made) present
    (fun c mem seen here same => by
      have belongs : note c ∈ cached.notes := ledger.symm ▸ List.mem_map_of_mem mem
      obtain ⟨a,found,equal⟩ := RelinkAllowed.input_same record trust belongs here same
      rintro ⟨f,hf,ne⟩
      exact ne (parse _ _ _ _ found here equal f hf))
  refine ⟨_,ledger,sub,?_⟩
  intro f ne
  obtain eq | ⟨n,mem,hf⟩ := inventory f
  · exact absurd eq ne
  rw [ledger] at mem
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  have owns : f ∈ owners (recorded c) := by simpa only [recorded,paths c hc,note] using hf
  have diff : different owners old new (recorded c) := ⟨f,owns,ne⟩
  have inside : recorded c ∈ edits (different owners old new) m.files.val :=
    List.mem_filterMap.mpr ⟨c,hc,ite_eq_left diff⟩
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (sub.subset inside)
  exact ⟨p,hp,eq.symm ▸ owns⟩

/-- Every moved file occurs in the work list. Thus every touched name has
a witness in that list, even when it loses its last definition. Writing the
listed files suffices for `ChangedNames.Checked.edited`. -/
theorem edited (order : RelinkInspect.InOrder σ)
    {par cache direct changes hashes rest copied linked cached prior current}
    {old new : Link File Name Say} {owners : Key → List File}
    (run : replace_relink par cache direct = ok (.Changed changes))
    (copy : ∀ b, bald_fast_relink_inspect.new_bytes = ok b → Copies b)
    (disk : ∀ l cmd m, RelinkCalls.Read cache direct l cmd m →
      cmd = .Strict ∧ Present hashes cached current.file id l m)
    (record : RelinkAllowed.Describes hashes rest cached prior)
    (trust : RelinkAllowed.Trust hashes rest copied linked cached prior current)
    (inventory : ∀ f, old.input f = new.input f ∨
      ∃ n ∈ cached.notes, f ∈ owners (n.path.val,n.path.val))
    (parse : ∀ p q a b, prior.file p = some a → current.file q = some b → b.bytes = a.bytes →
      ∀ f ∈ owners (p.val,q.val), old.input f = new.input f)
    {keys a b rows} (selection : Selection old new keys a b)
    (archive : IncrementalElfCoverage.changes keys a b = some rows) :
    (∀ f, Moved old new f → f ∈ work owners changes.files.val rows) ∧
    (∀ n, Touched old new n → ∃ f ∈ work owners changes.files.val rows,
      old.said n f ≠ none ∨ new.said n f ≠ none) ∧
    (∀ p : Patched File Name, (∀ f ∈ work owners changes.files.val rows, p.repaired f) →
      ∀ f, Moved old new f → p.repaired f) := by
  obtain ⟨_,_,_,found⟩ := detected order run copy disk record trust inventory parse
  have covered : ∀ f, Moved old new f → f ∈ work owners changes.files.val rows := by
    intro f moved
    apply List.mem_append.mpr
    rcases moved with edit | load
    · exact .inl (List.mem_flatMap.mpr (found f edit))
    · obtain ⟨live,mem⟩ := membership selection archive load
      exact .inr (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
  refine ⟨covered,?_,fun _ written f moved => written f (covered f moved)⟩
  rintro n ⟨f,moved,said⟩
  exact ⟨f,covered f moved,said⟩

#print axioms detected
#print axioms edited
end IncrementalElfCoverage
