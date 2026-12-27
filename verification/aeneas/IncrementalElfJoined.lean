import IncrementalElfJoinedElection

/-! A single replacement record. Repaired file IDs come from the detector
and archive passes, section membership from saved rows and work addresses,
and leads from the actual buffers. The old record must be the projection
of those same original buffers. -/
open Aeneas Aeneas.Std Result IncrementalElfNames
open ChangedNames (Full Moved)
open IncrementalElfLeads (before after Rewritten Retained)
namespace IncrementalElfJoined

abbrev Files := List IncrementalElfNames.File

/-- The outer loops supply their ordered inputs and the successful Rust
elections. The detector will discharge the missing work-list premise. -/
structure Elections (s : Scan) (old new : Image) (jobs : Files) : Prop where
  scheduled : ∀ f ∈ jobs, ∀ n, n ∈ s.answers.map Prod.fst ∨
    strong (rows [f] (old.said n)) = strong (rows [f] (new.said n))
  contents : ∀ n k, (n,k) ∈ s.answers → (s.candidates n).Perm (rows s.files (reuse old new jobs n))
  numbered : ∀ n k, (n,k) ∈ s.answers → ∀ r ∈ s.candidates n,
    s.objects[(s.slot r.file).val]? = some r.file
  ran : ∀ n k, (n,k) ∈ s.answers → promote s.slot (s.candidates n) = ok (some k)

open Classical in
noncomputable def ordered (s : Scan) (l : Image) : Files :=
  s.files.filter fun f => decide (l.loaded f)

structure Run (d : Data) (c : Cmd) (old new : Image) (prev : Patch) (jobs : Files) : Prop where
  elections : Elections d.scan old new jobs
  rule : Ordinary c d.scan.files
  reads : Reads d new
  oldOrder : d.tables.old.map (·.file) = ordered d.scan old
  newOrder : d.tables.current.map (·.file) = ordered d.scan new
  index : IncrementalElfRetained.Indexed d.tables
  saved : ∀ u, prev.has u ↔ ∃ obj ∈ d.tables.old, obj.contains u
  batch : ∀ obj ∈ d.tables.batch, obj.file ∈ jobs
  prior : ∀ r ∈ d.tables.current, ∀ j, r.source = .prior j → r.file ∉ jobs
  noGC : ∀ u, c.root new.means new.said u ↔ IncrementalElfRetained.Active d.tables u
  addresses : IncrementalElfRetained.Exact d.tables d.live
  base : ∀ r ∈ d.tables.current, ∀ k, r.source = .work k → ∀ i ∈ r.eligible,
    d.address k i = some (d.out.rewritten (r.file,i)).base
  writes : Rewritten d.out (d.patch jobs) d.scan old d.strings d.sectionAt
  keeps : Retained d.out (d.patch jobs) d.scan old new d.strings d.sectionAt

variable {d : Data} {c : Cmd} {old new : Image} {prev : Patch} {jobs : Files}

theorem Run.stable (run : Run d c old new prev jobs) (work : ∀ f, Moved old new f → f ∈ jobs)
    {r j} (mem : r ∈ d.tables.current) (src : r.source = .prior j) :
    old.input r.file = new.input r.file ∧ (old.loaded r.file ↔ new.loaded r.file) := by
  have h : ¬Moved old new r.file := fun moved => run.prior r mem j src (work _ moved)
  exact ⟨Classical.byContradiction fun ne => h (.inl ne),Classical.byContradiction fun ne => h (.inr ne)⟩

/-- The writer's physical target for a call comes from the same
work row that retained its section. In particular the address includes
the value within the section, even if the command and batch slots differ. -/
theorem Run.destination (run : Run d c old new prev jobs) {u n} (has : (d.patch jobs).has u)
    (use : (new.input u.1).uses u.2 n) :
    ∃ (k : Std.Usize) (r : Row) (a : Std.U64), (n,k) ∈ d.scan.answers ∧ d.scan.objects[k.val]? = some r.file ∧
      IncrementalElfLeads.selected d.scan old n = some r ∧
      d.address k.val r.symbol.sec.val = some a ∧
      (IncrementalElfLeads.targets d.scan old d.out.current n).val = a.val + r.symbol.value.val := by
  have active := (IncrementalElfRetained.inventory run.index run.addresses u).mp has
  obtain ⟨j,mem,eq⟩ := heard (run.reads.relocation u active n use)
  have asked := run.reads.ask u active j mem
  rw [eq] at asked
  cases hit : d.scan.answers.find? (fun x => decide (x.1 = n)) with
  | none =>
    obtain ⟨x,hx,h⟩ := List.mem_map.mp asked
    exact absurd (decide_eq_true h) (List.find?_eq_none.mp hit x hx)
  | some pair =>
    obtain ⟨key,k⟩ := pair
    have same : key = n := by simpa using List.find?_some hit
    subst key
    have answer := List.mem_of_find?_eq_some hit
    obtain ⟨r,one,slot⟩ := accepted.mp (run.elections.ran n k answer)
    have strongRow : r ∈ strong (d.scan.candidates n) := by simp [one]
    have file := run.elections.numbered n k answer r (List.mem_filter.mp strongRow).1
    rw [slot] at file
    obtain ⟨_,a,_,_,_,_,addr,sum⟩ := run.reads.placed n k answer r strongRow
    have chosen : IncrementalElfLeads.selected d.scan old n = some r := by
      simp [IncrementalElfLeads.selected,hit,file,one]
    exact ⟨k,r,a,answer,file,chosen,addr,by simp [IncrementalElfLeads.targets,chosen,sum]⟩

private theorem referencesOf (run : Run d c old new prev jobs) :
    References d.scan old new (d.patch jobs) d.strings d.sectionAt := by
  have active (u) (h : (d.patch jobs).has u) :=
    (IncrementalElfRetained.inventory run.index run.addresses u).mp h
  constructor
  · exact fun u has n use _ => run.reads.relocation u (active u has) n use
  · intro u has uses visited i n mem _ skip
    rw [walk_exact,ok.injEq] at visited
    cases visited
    obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp mem
    cases x with
    | Section => cases eq
    | Name j =>
      simp only [emit,Option.some.injEq,Use.mk.injEq] at eq
      exact absurd (eq.2.2 ▸ run.reads.ask u (active u has) j hx) skip

/-- All eleven fields, with one set of file IDs, one command, and a
single section inventory for reachability, election and call repair. -/
theorem checked (quiet : Site → Prop) (first : Full c old) (last : Full c new)
    (success : ∀ n, old.means n ≠ none) (run : Run d c old new prev jobs)
    (work : ∀ f, Moved old new f → f ∈ jobs) :
    ChangedNames.Checked c quiet old new (before d.out prev) (after d.out (d.patch jobs)) := by
  have e := run.elections
  have scan : CheckedScan d.scan old new jobs := ⟨work,e.scheduled,e.contents,e.numbered,e.ran⟩
  have ev : IncrementalElfLeads.Evidence d.scan old new jobs c (d.patch jobs) d.strings d.sectionAt :=
    ⟨scan,run.rule,first,last,success,referencesOf run⟩
  have view : IncrementalElfRetained.View d.tables d.live c new (before d.out prev)
      (after d.out (d.patch jobs)) := ⟨run.index,run.saved,run.batch,fun _ => Iff.rfl,run.noGC⟩
  exact IncrementalElfRetained.checked view run.addresses (references run.index scan run.rule last run.reads)
    work (clear scan run.rule first last success)
    (found (p := d.patch jobs) scan run.rule first last success ev.refs)
    (IncrementalElfLeads.wrote ev run.writes) (IncrementalElfLeads.stays prev run.keeps)
    (IncrementalElfLeads.reaches ev run.keeps)

#print axioms Run.stable
#print axioms Run.destination
#print axioms checked
end IncrementalElfJoined
