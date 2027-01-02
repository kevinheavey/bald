import ClassReturns

/-! The unhinted serial parser writes exactly the header classes.
At each iteration the translated mutable borrow restores the class to
the slot of the header read by that iteration. -/

open Aeneas Aeneas.Std Result ControlFlow ParseRun
open bald_input_parse bald_input_parse.bald_input_section_classify
open bald_input_parse.bald_section_class (SectionClass)
open bald_input_parse.bald_elf_abi (Shdr)
open core.iter.adapters.enumerate core.slice.iter
namespace DriverPcItems
set_option maxHeartbeats 2000000

private abbrev Cursor := Enumerate (IterMut SectionClass)

private structure Written (xs : List Shdr) (it : Cursor) (back : Cursor → Cursor) : Prop where
  size : it.iter.slice.val.length = xs.length
  offset : it.count.val = it.iter.i
  writes : ∀ e : Cursor, e.iter.slice.val.length = xs.length →
    (back e).iter.slice.val.map ok =
    (xs.take it.iter.i).map SectionClass.of ++ (e.iter.slice.val.drop it.iter.i).map ok

private theorem write_one {xs : List Shdr} {it it' : Cursor} {back : Cursor → Cursor}
    {restore : Cursor → Option (Std.Usize × SectionClass) → Cursor}
    (inv : Written xs it back) (lt : it.iter.i < it.iter.slice.val.length)
    (still : it'.iter.slice = it.iter.slice) (next : it'.iter.i = it.iter.i + 1)
    (count : it'.count.val = it.count.val + 1)
    (put : ∀ e m y, (restore e (some (m,y))).iter.slice.val = e.iter.slice.val.set it.iter.i y)
    {h c} (at_ : xs[it.iter.i]? = some h) (call : SectionClass.of h = ok c) :
    Written xs it' (fun e => back (restore e (some (it.count,c)))) := by
  refine ⟨by rw [still]; exact inv.size,by rw [next,count,inv.offset],fun e len => ?_⟩
  have inside := lt.trans_eq inv.size
  have found := (List.getElem?_eq_some_iff.mp at_).choose_spec
  rw [inv.writes _ (by rw [put]; simp [len]),put,next,List.take_succ_eq_append_getElem inside,
    List.map_append,List.append_assoc,found,List.map_cons,call]
  have valid : it.iter.i < e.iter.slice.val.length := inside.trans_eq len.symm
  rw [List.drop_eq_getElem_cons (by simpa using valid),List.drop_set_of_lt (by omega)]
  simp

variable {σ : Type} [Foreign σ]

private theorem step {a b slots tables e compact lz nm sections names lengths hints sum} {it : Cursor} {back}
    (inv : Written (Slice.val sections) it back) :
    Every (classify_range_loop.body (σ := σ) a b false slots tables e compact lz 0#usize nm sections names lengths it back none hints sum)
      (fun z => match z with
        | .done r => ∀ s, r.1 = .Ok s → sections.val.map SectionClass.of = r.2.2.iter.slice.val.map ok
        | .cont y => Written sections.val y.1 y.2.1 ∧ y.2.2.1 = none ∧
          sections.val.length - y.1.iter.i < sections.val.length - it.iter.i) := by
  unfold classify_range_loop.body
  refine Every.step fun p took => ?_
  obtain ⟨o,it',restore⟩ := p
  obtain ⟨rfl,over,still,none_⟩ | ⟨x,rfl,lt,still,next,count,put⟩ := slot_step took
  · refine Every.value ?_
    intro _ _
    dsimp only
    rw [none_,inv.writes _ (by rw [still]; exact inv.size),still,
      List.take_of_length_le (inv.size.symm.trans_le over),List.drop_eq_nil_of_le over]
    simp
  dsimp only [Std.uncurry]
  refine Every.step fun index shift => Every.step fun h read => Every.step fun _ _ => ?_
  have position : index.val = it.iter.i := by
    rw [← inv.offset]
    have add : index.val = (0#usize).val + it.count.val := by
      have fits : it.count.val < it.iter.slice.val.length := by rw [inv.offset]; exact lt
      sum shift under it.iter.slice.len
    simpa using add
  have found := at_ok read
  rw [position] at found
  have wrote {c} (call : SectionClass.of h = ok c) := write_one inv lt still next count put found call
  have smaller : sections.val.length - it'.iter.i < sections.val.length - it.iter.i := by
    rw [next,← inv.size]
    omega
  simp only [Bool.false_eq_true,ite_false,Aeneas.Std.bind_ok]
  repeat' first
    | with_reducible refine Every.value ?_
    | (with_reducible_and_instances refine Every.next (Q := fun r : Summary × Cursor × Back =>
          r.2.1 = it' ∧ r.2.2 = (fun w e => restore e (some (it.count,w)))) ?_ ?_
       rotate_left
       rintro ⟨_,_,_⟩ ⟨rfl,rfl⟩)
    | (with_reducible_and_instances refine Every.next (Q := fun r : Summary × Back =>
          r.2 = (fun w e => restore e (some (it.count,w)))) ?_ ?_
       rotate_left
       rintro ⟨_,_⟩ rfl)
    | with_reducible_and_instances refine Every.step fun _ _ => ?_
    | with_reducible_and_instances refine Every.either (fun _ => ?_) (fun _ => ?_)
    | dsimp only [Aeneas.Std.uncurry]
  all_goals first
    | exact ⟨rfl,rfl⟩
    | exact ⟨wrote ‹_›,rfl,smaller⟩
    | exact fun _ => nofun

theorem range_column {q : Inputs (σ := σ)} {initial : Slice SectionClass} {hints out hs s}
    (unhinted : q.hinter = none) (off : q.gc_names = false)
    (size : initial.val.length = q.names.sections.val.length)
    (run : classify_range (σ := σ) q 0#usize initial hints = ok (.Ok s,out,hs)) :
    q.names.sections.val.map SectionClass.of = out.val.map ok := by
  unfold classify_range at run
  peel run with summary fresh
  peel run with im opened
  cases same opened
  peel run with it counted
  cases same counted
  peel run with r body
  obtain ⟨res,hints',cursor⟩ := r
  cases same run
  rw [off,unhinted] at body
  unfold classify_range_loop at body
  refine loop_ok (fun p => Written q.names.sections.val p.1 p.2.1 ∧ p.2.2.1 = none)
    (fun p => q.names.sections.val.length - p.1.iter.i)
    (fun z => ∀ summary, z.1 = .Ok summary → q.names.sections.val.map SectionClass.of = z.2.2.iter.slice.val.map ok)
    ?_ ?_ _ _ ⟨⟨size,rfl,fun e _ => by simp⟩,rfl⟩ body s rfl
  · rintro ⟨it,back,o,hs,sm⟩ y ⟨inv,rfl⟩ one
    obtain ⟨written,hint,smaller⟩ := step inv _ one
    exact ⟨⟨written,hint⟩,smaller⟩
  · rintro ⟨it,back,o,hs,sm⟩ z ⟨inv,rfl⟩ one
    exact step inv _ one

variable [Calls σ]

private theorem serial {n : Std.Usize} {o} (small : n.val < 8192) (run : chunk_len (σ := σ) n = ok o) :
    o = none := by
  have below : ¬ n ≥ PARALLEL_SECTIONS := by
    unfold PARALLEL_SECTIONS
    exact Nat.not_le_of_lt small
  unfold chunk_len at run
  peel run with threads read
  rw [ite_eq_right below] at run
  peel run with b selected
  cases same selected
  simpa [core.bool.Bool.then] using run.symm

private theorem serial_column {q : Inputs (σ := σ)} {par} {initial : Slice SectionClass} {hints out hs s}
    (unhinted : q.hinter = none) (off : q.gc_names = false)
    (size : initial.val.length = q.names.sections.val.length)
    (small : q.names.sections.val.length < 8192)
    (run : classify (σ := σ) par q initial hints = ok (.Ok s,out,hs)) :
    q.names.sections.val.map SectionClass.of = out.val.map ok := by
  unfold classify at run
  peel run with b test
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with a _ignored
    peel run with err _ignored
    simp at run
  peel run with count _ignored
  peel run with b _ignored
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with a _ignored
    peel run with err _ignored
    simp at run
  peel run with o chunk
  cases serial (n := initial.len) (by change initial.val.length < _; rwa [size]) chunk
  exact range_column unhinted off size run

open bald_input_storage (LinkStorage)

/-- Below the parallel threshold the actual parser selects the serial
range. A successful unhinted, unrewritten classification with gc names
disabled delivers the whole class column in header order. -/
theorem classified {par} {storage : LinkStorage (σ := σ)} {q : Object (σ := σ)} {c}
    (small : q.names.sections.val.length < 8192)
    (unhinted : LinkStorage.section_hinter storage = ok none)
    (off : LinkStorage.gc_names_enabled storage = ok false)
    (unrewritten : q.has_rewrites = false)
    (run : classify_object (σ := σ) par storage q = ok (.Ok c)) :
    q.names.sections.val.map SectionClass.of = c.classes.val.map ok := by
  unfold classify_object at run
  peel run with sc _ignored
  peel run with classes made
  have size : classes.val.length = q.names.sections.val.length := by
    unfold LinkStorage.slice at made
    rw [← same made]; simp
  peel run with hinter hints
  cases same (unhinted.symm.trans hints)
  peel run with hs _ignored
  peel run with gc enabled
  cases same (off.symm.trans enabled)
  peel run with r ran
  obtain ⟨res,cs,hs'⟩ := r
  peel run with cf go
  obtain ⟨s,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · simp only [unrewritten,Bool.false_eq_true,ite_false] at run
    peel run with p from_
    cases same from_
    peel run with links _ignored
    cases same run
    exact serial_column rfl rfl size small ran
  · exact (residual run).elim

/-- Discharge classify_object success too, with the catalog's foreign
return contracts, a readable relocation table and no bad link order. -/
theorem classify_success [Quiet σ] [QuietTables σ] [QuietClasses σ]
    (par : bald_par.Par) {storage : LinkStorage (σ := σ)} {q : Object (σ := σ)}
    (small : q.names.sections.val.length < 8192)
    (unhinted : LinkStorage.section_hinter storage = ok none)
    (off : LinkStorage.gc_names_enabled storage = ok false)
    (unrewritten : q.has_rewrites = false) (ordered : ¬ Unordered q.names.sections)
    (tables : ∀ i : Std.Usize, i.val < q.names.sections.val.length →
      ParseReturns.Returns (bald_input_relocations.RelaTables.get q.relas i))
    (lengths : q.names.lengths.val.length = q.names.sections.val.length) :
    ∃ c, classify_object (σ := σ) par storage q = ok (.Ok c) ∧
      q.names.sections.val.map SectionClass.of = c.classes.val.map ok := by
  obtain ⟨r,run⟩ := classify_returns (par := par) (storage := storage) (q := q) tables lengths
  cases r with
  | Err e => exact (ordered ((classify_tells _ run).1 e rfl)).elim
  | Ok c => exact ⟨c,run,classified small unhinted off unrewritten run⟩

#print axioms range_column
#print axioms classified
#print axioms classify_success
end DriverPcItems
