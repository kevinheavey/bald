import IncrementalElfWrittenApply

/-! The semantic view reads the slot and plain body from the delivered
file. A retained caller is tied to its old bytes and one kept extent.
Its target ledger records the pinned entry, not the promoted body. -/
open Aeneas Aeneas.Std Result IncrementalElf
open IncrementalElfNames IncrementalElfJoined
open IncrementalElfLeads (Matches Fixed Applied selected Entry Body)
namespace IncrementalElfWritten

def read (file : ByteArray) (off count : Nat) : List Std.U8 :=
  List.ofFn fun i : Fin count => ⟨((bytes file (off + i.val)).getD 0).toBitVec⟩

theorem read_exact {file off} {xs : List Std.U8} (h : At file off (xs.map Moving.decode)) :
    read file off xs.length = xs := by
  unfold read
  apply List.ext_getElem
  · simp
  intro i _ hi
  rw [List.getElem_ofFn]
  simp only [h i (by simpa using hi),List.getElem?_map,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some]
  rfl

/-- A retained buffer lives at the same file offset as before. -/
structure SavedCall (j : Job) (calls : IncrementalElfLeads.Calls) (n : Spelling) (p : Piece) : Prop where
  kept : p ∈ j.kept
  pc : p.address = calls.base.val
  reads : n ∈ p.source.reads
  extent : p.stop = p.start + calls.bytes.val.length
  old : At (Moving.file j.image) p.start (calls.bytes.val.map Moving.decode)
  stamp : ∀ s ∈ j.new.stamp, p.stop ≤ s.start ∨ s.stop ≤ p.start
  outside : ∀ i, p.Has i → ∀ r ∈ j.gone, ¬r.Has i

variable {j : Job} {q : Moving.Queue} {d : Data} {c : Cmd} {old new : Image} {prev : Patch} {jobs : Files}

theorem retainedBytes (h : Prepared j) (out : Output j q)
    {calls n p} (s : SavedCall j calls n p) :
    At (j.result q) p.start (calls.bytes.val.map Moving.decode) := by
  intro i hi
  have bound := s.extent
  have lt := hi
  rw [List.length_map] at lt
  have hit : p.Has (p.start + i) := ⟨by omega,by omega⟩
  rw [out.untouched _ (s.outside _ hit) _ _]
  · exact s.old i hi
  · intro r hr
    have apart := (h.free.stays p s.kept r hr).1
    unfold ReplacedLink.Placed.Has
    omega
  · intro stamp mem
    have apart := s.stamp stamp mem
    omega

/-- Work and saved rows are indexed independently. Only promoted
calls in unchanged sections are admitted in this fragment. -/
structure Inputs (d : Data) (c : Cmd) (old new : Image) (prev : Patch) (jobs : Files) : Prop where
  elections : Elections d.scan old new jobs
  rule : Ordinary c d.scan.files
  reads : Reads d new
  oldOrder : d.tables.old.map (·.file) = ordered d.scan old
  newOrder : d.tables.current.map (·.file) = ordered d.scan new
  index : IncrementalElfRetained.Indexed d.tables
  saved : ∀ u, prev.has u ↔ ∃ obj ∈ d.tables.old, obj.contains u
  batch : ∀ obj ∈ d.tables.batch, obj.file ∈ jobs
  prior : ∀ r ∈ d.tables.current, ∀ k, r.source = .prior k → r.file ∉ jobs
  noGC : ∀ u, c.root new.means new.said u ↔ IncrementalElfRetained.Active d.tables u
  addresses : IncrementalElfRetained.Exact d.tables d.live
  base : ∀ r ∈ d.tables.current, ∀ k, r.source = .work k → ∀ i ∈ r.eligible,
    d.address k i = some (d.out.rewritten (r.file,i)).base

structure View (j : Job) (q : Moving.Queue) (d : Data) (old new : Image) (jobs : Files) : Prop where
  ledger : Ledger j d.out.entry
  jump : d.out.current.jumps j.pc.val = some (read (j.result q) j.slot.start (j.slot.stop - j.slot.start))
  plain : ∀ u, (d.patch jobs).has u → u.1 ∈ jobs →
    Matches (d.out.rewritten u) d.strings u (d.sectionAt u) ∧
    (d.sectionAt u).relas.val = [] ∧ (d.out.rewritten u).base.val = j.body.address ∧
    (d.out.rewritten u).bytes.val.map Moving.decode = j.body.source.bytes
  picked : ∀ n r, selected d.scan old n = some r →
    d.out.current.bodies = [r] ∧ d.out.current.address r = j.target ∧
    j.target.val = j.body.address + r.symbol.value.val ∧ r.symbol.value.val < j.body.source.bytes.length ∧
    d.out.current.jumps j.target.val = none
  original : ∀ u, (d.patch jobs).has u → u.1 ∉ jobs →
    Matches (d.out.original u) d.strings u (d.sectionAt u) ∧ Fixed Applied (d.out.original u) d.out.entry
  oldUse : ∀ u n, (d.patch jobs).has u → u.1 ∉ jobs → (new.input u.1).uses u.2 n →
    ChangedNames.Touched old new n ∧ d.out.entry n = j.pc ∧ ∃ p, SavedCall j (d.out.original u) n p

theorem slot (h : Prepared j) (out : Output j q) :
    read (j.result q) j.slot.start (j.slot.stop - j.slot.start) = j.code.val := by
  have live := (h.plan.live j.slot (by simp [Job.fresh])).2.2
  have stored := out.fresh j.slot (by simp [Job.fresh])
  rw [h.payload] at stored live
  rw [live,List.length_map,Nat.add_sub_cancel_left]
  exact read_exact stored

theorem body (v : View j q d old new jobs) {n r} (sel : selected d.scan old n = some r) :
    Body d.out.current r := by
  obtain ⟨rows,addr,_,_,direct⟩ := v.picked n r sel
  exact ⟨by simp [rows],fun x hx _ => by rw [rows] at hx; rw [List.mem_singleton.mp hx],
    by rw [addr,direct]⟩

theorem joined (h : Prepared j) (out : Output j q)
    (inputs : Inputs d c old new prev jobs) (v : View j q d old new jobs) :
    Run d c old new prev jobs := by
  refine ⟨inputs.elections,inputs.rule,inputs.reads,inputs.oldOrder,inputs.newOrder,inputs.index,
    inputs.saved,inputs.batch,inputs.prior,inputs.noGC,inputs.addresses,inputs.base,?_,?_⟩
  · refine ⟨fun u has job => (v.plain u has job).1,?_,fun _ _ => body v⟩
    intro u has job
    obtain ⟨match_,empty,_,_⟩ := v.plain u has job
    refine ⟨(d.out.rewritten u).bytes,?_⟩
    rw [match_.2.2,empty]
    exact .nil
  · refine ⟨fun u has left => (v.original u has left).2,fun u has left => (v.original u has left).1,?_,?_⟩
    · intro u n r has left use _ sel
      have pc := (v.oldUse u n has left use).2.1
      have addr := (v.picked n r sel).2.1
      refine ⟨body v sel,?_⟩
      rw [pc]
      exact .moved (by rw [addr]; exact out.made) (by rw [v.jump,slot h out])
    · intro u n has left use quiet
      exact absurd (v.oldUse u n has left use).1 quiet

/-- Every retained use is still encoded in the delivered file. The
preserved ledger address leads through the written slot to an actual
byte of the selected function, for every occurrence of the spelling. -/
theorem delivered (h : Prepared j) (out : Output j q)
    (inputs : Inputs d c old new prev jobs) (v : View j q d old new jobs)
    {u n} (has : (d.patch jobs).has u) (left : u.1 ∉ jobs) (use : (new.input u.1).uses u.2 n) :
    let calls := d.out.original u
    ∃ (p : Piece) (r : Row), p ∈ j.kept ∧ selected d.scan old n = some r ∧
      read (j.result q) p.start calls.bytes.val.length = calls.bytes.val ∧
      j.new.names n = j.pc.val ∧
      IncrementalElfLeads.jump (j.new.names n) (read (j.result q) j.slot.start (j.slot.stop - j.slot.start)) =
        some (j.body.address + r.symbol.value.val) ∧
      bytes (j.result q) (j.body.start + r.symbol.value.val) = j.body.source.bytes[r.symbol.value.val]? ∧
      IncrementalElfLeads.observe d.out.current calls n =
        List.replicate (calls.named n).length (some r.place) := by
  have run := joined h out inputs v
  obtain ⟨_,r,_,_,_,sel,_⟩ := run.destination has use
  obtain ⟨touch,pc,p,s⟩ := v.oldUse u n has left use
  have addr := (v.ledger p s.kept n s.reads).2.trans (congrArg UScalar.val pc)
  obtain ⟨_,_,target,lt,_⟩ := v.picked n r sel
  obtain ⟨present,entry⟩ := run.keeps.redirect u n r has left use touch sel
  refine ⟨p,r,s.kept,sel,read_exact (retainedBytes h out s),addr,?_,
    out.fresh j.body List.mem_cons_self _ lt,?_⟩
  · rw [addr,slot h out,← target]
    exact IncrementalElfLeads.forwarded out.made
  · exact IncrementalElfLeads.agreement (n := n) IncrementalElfLeads.exact_fixup
      (v.original u has left).2 present entry

#print axioms delivered
#print axioms read_exact
#print axioms retainedBytes
#print axioms slot
#print axioms body
#print axioms joined
end IncrementalElfWritten
