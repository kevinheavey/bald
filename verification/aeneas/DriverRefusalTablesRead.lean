import DriverRefusalTablesHeaders

/-! Two interfaces for the very same job. The old Tables interface
requires total foreign functions even for calls the implementation skips.
The guarded read uses only the actually reached header tests. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalTables
open bald_undefined_diagnose bald_undefined_collect DriverDiagLive DriverDiagnosticRoom
open bald_input_types (ObjectFile)
open DriverProductionRefusal DriverRefusalRows DriverRefusalReturns
open DriverRefusalWeak (ResultForPair Boundary)
open DriverReadJoin (Reader)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {σ α ρ : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {r : Reader ρ α} {j : Job σ} {p : BaldStage.Program α} {a : Access σ}

/-- Neither diagnostic results nor file-global indices are hypotheses. -/
structure InputsFor (r : Reader ρ α) (p : BaldStage.Program α) (a : Access σ) (j : Job σ) : Prop where
  reached : DriverRefusalJoined.Seen r p.files
  parsed : ParsedFiles r p.files
  handoff : Handoff r a p j
  pair : ResultForPair p j
  allocated : Allocated p
  adapter : Adapter σ
  structural : Structural σ

/-- Additional foreign totality needed only to apply the original
HeaderCalls. In particular section_disposition_in has a debug assertion
against calling it on structural types. Do not require this in the
guarded production proof below. -/
structure Total (j : Job σ) : Prop where
  test : ∀ t : Std.U32, ∃ b, bald_layout_bin_names.name_irrelevant_type (σ := σ) t = ok b
  disposition : ∀ o ∈ j.args.files.val, ∀ h ∈ o.sections.val, ∀ s,
    ObjectFile.section_name o h = ok s →
      ∃ kind, bald_layout_bin_names.section_disposition (σ := σ) h s j.args.debug false = ok kind

theorem tables (t : InputsFor r p a j) (foreign : Total j) : DriverRefusalReturns.Tables j a where
  mask := mask t.adapter
  slots := slots t.reached t.handoff.same t.allocated t.pair
  other := other t.parsed t.handoff
  headers o mem h atH := by
    obtain ⟨s,call,valid,plain⟩ := names t.parsed t.handoff mem atH
    exact ⟨foreign.test _,s,call,foreign.disposition _ mem _ atH s call,false,valid,plain⟩

theorem viaReadPair (t : InputsFor r p a j) (foreign : Total j)
    (marks : Slice Bool) (b : Bool) (size : marks.val.length = j.res.globals.val.length)
    (k : Nat) (o : ObjectFile (σ := σ)) (here : j.args.files.val[k]? = some o) :
    ∃ out, file_references (scan j marks b) (true,none) (numbered k) o = ok out := by
  obtain ⟨h,⟨_,same⟩,_⟩ := DriverRefusalJoined.localRow t.reached t.handoff t.pair
  exact DriverRefusalReturns.readPair (tables t foreign) h same marks b size k o here

/-- Specialize the file walk of DriverRefusalReturns.readPair at its
section step. In contrast to HeaderCalls, guards never evaluates the
name disposition of the null, string, symbol or relocation tables. -/
theorem guardedRead (t : InputsFor r p a j)
    (h : Boundary j 0 2) {site : PC32 h.ref (rows a.toIteratorLaws)}
    (same : DriverRefusalJoined.SameSite p a h.ref site)
    (marks : Slice Bool) (b : Bool) (size : marks.val.length = j.res.globals.val.length)
    (k : Nat) (o : ObjectFile (σ := σ)) (here : j.args.files.val[k]? = some o) :
    ∃ out, file_references (scan j marks b) (true,none) (numbered k) o = ok out := by
  have num : (numbered k).val = k := by
    have := (List.getElem?_eq_some_iff.mp here).1
    have := j.args.files.property
    change (BitVec.ofNat _ k).toNat = k
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by scalar_tac)]
  obtain ⟨gs,atG,valid⟩ := slots t.reached t.handoff.same t.allocated t.pair k o here
  apply fileReturn (gs := gs) (by rw [num]; simpa [scan,seen,alloc.vec.Vec.deref] using atG) (by change ∀ g ∈ gs.val, _ < marks.val.length; rw [size]; exact valid)
  intro sec inside found small
  obtain ⟨head,atH⟩ : ∃ head, o.sections.val[sec.val]? = some head := ⟨_,List.getElem?_eq_getElem inside⟩
  have gnu : (scan j marks b).ld_lld = false := h.strict.gnu
  obtain ⟨ordinary,unalloc,un⟩ := guards t.reached t.parsed t.handoff t.structural
    gnu (List.mem_of_getElem? here) atH
  obtain ⟨drop,disc⟩ := discard (scan j marks b).discarded (numbered k) sec
  let rs := rows a.toIteratorLaws o sec.val
  have data : (∃ result, ObjectFile.relas_for o sec = ok result) ∧ rs.length ≤ 1 ∧
      ∀ r ∈ rs, ∃ g, candidate_of (scan j marks b) (numbered k) o r = ok g := by
    by_cases main : k = 0 ∧ sec.val = 1
    · obtain ⟨rfl,one⟩ := main
      have src := h.ref.source.atFile
      rw [h.file,here] at src
      have eq : o = h.ref.source.obj := Option.some.inj src
      subst o
      obtain ⟨_,_,pos,rel,_,⟨_,_,_,_,_,_,code,raw⟩,_⟩ := same
      have index : sec = site.sec := UScalar.eq_of_val_eq (by rw [one,pos];rfl)
      obtain ⟨table,read⟩ := site.available
      have singleton : rs = [site.relocation] := by
        unfold rs
        rw [one,← raw,code,rel];rfl
      rw [singleton]
      refine ⟨⟨_,by rw [index]; exact read⟩,by simp,?_⟩
      intro r mem
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨_,_,run⟩ := candidateOf site h.strict.gnu marks b size (file := numbered 0)
        (by rw [h.file];rfl)
      exact ⟨_,run⟩
    · obtain ⟨call,nil_⟩ := other t.parsed t.handoff k o here sec inside (by omega)
      exact ⟨call,by simp [rs,nil_]⟩
  obtain ⟨⟨result,call⟩,few,names⟩ := data
  have capacity := o.sections.property
  have room : usesCount found + rs.length ≤ Std.Usize.max := by
    unfold usesCount
    omega
  have run (dead : Bool) : ∃ out, (match result with
      | .Ok table => relocated_references (scan j marks b) (numbered k,o) (sec,dead,true) table found
      | .Err _ => ok found) = ok out ∧ usesCount out ≤ sec.val + 1 := by
    cases result with
    | Err => exact ⟨found,rfl,by unfold usesCount;omega⟩
    | Ok table =>
      obtain ⟨out,ran,limit⟩ := relocated (rs := rs) gnu ordinary call (reads a.toIteratorLaws call) names dead found room
      exact ⟨out,ran,by unfold usesCount at *;omega⟩
  unfold section_references
  simp only [uncurry]
  rw [un,bind_ok]
  cases unalloc
  · simp only [Bool.false_eq_true,ite_false,disc,bind_ok,call]
    exact run drop
  · simp only [ite_true,bind_ok,call]
    split
    · exact run true
    · exact ⟨found,rfl,by omega⟩

#print axioms tables
#print axioms viaReadPair
#print axioms guardedRead
end LinkReference.Equivalence.DriverRefusalTables
