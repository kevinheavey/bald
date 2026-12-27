import DriverRefusalReturnsSection
import DriverRefusalReturnsCollect
import DriverRefusalReturnsFile
import DriverRefusalReturnsOf
import DriverRefusalReturnsRela

/-! The diagnostic reader on two ordinary objects. The foreign table
condition concerns only sections *other* than caller section one. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose bald_undefined_collect DriverDiagLive DriverDiagnosticRoom
open bald_input_types (ObjectFile GlobalId)
open DriverProductionRefusal DriverRefusalRows DriverRefusalWeak
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
variable {σ α : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  {j : Job σ} {a : Access σ}

structure Tables (j : Job σ) (a : Access σ) : Prop where
  mask : MaskCall σ
  slots : ∀ (k : Nat) o, j.args.files.val[k]? = some o →
    ∃ gs, j.res.file_globals.val[k]? = some gs ∧
      ∀ g ∈ gs.val, (show Std.U32 from g).val < j.res.globals.val.length
  headers : ∀ o ∈ j.args.files.val, ∀ h ∈ o.sections.val, HeaderCalls j.args.debug o h
  other : ∀ (k : Nat) o, j.args.files.val[k]? = some o → ∀ sec : Std.Usize,
    sec.val < o.sections.val.length → (k ≠ 0 ∨ sec.val ≠ 1) →
      (∃ result, ObjectFile.relas_for o sec = ok result) ∧ rows a.toIteratorLaws o sec.val = []

abbrev scan (j : Job σ) (marks : Slice Bool) (b : Bool) :=
  seen j.res.globals.deref j.res.file_globals.deref j.args marks b

theorem readPair {p : BaldStage.Program α} (t : Tables j a)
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
  obtain ⟨gs,atG,valid⟩ := t.slots k o here
  apply fileReturn (gs := gs) (by rw [num]; simpa [scan,seen,alloc.vec.Vec.deref] using atG) (by change ∀ g ∈ gs.val, _ < marks.val.length; rw [size]; exact valid)
  intro sec inside found small
  obtain ⟨head,atH⟩ : ∃ head, o.sections.val[sec.val]? = some head := ⟨_,List.getElem?_eq_getElem inside⟩
  have gnu : (scan j marks b).ld_lld = false := h.strict.gnu
  obtain ⟨ordinary,unalloc,un⟩ := decisions gnu atH
    (t.headers o (List.mem_of_getElem? here) head (List.mem_of_getElem? atH)) site.allocFlag site.exclude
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
    · obtain ⟨call,nil_⟩ := t.other k o here sec inside (by omega)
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

#print axioms readPair
end LinkReference.Equivalence.DriverRefusalReturns
