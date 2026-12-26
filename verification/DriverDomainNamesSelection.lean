import DriverDomainNames
import LinkReferenceSystemOrigin
import DriverFileNoFrames
import TraceCoverage

/-! Carry the reader result through selection and allowed growth. -/
namespace LinkReference.Equivalence.DriverDomainNames
open DriverGnuDomain SystemLink SystemLink.Meaning

/-- Only files with a surviving allocated section need reader provenance.
Include sections consumed before collection, in particular SFrame. -/
def Sources (r : Resolved) : Prop :=
  ∀ f n, Live.Place r f n → (Live.at' r f n).alloc = true →
    r.dropped[f]!.contains n = false →
    ∃ path b o, regular b = true ∧ ObjectFile.read path b = .ok o ∧
      r.files[f]!.sections = o.sections

theorem Sources.noneNamed {r : Resolved} (src : Sources r) {f n : Nat}
    (place : Live.Place r f n) (alloc : (Live.at' r f n).alloc = true)
    (kept : r.dropped[f]!.contains n = false) :
    Frames.named (Live.at' r f n) = false ∧ Traces.named (Live.at' r f n) = false := by
  obtain ⟨path,b,o,raw,read,same⟩ := src f n place alloc kept
  have lt := place.2
  unfold Live.at' at alloc ⊢
  rw [same] at alloc lt ⊢
  have h := absent raw read n lt
  exact ⟨h.1 alloc,h.2⟩

theorem quiet {c : Case} (src : Sources c.link.source) : TraceCoverage.quiet c = true := by
  apply (TraceCoverage.quiet_iff c).mpr
  rintro ⟨f,n⟩ mem trace
  cases dropped : c.link.source.dropped[f]!.contains n with
  | true => rfl
  | false =>
    have h := src.noneNamed ((Live.mem_places _).mp mem)
      (Bool.and_eq_true_iff.mp trace).2 dropped
    exact Bool.noConfusion (h.2.symm.trans trace)

private theorem candidate {r : Resolved} (src : Sources r) {f n : Nat}
    (cand : Live.candidate r f n = true) : Frames.named (Live.at' r f n) = false := by
  have place := Live.candidate_place cand
  simp only [Live.candidate, Bool.and_eq_true, Bool.not_eq_true'] at cand
  exact (src.noneNamed place cand.1.1 cand.2).1

private theorem fitted {xs ys : List Atom} (pairs : Choosing.Pairs Fitted xs ys)
    (none : ∀ x ∈ xs, Frames.named x.data = false) : ∀ y ∈ ys, Frames.named y.data = false := by
  induction pairs with
  | nil => simp
  | cons fit _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at none ⊢
    exact ⟨by simpa only [Frames.named, fit.name] using none.1, ih none.2⟩

/-- The final gather can be the second pass of trim. Its adaptation and
instruction edits preserve the names of the collected contributions. -/
theorem trimmed {inputs : List Input} {fate last : Fate} {index : Std.HashMap String Nat}
    {atoms : List Atom} (ok : SystemLink.trim inputs fate index = .ok (last,atoms))
    (src : Sources last.link.source) (direct : Std.HashSet Nat) :
    DriverFileNoFrames.Absent ⟨last.options,last.link,atoms.toArray,direct,[]⟩ := by
  obtain ⟨out,pairs,sel⟩ := gather_sections (trim_exact ok).1
  have none : ∀ a ∈ atoms, Frames.named a.data = false := by
    apply fitted pairs
    intro a mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    have no := candidate src (sel.files p hp).2
    rw [sel.copied p hp no]
    exact no
  intro i lt
  change i < atoms.toArray.size at lt
  change Frames.named atoms.toArray[i]!.data = false
  rw [getElem!_pos atoms.toArray i lt]
  exact none _ (List.mem_toArray.mp (Array.getElem_mem lt))


/-- Growth can add all frame tables even with no extras. Its other additions
must pass the spare-section test, which checks candidacy. -/
theorem grown {p : Selection} {extra : List Section} (src : Sources p.link.source)
    (base : DriverFileNoFrames.Absent p) (allowed : p.allows extra = true) :
    DriverFileNoFrames.Absent (p.grown extra) := by
  have spare (s : Section) (mem : s ∈ extra) : Live.candidate p.link.source s.1 s.2 = true := by
    simp only [Selection.allows, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at allowed
    rcases allowed with rfl | h
    · cases mem
    have good := List.all_eq_true.mp h.2 s mem
    simp only [Selection.spare, Option.any_eq_true, Bool.and_eq_true, and_assoc] at good
    obtain ⟨_,_,_,_,_,cand,_⟩ := good
    exact cand
  intro i lt
  rw [getElem!_pos (p.grown extra).atoms i lt]
  have m := Array.getElem_mem lt
  generalize (p.grown extra).atoms[i] = a at m ⊢
  simp only [Selection.grown, Array.mem_append, Array.mem_map, List.mem_toArray,
    List.mem_map, List.mem_append] at m
  rcases m with ⟨x,hx,rfl⟩ | ⟨s,hs,rfl⟩
  · obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hx
    have no := base j hj
    rw [getElem!_pos p.atoms j hj] at no
    simp [no]
  · apply candidate src
    rcases hs with h | h
    · obtain ⟨f,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨n,_,test⟩ := List.mem_filterMap.mp h
      split at test
      · rename_i yes
        cases test
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).2
      · contradiction
    · exact spare s h


private theorem large {b : ByteArray} (h : regular b = true) : 64 < b.size := by
  simp only [regular, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,_,lo,hi,index,_⟩ := h
  omega

/-- Recover successful reads from selection itself. The raw premise concerns
the bytes retained in the chosen files, ruling out synthetic and header-only
files. No older reader success or exception policy is needed. -/
theorem selected {disk : CoreLink.Files} {args : List String} {p : Selection}
    (asks : AsksSystemFor inv disk args p)
    (raw : ∀ file ∈ p.link.source.files, regular file.bytes = true) :
    Sources p.link.source ∧ DriverFileNoFrames.Absent p := by
  obtain ⟨_,opened,run,covers,_⟩ := asks
  unfold System.program at run
  obtain ⟨⟨_,_,_⟩,again,run⟩ := System.snap_ok.mp run
  cases opened.symm.trans again
  obtain ⟨own,_,run⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨fate,index⟩,settled,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨last,atoms⟩,trim,run⟩ := CoreLink.bind_ok.mp run
  cases run
  suffices src : Sources last.link.source from ⟨src,trimmed trim src _⟩
  obtain ⟨_,_,t⟩ := trim_exact trim
  simp only [Covers, Bool.and_eq_true, beq_iff_eq] at covers
  have machine : own.machine = .x86 := by
    rw [← covers.1,t.options]
    exact (settled_options settled).1.symm
  have come := settleNames_come machine settled
  rw [← t.files] at come
  obtain ⟨r,_,inputs⟩ := System.opened_inputs opened
  intro f n place _ _
  let file := last.link.source.files[f]!
  have mem : file ∈ last.link.source.files := by
    unfold file
    rw [getElem!_pos last.link.source.files f place.1]
    exact Array.getElem_mem _
  have reg := raw file mem
  have big := large reg
  rcases come file mem with ⟨empty,_⟩ | ⟨g,m,x86,h,tidy,like⟩
  · omega
  cases (show g = h from Except.ok.inj ((Short.tidy_x86 x86).symm.trans tidy))
  rw [like.bytes] at big reg
  rcases inputs g m with ⟨path,hide,b,_,edit⟩ | ⟨mach,text,pkg⟩
  · obtain ⟨bytes,o,_,read,rfl⟩ := System.Opened.edited edit
    obtain ⟨_,seen⟩ := ObjectFile.read_reads read
    unfold Finish.slim at big reg like
    split at big
    · simp only [ByteArray.size_extract] at big
      omega
    · rename_i full
      rw [ite_eq_right full] at reg like
      refine ⟨path,bytes,o,?_,read,?_⟩
      · unfold Finish.bound Resolved.plain at reg
        split at reg <;> split at reg <;> exact seen.bytes ▸ reg
      · unfold Finish.bound Resolved.plain at like
        split at like <;> split at like <;> exact like.sections
  · simp only [System.package, Input.objects, List.mem_singleton] at pkg
    rw [pkg] at big
    exact (Nat.not_lt_zero 64 big).elim

/-- One byte provenance obligation connects the two input checks to the
driver. A file may occur more than once. Neither the final bytes nor the
placement need to satisfy any condition for these conclusions. -/
theorem inputs {disk : CoreLink.Files} {args : List String} {p : Selection}
    (asks : AsksSystemFor inv disk args p)
    (direct : ∀ file ∈ p.link.source.files, Direct disk file.path ∧
      disk.read file.path = some file.bytes)
    {extra : List Section} (allowed : p.allows extra = true) (w : Meaning.Places) (file : Meaning.File) :
    DriverFileNoFrames.Absent (p.grown extra) ∧
      TraceCoverage.quiet ⟨p.grown extra,w,file⟩ = true := by
  have raw (o : ObjectFile) (mem : o ∈ p.link.source.files) : regular o.bytes = true := by
    obtain ⟨d,bytes⟩ := direct o mem
    obtain ⟨_,_,read,h⟩ := d.read
    cases read.symm.trans bytes
    exact h
  obtain ⟨src,base⟩ := selected asks raw
  exact ⟨grown src base allowed,quiet src⟩

#print axioms inputs
#print axioms selected
#print axioms grown
#print axioms quiet
end LinkReference.Equivalence.DriverDomainNames
