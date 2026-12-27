import DriverTraceFlags
import LinkReferenceSystemReader
import ImageStageJoin

/-! Carry the same input row through collection, adaptation and edits.
The regularity check concerns only the selected file behind this atom. -/
namespace LinkReference.Equivalence.DriverTraceFlags
open DriverGnuDomain SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (bind_ok)

private theorem beforeEdit {xs ys : List Atom} {a : Atom}
    (pairs : Choosing.Pairs Fitted xs ys) (mem : a ∈ ys) : ∃ b ∈ xs, Fitted b a := by
  induction pairs with
  | nil => cases mem
  | cons fit _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,List.mem_cons_self,fit⟩
    obtain ⟨b,h,f⟩ := ih later
    exact ⟨b,List.mem_cons_of_mem _ h,f⟩

private def Origin (r : Resolved) (a : Atom) : Prop :=
  ∃ n, Live.candidate r a.file n = true ∧ a.data.index = (Live.at' r a.file n).index ∧
    a.data.flags = (Live.at' r a.file n).flags

private theorem gathered {fate : Fate} {index : Std.HashMap String Nat} {atoms : List Atom}
    (ok : gather fate index = .ok atoms) {a : Atom} (mem : a ∈ atoms) :
    Origin fate.link.source a := by
  obtain ⟨out,pairs,sel⟩ := gather_sections ok
  obtain ⟨old,hb,fit⟩ := beforeEdit pairs mem
  obtain ⟨⟨⟨f,n⟩,b⟩,listed,rfl⟩ := List.mem_map.mp hb
  obtain ⟨file,cand⟩ := sel.files _ listed
  have eq : a.file = f := fit.file.trans file
  refine ⟨n,?_⟩
  rw [eq,fit.index,fit.flags]
  refine ⟨cand,?_⟩
  cases frame : Frames.named (Live.at' fate.link.source f n) with
  | false =>
    have copy : b.data = Live.at' fate.link.source f n := sel.copied _ listed frame
    exact ⟨congrArg SystemLink.Contribution.index copy,congrArg SystemLink.Contribution.flags copy⟩
  | true =>
    obtain ⟨_,_,_,_,_,same,_⟩ := sel.frames _ _ (Live.candidate_place cand) cand frame
    rw [same b listed]
    exact ⟨rfl,rfl⟩

variable {disk : CoreLink.Files} {args : List String} {p : Selection} {a : Atom}

private theorem origin {invocation : Invocation} (ask : AsksSystemFor invocation disk args p)
    (mem : a ∈ p.atoms) : Origin p.link.source a := by
  obtain ⟨_,_,run,_,_⟩ := ask
  unfold System.program at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := System.snap_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,_⟩,trimmed,run⟩ := bind_ok.mp run
  cases run
  exact gathered (trim_exact trimmed).1 (List.mem_toArray.mp mem)

/-- Neither the adapted atom nor the layout's choice of original code
can introduce TLS or merging. The frame test remains independent. -/
theorem retained (ask : AsksSystem disk args p) (required : ¬ Excused p)
    (mem : a ∈ p.atoms) (reg : regular p.link.source.files[a.file]!.bytes = true) :
    let d := Slots.source p a
    a.data.flags = word p.link.source.files[a.file]!.bytes a.data.index ∧
    d.flags = a.data.flags ∧ d.tls = false ∧ Case.mergeable d = false ∧
    whole d = !Frames.named d := by
  obtain ⟨n,cand,idx,flags⟩ := origin ask mem
  obtain ⟨hf,hn⟩ := Live.candidate_place cand
  have file : p.link.source.files[a.file]! ∈ p.link.source.files := by
    rw [getElem!_pos p.link.source.files a.file hf]
    exact Array.getElem_mem hf
  have present : p.link.source.files[a.file]!.bytes.size ≠ 0 := by
    have h := reg
    simp only [regular,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at h
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 64) h.1)
  obtain ⟨_,_,raw,_,sel⟩ := selected_read ask required file present
  have slot : raw.sections[n]? = some (Live.at' p.link.source a.file n) := by
    rw [← sel.sections,Array.getElem?_eq_getElem hn]
    unfold Live.at'
    rw [getElem!_pos p.link.source.files[a.file]!.sections n hn]
  obtain ⟨num,rawFlags,tls,flat⟩ := readFlags reg sel.read slot
  have pos := idx.trans num
  have source : (Slots.source p a).flags = a.data.flags := by
    unfold Slots.source
    dsimp only
    split
    · rw [pos]
      exact flags.symm
    · rfl
  have same := source.trans flags
  have unmerged : Case.mergeable (Slots.source p a) = false := by
    unfold Case.mergeable
    rw [same]
    exact flat
  refine ⟨by rw [pos]; exact flags.trans rawFlags,source,?_,unmerged,?_⟩
  · unfold SystemLink.Contribution.tls
    rw [same]
    exact tls
  · simp [whole,unmerged]

/-- Supply the whole-section premise for placement and the thread bit
of the corresponding layout part without assuming a successful layout. -/
theorem placed_of_kept (ask : AsksSystem disk args p) (required : ¬ Excused p)
    {i : Nat} (hi : i < p.atoms.size)
    (reg : regular p.link.source.files[p.atoms[i]!.file]!.bytes = true)
    (plain : Frames.named (Slots.source p p.atoms[i]!) = false)
    {kept : Meaning.Section → Bool} (keep : kept (p.atoms[i]!.file,p.atoms[i]!.data.index) = true) :
    i ∈ placed p kept ∧ (LayoutPart.of p i).thread = false ∧
      ∀ w image, Case.whole ((Case.mk p w image).data i) = true := by
  have mem : p.atoms[i]! ∈ p.atoms := by
    rw [getElem!_pos p.atoms i hi]
    exact Array.getElem_mem hi
  obtain ⟨_,_,tls,_,part⟩ := retained ask required mem reg
  rw [plain] at part
  refine ⟨mem_placed.mpr ⟨hi,keep,part⟩,tls,?_⟩
  intro w image
  rw [data_source]
  exact part

#print axioms retained
#print axioms placed_of_kept

end LinkReference.Equivalence.DriverTraceFlags
