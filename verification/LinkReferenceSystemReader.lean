import LinkReferenceSystemEquivalence
import SystemLinkReader

/-! Reading a chosen object's original bytes in the unexcused part of the system claim. -/
namespace LinkReference.Equivalence
open SystemLink Relr.Elf Relr.Elf.Objects
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- The chosen file can have been tidied. Only its bytes are used here.
The conclusions about fields are for the actual result of reading those
bytes, and the size and padding conditions are those needed by ParseClaim. -/
theorem chosen_read {p : SystemLink.Meaning.Selection} {file o : ObjectFile} {path : String}
    (required : ¬ Excused p) (chosen : file ∈ p.link.source.files) (present : file.bytes.size ≠ 0)
    (read : ObjectFile.read path file.bytes = .ok o) (x86 : o.machine = .x86) :
    file.bytes.size < 2^32 ∧ (bytes file.bytes 14 ≠ 2 ∧ bytes file.bytes 15 ≠ 1) ∧
    ∃ f, readInfoAs 8 1 file.bytes = .ok f ∧ ¬ Malformed file.bytes f ∧
      SystemLink.Reader.Retained path file.bytes o f := by
  have fit : ¬ Unfit file.bytes := fun bad => required (.damaged chosen present bad)
  obtain ⟨f,old,good,same⟩ := SystemLink.Reader.retained_of_fit (bad := Malformed file.bytes) read x86 fit
  have small : ¬ 2^32 - 1 ≤ file.bytes.size := fun h => good (.huge h)
  exact ⟨by omega,⟨fun h => good (.marked (.inl h)),fun h => good (.marked (.inr h))⟩,f,old,good,same⟩

#print axioms chosen_read

/-- A header-only copy cannot be an unexcused input. Even the first
section header must fit after the ELF header. -/
private theorem full_size {p : Meaning.Selection} {file : ObjectFile}
    (required : ¬ Excused p) (chosen : file ∈ p.link.source.files) (present : file.bytes.size ≠ 0) :
    64 < file.bytes.size := by
  apply Nat.lt_of_not_ge
  intro small
  refine required (.damaged chosen present ?_)
  intro f old
  unfold readInfoAs readInfoFor at old
  dsimp only at old
  obtain ⟨_,_,old⟩ := CoreLink.bind_ok.mp old
  obtain ⟨_,check,_⟩ := CoreLink.bind_ok.mp old
  have bounds := Short.checked check
  simp only [show (8 == 4) = false from rfl,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at bounds
  obtain ⟨⟨⟨⟨pos,_⟩,start⟩,stop⟩,_⟩ := bounds
  omega

/-- Follow a nonempty chosen file back through trimming, name resolution,
COMDAT selection and tidying. The disk object can be an archive member.
The read is on the bytes *after* any wrap/export rewrites. -/
theorem selected_input {disk : CoreLink.Files} {args : List String} {p : Meaning.Selection} {file : ObjectFile}
    (asks : AsksSystem disk args p) (chosen : file ∈ p.link.source.files) (large : 64 < file.bytes.size) :
    ∃ j r raw stored hide, Hands disk args j ∧ System.Reads j r ∧ System.OnDisk disk file.path stored ∧
      (r.finish.wrap.isEmpty = true → r.finish.exports = none → hide = false → file.bytes = stored) ∧
      ObjectFile.read file.path file.bytes = .ok raw ∧ raw.machine = .x86 ∧
      Like (Finish.bound r.finish (Resolved.plain r.options raw)) file := by
  obtain ⟨hands,opened,selected,covers,_⟩ := asks
  unfold System.program at selected
  obtain ⟨⟨_,_,_⟩,again,selected⟩ := System.snap_ok.mp selected
  cases opened.symm.trans again
  obtain ⟨own,_,selected⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp selected)
  obtain ⟨⟨fate,index⟩,settled,selected⟩ := CoreLink.bind_ok.mp selected
  obtain ⟨⟨last,atoms⟩,trimmed,selected⟩ := CoreLink.bind_ok.mp selected
  cases selected
  obtain ⟨_,_,trimmed⟩ := trim_exact trimmed
  simp only [Meaning.Covers,Bool.and_eq_true,beq_iff_eq] at covers
  have machine : own.machine = .x86 := by
    rw [← covers.1,trimmed.options]
    exact (settled_options settled).1.symm
  have plain : fate.options.script = none := by
    rw [← trimmed.options]
    exact Option.isNone_iff_eq_none.mp covers.2
  have come : AllCome .x86 _ fate.link.source.files := (settleNames_come machine settled).under (fun _ => plain)
  rw [← trimmed.files] at come
  rcases come file chosen with ⟨empty,_⟩ | ⟨g,mem,x86,t,tidy,like⟩
  · omega
  unfold Tidy.run at tidy
  simp only [x86] at tidy
  cases (show g = t from Except.ok.inj tidy)
  obtain ⟨r,reads,inputs⟩ := System.opened_inputs opened
  rcases inputs g mem with ⟨name,hide,b,disk_,edit⟩ | ⟨m,text,pkg⟩
  case inr =>
    simp only [System.package,Input.objects,List.mem_singleton] at pkg
    rw [like.bytes,pkg] at large
    exact (Nat.not_lt_zero 64 large).elim
  obtain ⟨c,raw,same,read,eq⟩ := System.Opened.edited edit
  subst g
  obtain ⟨_,info⟩ := ObjectFile.read_reads read
  unfold Finish.slim at like x86
  split at like
  · have short := like.bytes
    change file.bytes = ByteArray.extract _ 0 64 at short
    rw [short,ByteArray.size_extract] at large
    omega
  · rename_i full
    rw [ite_eq_right full] at x86
    have first : file.path = name ∧ file.bytes = c ∧ raw.machine = .x86 := by
      by_cases binders : r.finish.wrapBinds.isEmpty = true <;>
        by_cases unique : r.options.unique = true <;>
        simp only [Finish.bound,Resolved.plain,binders,unique,↓reduceIte] at like x86 <;>
        exact ⟨like.path.trans info.path,like.bytes.trans info.bytes,x86⟩
    refine ⟨_,r,raw,b,hide,hands,reads,first.1.symm ▸ disk_,fun a d e => first.2.1.trans (same a d e),?_,first.2.2,?_⟩
    · rw [first.1,first.2.1]; exact read
    · exact ⟨like.path,like.bytes,like.sections,like.features,like.markers,like.stack,like.flags,like.symbols⟩

#print axioms selected_input

/-- The selected object keeps the original section array. Bindings can
change and new rows can appear, so compare the prefix after both edits. -/
structure Selected (file raw : ObjectFile) (f : FileInfo) : Prop where
  read : ObjectFile.read file.path file.bytes = .ok raw
  machine : raw.machine = .x86
  old : readInfoAs 8 1 file.bytes = .ok f
  good : ¬ Malformed file.bytes f
  retained : SystemLink.Reader.Retained file.path file.bytes raw f
  sections : file.sections = raw.sections
  features : file.features = raw.features
  markers : file.markers = raw.markers
  stack : file.execStack = raw.execStack
  flags : file.flags = raw.flags
  symbols : ∃ r : System.Reader, Like (Finish.bound r.finish (Resolved.plain r.options raw)) file

theorem selected_read {disk : CoreLink.Files} {args : List String} {p : Meaning.Selection} {file : ObjectFile}
    (asks : AsksSystem disk args p) (required : ¬ Excused p)
    (chosen : file ∈ p.link.source.files) (present : file.bytes.size ≠ 0) :
    file.bytes.size < 2^32 ∧ (bytes file.bytes 14 ≠ 2 ∧ bytes file.bytes 15 ≠ 1) ∧
    ∃ raw f, Selected file raw f := by
  obtain ⟨_,r,raw,_,_,_,_,_,_,read,x86,like⟩ := selected_input asks chosen (full_size required chosen present)
  obtain ⟨size,padding,f,old,good,kept⟩ := chosen_read required chosen present read x86
  refine ⟨size,padding,raw,f,read,x86,old,good,kept,?_,?_,?_,?_,?_,r,like⟩
  all_goals
    unfold Finish.bound Resolved.plain at like
    split at like <;> split at like <;>
      first | exact like.sections | exact like.features trivial | exact like.markers trivial | exact like.stack | exact like.flags

/-- The original code section that the sections condition of Means uses,
including all its relocations. The size/name check is the actual guard
in Case.data. Adapted atoms failing the guard keep their own data. -/
theorem selected_code {disk : CoreLink.Files} {args : List String} {p : Meaning.Selection}
    (asks : AsksSystem disk args p) (required : ¬ Excused p)
    (extra : List Meaning.Section) (w : Meaning.Places) (image : Meaning.File)
    {i : Nat} {a : Atom} {file : ObjectFile} {d : SystemLink.Contribution}
    (atom : (p.grown extra).atoms[i]? = some a) (code : a.data.code = true)
    (atFile : p.link.source.files[a.file]? = some file) (present : file.bytes.size ≠ 0)
    (section_ : file.sections[a.data.index]? = some d) (size : d.size = a.data.size) (name : d.name = a.data.name) :
    (Meaning.Case.mk (p.grown extra) w image).data i = d ∧
    ∃ raw f, Selected file raw f ∧ raw.sections[a.data.index]? = some d := by
  obtain ⟨_,_,raw,f,h⟩ := selected_read asks required (Array.mem_of_getElem? atFile) present
  refine ⟨?_,raw,f,h,by rw [← h.sections,section_]⟩
  have get {α : Type} [Inhabited α] {xs : Array α} {k : Nat} {x : α} (at_ : xs[k]? = some x) : xs[k]! = x := by
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp at_
    rw [getElem!_pos xs k lt,eq]
  have files : (p.grown extra).link.source.files = p.link.source.files := rfl
  simp only [Meaning.Case.data,Meaning.Case.link,get atom,files,get atFile,get section_,code,size,name,
    Bool.not_true,Bool.false_eq_true,ite_false,BEq.rfl,Bool.and_self,ite_true]

#print axioms selected_read
#print axioms selected_code
end LinkReference.Equivalence
