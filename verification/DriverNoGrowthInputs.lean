import DriverNoGrowth
import LinkReferenceSystemReader

/-! On the GNU path, recover the numbering from the actual reads of regular objects.
No assumption about uniqueness of path names or about the order of Bald's files. -/
namespace LinkReference.Equivalence.DriverNoGrowth
open SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (Files bind_ok)

variable {disk : Files} {args : List String} {p : Selection}

/-- Exclude linker-created storage with no input bytes. The reader supplies the section
index even when binding has changed the symbol table of the selected object. -/
theorem numbered_of_reads (asks : AsksSystem disk args p) (required : ¬ Excused p)
    (regular : ∀ file ∈ p.link.source.files, file.bytes.size ≠ 0) : Numbered p.link.source := by
  intro f n cand
  obtain ⟨hf,hn⟩ := Live.candidate_place cand
  have mem : p.link.source.files[f]! ∈ p.link.source.files := by
    rw [getElem!_pos p.link.source.files f hf]
    exact Array.getElem_mem hf
  obtain ⟨_,_,raw,info,read⟩ := selected_read asks required mem (regular _ mem)
  unfold Live.at'
  rw [read.sections] at hn ⊢
  obtain ⟨size,rows⟩ := read.retained.decoded.sections
  obtain ⟨_,_,row⟩ := rows n (size ▸ hn)
  exact row.index

/-- Recover selection directly from the command. The static x86-64 case needs
no additional restriction on entry, interpreter, or output flags. -/
theorem of_asks (asks : AsksSystem disk args p) (required : ¬ Excused p)
    (regular : ∀ file ∈ p.link.source.files, file.bytes.size ≠ 0)
    (off : p.options.gc = false) : Selected p := by
  have nums := numbered_of_reads asks required regular
  obtain ⟨_,_,run,_,_⟩ := asks
  unfold System.program at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := System.snap_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,_⟩,trimmed,run⟩ := bind_ok.mp run
  cases run
  exact gathered (trim_exact trimmed).1 off nums _

/-- Only the knowledge of the original selection remains to be supplied by the driver.
A real frame table needs knowledge about the restored bytes instead. -/
theorem chose {σ τ υ : Type} {m : Meanings σ τ υ} {x : σ} {kept : Section → Bool}
    (linked : Linked m disk args p) (gnu : m.invocation = .gnu) (required : ¬ Excused p)
    (regular : ∀ file ∈ p.link.source.files, file.bytes.size ≠ 0) (off : p.options.gc = false)
    (plain : Frameless p.link.source) (c : Chosen) (knows : m.knows x p kept) :
    Chose m disk args p (c.extra p) kept x := by
  have asks := linked.2.1
  rw [gnu] at asks
  exact (of_asks asks required regular off).chose c plain linked knows

end LinkReference.Equivalence.DriverNoGrowth
