import FrameTaken

/-! Bald writes equal headers of several inputs once. The one in the output is then the header of each of these inputs, not only of the one that it was taken from. -/
open Aeneas Aeneas.Std Result
open bald_output_eh_record
open SystemLink.Meaning (Case)
open FrameBody (Frag)
open FrameCopied (Leads)
open FrameTaken
namespace FrameTwins
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Relocation `x` of input `i` in the record at `a` does the same as `y` of input `j` in the record at `b`: the same place in the record, type and addend, and the
same symbol. This is what Bald's key has for a relocation. -/
structure Alike (cs : Case) (i a : Nat) (x : SystemLink.Reloc) (j b : Nat) (y : SystemLink.Reloc) : Prop where
  place : x.offset-a = y.offset-b
  code : x.code = y.code
  addend : x.addend = y.addend
  symbol : cs.link.key cs.program.atoms[i]!.file x.symbol = cs.link.key cs.program.atoms[j]!.file y.symbol

/-- The records `r` of input `i` and `t` of input `j` say the same. -/
structure Twin (cs : Case) (i : Nat) (r : SystemLink.Frames.Record) (j : Nat) (t : SystemLink.Frames.Record) : Prop where
  size : r.size = t.size
  bytes : ∀ q < r.size, Relr.Elf.bytes (cs.data i).data (r.start+q) = Relr.Elf.bytes (cs.data j).data (t.start+q)
  relocs : List.Forall₂ (fun x y => Alike cs i r.start x j t.start y) r.relocs.toList t.relocs.toList
  inside : ∀ x ∈ r.relocs, r.start ≤ x.offset

theorem Twin.left {cs : Case} {i j : Nat} {r t : SystemLink.Frames.Record} (w : Twin cs i r j t) {x : SystemLink.Reloc} (m : x ∈ r.relocs) :
    ∃ y ∈ t.relocs, Alike cs i r.start x j t.start y := by
  obtain ⟨n,h,rfl⟩ := List.mem_iff_getElem.mp (Array.mem_def.mp m)
  have h' := w.relocs.length_eq ▸ h
  exact ⟨_,Array.mem_def.mpr (List.getElem_mem h'),by simpa using (List.forall₂_iff_get.mp w.relocs).2 n h h'⟩

theorem Twin.right {cs : Case} {i j : Nat} {r t : SystemLink.Frames.Record} (w : Twin cs i r j t) {y : SystemLink.Reloc} (m : y ∈ t.relocs) :
    ∃ x ∈ r.relocs, Alike cs i r.start x j t.start y := by
  obtain ⟨n,h,rfl⟩ := List.mem_iff_getElem.mp (Array.mem_def.mp m)
  have h' := w.relocs.length_eq ▸ h
  exact ⟨_,Array.mem_def.mpr (List.getElem_mem h'),by simpa using (List.forall₂_iff_get.mp w.relocs).2 n h' h⟩

theorem leads {cs : Case} {i a j b : Nat} {x y : SystemLink.Reloc} (s : Alike cs i a x j b y) {kind value addend symbol}
    (l : Leads cs j y kind value addend symbol) : Leads cs i x kind value addend symbol :=
  ⟨s.code ▸ l.means,s.addend ▸ l.value,l.small,by have f := l.fits; rcases l.means.known with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rw [s.symbol] <;> exact f,
    by
      have f := l.stands
      rcases l.means.known with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · show cs.stands _ symbol x.addend (false || cs.plan.kind _ != 3) = true
        rw [s.symbol,s.addend]; exact f
      · show cs.stands _ symbol x.addend (true || cs.plan.kind _ != 3) = true
        rw [s.symbol,s.addend]; exact f⟩

theorem taken {cs : Case} {c : FragContext (σ := σ)} {base i j : Nat} {f : Frag} {r t : SystemLink.Frames.Record} {d : Data σ} (w : Twin cs i r j t)
    (own : Taken cs c base j f t d) : Taken cs c base i f r d where
  here := own.here
  planned := own.planned
  alone := own.alone
  behind := own.behind
  sized := own.sized.trans w.size.symm
  long_ := by rw [w.size]; exact own.long_
  length := by rw [w.size]; exact own.length
  input q h := (w.bytes q (by have := own.sized; have := w.size; omega)).trans (own.input q h)
  address := own.address
  room := by rw [w.size]; exact own.room
  references x m := by
    obtain ⟨y,my,s⟩ := w.left m
    obtain ⟨low,high,kind,n,row,at_,value,addend,symbol,is,offset,plan,l⟩ := own.references y my
    have := s.place
    have := w.size
    have := w.inside x m
    exact ⟨this,by omega,kind,n,row,at_,value,addend,symbol,is,by omega,plan,leads s l⟩
  none_else n row is k at_ v a plan := by
    obtain ⟨y,my,offset,means⟩ := own.none_else n row is k at_ v a plan
    obtain ⟨x,mx,s⟩ := w.right my
    have := s.place
    have := w.inside x mx
    exact ⟨x,mx,by omega,s.code ▸ means⟩
  fixed := own.fixed

/-- **A header is also that of an input with an equal one.** -/
theorem twin_header {cs : Case} {c : FragContext (σ := σ)} {base i j : Nat} {f : Frag} {r t : SystemLink.Frames.Record} {d : Data σ} (w : Twin cs i r j t)
    (own : Header cs c base j f t d) : Header cs c base i f r d :=
  ⟨taken w own.toTaken,own.kind,own.zero⟩

#print axioms twin_header
end FrameTwins
