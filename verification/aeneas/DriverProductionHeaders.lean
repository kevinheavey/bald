import HeaderClaims
import LayoutStage
import DriverStaticOpenFinish

/-! Read the front and the section directory from the same result of the
translated writers. No assumption about the old contents is needed. -/
open Aeneas Aeneas.Std
namespace LinkReference.Equivalence.DriverProductionHeaders
open BaldStage HeaderStage Relr.Elf

/-- Includes extended section numbering. In that case the count comes
from sh_size in the null row of the translated section writer. -/
theorem directory {w : Work} {b : ByteArray} {rows}
    (low : 64 ≤ w.plan.shoff.val) (ends : Ends w b.size) (read : HeaderImage.Rows w b rows) :
    number b 40 8 + 64 * (if number b 60 2 = 0 then number b (number b 40 8 + 32) 8
      else number b 60 2) = b.size := by
  have positive : number b 40 8 ≠ 0 := by
    rw [read.directory]
    omega
  have count := read.count
  rw [read.format,HeaderImage.count_eq] at count
  simp only [and_iff_left positive] at count
  rw [count,read.directory,SectionBytes.counted read.table]
  exact ends.finish

/-- The table equality is ordered and preserves repeated rows. -/
structure Readback (a : Addresses) (b : ByteArray) : Prop where
  headers : DriverOpenStatic.Headers b
  table : BaldStage.Table a b
  entry : number b 24 8 = a.entry
  kind : number b 16 2 = 2
  directoryEnd : number b 40 8 + 64 * (if number b 60 2 = 0 then number b (number b 40 8 + 32) 8
    else number b 60 2) = b.size

variable {σ τ : Type} [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]
  {par : bald_output_program_headers.bald_par.Par} {w : Work} {s : BaldStage.Sections}
  {a : Addresses} {before : List LoadStage.Out.Section} {x : Settings}

/-- The program table begins after the ELF header. Its geometry is that
of the placed LOADs, even for a LOAD with no file-backed bytes. -/
theorem readback (grows : NoteBytes.Grows σ)
    (sites : LayoutStage.Sited before a) (alone : LayoutStage.Alone a)
    {old new : Slice Std.U8} (ready : HeaderClaims.Ready τ x w s a old.val.length)
    (run : Made σ τ par w old new) : Readback a (bytesOf new) := by
  have set : Settled w s a old.val.length := ⟨ready.given,sites.files⟩
  obtain ⟨ends,wired⟩ := HeaderPlan.gives ready.shaped
  have left := (leaves par grows set ends ready.returns old rfl).2 new run
  have size : (bytesOf new).size = old.val.length := (size_of new).trans left.size
  have d := set.described
  have front := d.headers
  obtain ⟨small,short⟩ := d.few
  obtain ⟨first,last,room⟩ := set.sorted
  have low : 64 ≤ w.plan.shoff.val := by
    have := ends.start
    have := ends.apart
    omega
  obtain ⟨sections,read⟩ := HeaderImage.rows_of left ends wired low
  have tailEnd := directory low (size.symm ▸ ends : Ends w (bytesOf new).size) read
  obtain ⟨h,rows,rest,eq,good,tab,count,_⟩ := left.front
  have bytes := HeaderRead.At.of new
  rw [eq] at bytes
  obtain ⟨head,body⟩ := bytes.append.1.append
  rw [HeaderBytes.ehdr_length,Nat.zero_add] at body
  obtain ⟨ident,r⟩ := HeaderRead.read_header head
  have stride := r.phentsize.trans good.phentsize
  have start := r.phoff.trans good.phoff
  have many := r.phnum.trans good.phnum
  have found := HeaderRead.read_table body start stride (many.trans count.symm)
  obtain ⟨same,others⟩ := HeaderStage.table d tab found
  refine ⟨⟨⟨HeaderRead.magic good ident,by rw [r.machine,good.machine,d.machine],?_,
    .inr tailEnd.le,fun p hp => (others p hp).1,?_,?_⟩,?_⟩,same,
    by rw [r.entry,good.entry,d.entry],r.kind.trans good.kind,tailEnd⟩
  · unfold Stripped.bounded
    rw [decide_eq_true_eq,size,stride,start,many]
    omega
  · intro p hp load
    have mem : p ∈ a.loads := by
      rw [← same.loaded]
      exact List.mem_filter.mpr ⟨hp,by simp [load]⟩
    have sound := sites.segments p mem
    refine ⟨sound.room,Nat.le_trans sound.low.le (by decide),?_⟩
    by_cases empty : p.segment.filesz = 0
    · refine .inr ⟨empty,?_⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact (Metadata.number_octets (bytesOf new)
        (number (bytesOf new) 32 8 + i * number (bytesOf new) 54 2 + 8) 8).1
    · exact .inl ((alone.extent p mem empty).trans (last.trans (room.trans size.ge)))
  · have order := sites.order
    rw [← same.loaded] at order
    apply (List.pairwise_filter.mp order).imp
    intro p q next lp lq
    exact Follows.disjoint (b := bytesOf new) (.inl (next (by simp [lp]) (by simp [lq]))) lp lq
  · rw [size_of]
    have := FileParts.length64 new
    unfold Relr.Mapping.limit
    omega

#print axioms directory
#print axioms readback
end LinkReference.Equivalence.DriverProductionHeaders
