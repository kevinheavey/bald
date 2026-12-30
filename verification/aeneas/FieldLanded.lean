import FieldCopied
import FieldPlace
import PeLinkContents

/-! **From the place that Bald gives a section to `Wrote`**, what the claim asks for one part in the file ([PeLinkContents](../PeLinkContents.lean)). -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open PeLink PeLink.Meaning PeLink.Reloc
open LinkBytes (bytes)
open FieldCopied (rows)
namespace FieldLanded
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Where the sum fits 32 bits, i386's rule, which wraps, gives the same number as that of x64. -/
theorem wraps {p : Place} {rva : Int} {old v : Nat} (run : Rule.apply ⟨.rva,.bytes 4 .either⟩ p {rva := rva} 0 old = .ok v) :
    Rule.apply ⟨.offset,.bytes 4 .wrap⟩ p {rva := rva} 0 old = .ok v := by
  obtain ⟨x,value,reads,_⟩ := Rule.apply_value run (.inl (by simp))
  obtain ⟨rfl,_⟩ := reads
  have : rva+(Field.read (.bytes 4 .either) old+0) = x := by
    exact Except.ok.inj value
  subst this
  rfl

/-- **The one field of a small import section is filled as the claim asks**, if its symbol is at `rva`. -/
theorem short_filled {l : Link} {out : Output} {im : Image} {g at_ : Nat} {q : Fixup} {inputs object oi si machine} {rel : bald_coff_types.Reloc} {rva : Std.U64} {file after : Slice Std.U8}
    (short : FieldCopied.Short (σ := σ) inputs object oi si machine rel rva) (kind : rel.rtype.val = q.kind) (offset : rel.virtual_address.val = q.offset) (addend : q.addend = 0)
    (options : (if machine.val = 0xaa64 then .arm64 else if machine.val = 0x14c then .i386 else .x64) = l.options.machine)
    (room : rel.virtual_address.val+4 ≤ file.val.length)
    (wrote : ∀ p, ∃ v, Rule.apply ⟨.rva,.bytes 4 .either⟩ p {rva := rva.val} 0 (FastStore.word file.val rel.virtual_address.val 4) = .ok v ∧
        PeBytes.raw after.val = PeStore.store (PeBytes.raw file.val) rel.virtual_address.val (PeLink.Tables.leBytes 4 v)) :
    CoreLink.Patch.Filled l.span (fun q old v => Computed l out im g at_ q (.address rva.val) old v) [q] (bytes file.val) (bytes after.val) ∧
    FieldSection.needs l at_ q (.address rva.val) = [] := by
  have rule : l.rule? q = .ok (some ⟨.rva,.bytes 4 .either⟩) ∨ l.rule? q = .ok (some ⟨.offset,.bytes 4 .wrap⟩) := by
    rcases short.type with ⟨m,k⟩ | ⟨m,k⟩
    · rw [m] at options
      have options : Machine.x64 = l.options.machine := options
      left; simp only [Link.rule?,← options,← kind,k]; rfl
    · rw [m] at options
      have options : Machine.i386 = l.options.machine := options
      right; simp only [Link.rule?,← options,← kind,k]; rfl
  obtain ⟨v,run,put⟩ := wrote ⟨out.view.base,at_+q.offset⟩
  rw [offset] at room run put
  have small : v < 2^(8*4) := by
    obtain ⟨x,_,reads,_⟩ := Rule.apply_value run (.inl (by simp))
    obtain ⟨rfl,_⟩ := reads
    unfold Reloc.low
    omega
  have put := PeFieldPut.put_stored room (FieldOnce.stored_of room put small)
  rw [show FastStore.word file.val q.offset 4 = _ from (PeFieldPut.number_word _ _ _ room).symm] at run
  have done (own : Rule) (rule : l.rule? q = .ok (some own)) (width : own.field.width = 4) (plain : sectional own = false) (still : (Meant.address rva.val).rebase own = .ok none)
      (run : own.apply ⟨out.view.base,at_+q.offset⟩ {rva := rva.val} 0 (Relr.Elf.number (bytes file.val) q.offset 4) = .ok v) :
      CoreLink.Patch.Filled l.span (fun q old v => Computed l out im g at_ q (.address rva.val) old v) [q] (bytes file.val) (bytes after.val) ∧
      FieldSection.needs l at_ q (.address rva.val) = [] := by
    refine ⟨.field (by simp [Link.span,Link.width,rule,Except.toOption,width] : l.span q = some (q.offset,4)) put
      ⟨_,{rva := rva.val},rule,⟨rfl,rfl⟩,(by rw [plain]; nofun),.inl (by rw [addend]; exact run)⟩ .done,?_⟩
    simp only [FieldSection.needs,rule,still]
  rcases rule with rule | rule
  · exact done _ rule rfl rfl rfl run
  · exact done _ rule rfl rfl rfl (wraps run)

/-- **What the proof has to know of a section**, number `places.2` of object `places.1`, whose relocations stand for `qs`. Each leads to what `mean` says. -/
structure Means (l : Link) (out : Output) (im : Image) (g : Nat) (inputs : relocations.RelocationInputs) (job : relocations.SectionJob) (places : Std.Usize × Std.Usize)
    (t : bald_coff.CoffObject × Std.U16 × Bool) (stage : Bool) (source : Slice Std.U8) (before : relocations.Applied) (qs : List Fixup) (mean : Fixup → Meant) : Prop where
  machine : (if t.2.1.val = 0xaa64 then .arm64 else if t.2.1.val = 0x14c then .i386 else .x64) = l.options.machine
  dialect : FieldWrite.dialect inputs = l.dialect
  /-- It isn't debug information that nobody loads. -/
  loaded : t.2.2 = false
  /-- The relocations that Bald reads. -/
  reads : ∀ relocs, bald_coff.CoffObject.relocs t.1 places.2 = ok relocs → ∃ rs, IteratorStream.Reads rows.next relocs rs ∧ rs.length = qs.length ∧
    (∀ n, core.iter.adapters.map.Map.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT (Array Std.U8 10#usize))
      bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc relocs = ok n → n.val = rs.length) ∧
    (∀ (n : Nat) (r : bald_coff_types.Reloc) (q : Fixup), rs[n]? = some r → qs[n]? = some q → r.rtype.val = q.kind ∧ r.virtual_address.val = q.offset ∧ q.addend = 0) ∧
    before.base_relocations.val.length+rs.length ≤ Std.Usize.max ∧
    ∀ f file after, FieldCopied.Written rows inputs job stage places t relocs source file before after f → FieldSection.Loaded f ∧
      (∀ n r q, rs[n]? = some r → qs[n]? = some q → FieldSection.Ready l out im g job.rva.val f source n r q (mean q)) ∧
      ∀ r ∈ rs, ∀ q ∈ qs, ∀ q' ∈ qs, r.virtual_address.val = q.offset → FieldSection.Falls f r → r.rtype.val = 4 → ∀ p n, l.span q' = some (p,n) → q.offset-1 < p ∨ p+n ≤ q.offset-1
  short : ∀ rel rva q, FieldCopied.Short inputs t.1 places.1 places.2 t.2.1 rel rva → q ∈ qs → mean q = .address rva.val
  room : ∀ q ∈ qs, ∀ own, l.rule? q = .ok (some own) → q.offset+own.field.width ≤ source.val.length

/-- **What `apply_section` leaves in the place of a section is what the claim asks for**, and the list of base relocations grows by the fields that need one. `data` is the section in the
file of the object. -/
theorem filled {l : Link} {out : Output} {im : Image} {g : Nat} {output : bald_parallel_write.SharedMut Std.U8} {inputs : relocations.RelocationInputs} {job : relocations.SectionJob}
    {before after : relocations.Work} {stage : Bool} {qs : List Fixup} {mean : Fixup → Meant} {data : ByteArray}
    (means : ∀ oi si object, FieldPlace.Of job.input oi si → Slice.index_usize inputs.objects oi = ok object → bald_coff.CoffObject.is_kept_dwarf object si = ok false ∧
      ∀ rows_ row machine source, bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok rows_ →
        Slice.index_usize rows_ si = ok row → bald_coff_types.relocation_machine inputs.opts.machine object.header.machine row = ok machine →
        bald_coff.CoffObject.section_data object row = ok source →
        bytes source.val = data ∧ Means l out im g inputs job (oi,si) (object,machine,false) stage source before.applied qs mean)
    (fresh : Fresh before.state.slots) (run : relocations.apply_section output inputs job before stage = ok (.Ok (),after)) :
    (∃ oi si object file, FieldPlace.Of job.input oi si ∧ Slice.index_usize inputs.objects oi = ok object ∧ FieldCopied.Leaves output inputs job stage oi si object false before after file ∧
      CoreLink.Patch.Filled l.span (fun q old v => Computed l out im g job.rva.val q (mean q) old v) qs data (bytes file.val)) ∧
    after.applied.base_relocations.val.map (fun e => (e.1.val,e.2.val)) = before.applied.base_relocations.val.map (fun e => (e.1.val,e.2.val)) ++
      qs.flatMap fun q => FieldSection.needs l job.rva.val q (mean q) := by
  obtain ⟨oi,si,object,kept,dwarf,of,at_,keeps,loads,_,left_⟩ := FieldCopied.section_wrote fresh run
  obtain ⟨unloaded,given⟩ := means _ _ _ of at_
  clear means
  cases WriteRun.ok_inj (unloaded.symm.trans keeps)
  obtain rfl := loads rfl
  obtain ⟨_,no⟩ | ⟨file,leaves⟩ := left_
  · cases no
  suffices is : CoreLink.Patch.Filled l.span (fun q old v => Computed l out im g job.rva.val q (mean q) old v) qs data (bytes file.val) ∧ _ from
    ⟨⟨oi,si,object,file,of,at_,leaves,is.1⟩,is.2⟩
  obtain ⟨rows_',row,machine,source,range,room,relocs,n,h1,h2,h3,h4,_,_,_,rows_,count,did⟩ := leaves
  obtain ⟨data_,means⟩ := given _ _ _ _ h1 h2 h3 h4
  subst data_
  obtain ⟨rs,reads,as_many,counts,same,space,written⟩ := means.reads _ rows_
  have count := counts _ count
  rcases did with ⟨rfl,rfl,list_⟩ | ⟨quick,list_⟩ | ⟨f,did⟩
  · have : qs = [] := List.eq_nil_of_length_eq_zero (by rw [← as_many,← count]; rfl)
    subst this
    exact ⟨.done,by simp [list_]⟩
  · obtain ⟨rel,rva,short,room_,wrote⟩ := quick
    obtain ⟨relocs',rest,again,one,first⟩ := short.sole
    cases WriteRun.ok_inj (rows_.symm.trans again)
    have one := counts _ one
    obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp one.symm
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp (as_many.symm.trans one.symm)
    have : r = rel := by
      cases reads with
      | cons step _ => cases WriteRun.ok_inj (step.symm.trans first); rfl
    subst this
    obtain ⟨kind,offset,addend⟩ := same 0 r q rfl rfl
    have to_ := means.short _ _ q short (by simp)
    obtain ⟨filled,none_⟩ := short_filled (l := l) (out := out) (im := im) (g := g) (at_ := job.rva.val) short kind offset addend means.machine room_ wrote
    rw [← to_] at filled none_
    refine ⟨?_,by rw [list_]; simp [none_]⟩
    exact filled.weaken fun q' mem _ _ h => by cases List.mem_singleton.mp mem; exact h
  · obtain ⟨loaded,ready,apart⟩ := written _ _ _ did
    obtain ⟨s0,s1,moves,good,run,list_⟩ := did.run
    rw [means.loaded] at run list_
    have dialect : FieldWrite.dialect f.inputs = l.dialect := by rw [did.inputs]; exact means.dialect
    have step := FieldSection.section_filled (fun i => rfl) loaded dialect reads as_many ready apart good means.room
      space run
    exact ⟨step.1,by rw [list_]; exact step.2⟩

open PeLink.Link (allows Zeros) in
/-- **What the layout and the other writers owe for one section**, whose part is at `at_` in the claim. `r` is the section of the file there. -/
structure Owed (l : Link) (out : Output) (f n at_ : Nat) (s : Section) (sec : bald_pe_write_plan.OutSec) (off start : Nat) (d : ByteArray) (r : CoreLink.Region) : Prop where
  region : out.mapped.region at_ s.size = some r
  access : allows (l.flags s) r = true
  /-- Bald's record of the output section is what the header says. -/
  address : r.address = sec.rva.val
  offset : r.offset = sec.file_off.val
  place : at_ = sec.rva.val+off
  fits : s.data.size ≤ s.size
  stored : off+s.data.size ≤ r.stored
  /-- No other writer touches it afterwards, but for the checksums of the file. -/
  alone : ∀ j, j < s.data.size → (∀ t ∈ l.finishing f n, j < t.1 ∨ t.1+t.2 ≤ j) → out.bytes.data[start+j]? = d.data[j]?
  zeros : Zeros out.bytes (r.offset+off+s.data.size) (r.offset+min (off+s.size) r.stored)

/-- **A section that Bald writes where `section_job` says is in the file as the claim asks.** -/
theorem landed {l : Link} {out : Output} {f n at_ : Nat} {s : Section} {p object oi si placement} {j : relocations.SectionJob} {data : Slice Std.U8} {rows row} {sec d r}
    (placed : FieldPlace.Placed (σ := σ) p object oi si placement out.bytes.size j) (is : p.outsecs.val[placement.out.val]? = some sec)
    (h1 : bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok rows) (h2 : Slice.index_usize rows si = ok row)
    (h3 : bald_coff.CoffObject.section_data object row = ok data) (same : bytes data.val = s.data)
    (owed : Owed l out f n at_ s sec placement.off.val j.file.start.val d r) : Landed l out f n at_ s d r := by
  obtain ⟨sec',is',_,start,_⟩ := placed.out
  cases is.symm.trans is'
  obtain ⟨_,_,_,h1',h2',h3',_,stop⟩ := placed.bytes
  cases WriteRun.ok_inj (h1.symm.trans h1')
  cases WriteRun.ok_inj (h2.symm.trans h2')
  cases WriteRun.ok_inj (h3.symm.trans h3')
  have size : s.data.size = data.val.length := by rw [← same,LinkBytes.bytes_size]
  have inside := placed.inside
  have off : at_-r.address = placement.off.val := by rw [owed.place,owed.address]; omega
  have at_file : r.offset+(at_-r.address) = j.file.start.val := by rw [off,owed.offset,start]
  exact {
    region := owed.region
    access := owed.access
    fits := owed.fits
    stored := .inr (by rw [off]; exact owed.stored)
    inside := by rw [at_file,size]; omega
    same := fun k lt out_ => by rw [at_file]; exact owed.alone k lt out_
    zeros := by rw [off]; exact owed.zeros }

#print axioms landed
#print axioms filled
end FieldLanded
