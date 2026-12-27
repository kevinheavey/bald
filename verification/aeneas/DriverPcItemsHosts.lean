import DriverPcItems

/-! Interpret the pre-sink reads on PcHosts' actual geometry and name
projections. No equality about a lookup result or serial output is an
input. LayoutBinOrder abstracts the class type, so byte transport from
the parser is made explicit and separate from the header borrow. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcHosts DriverPcHosts.Geometry
open DriverPcWritable (code datum tail)
open bald_layout_bin_order
open bald_input_types (InputSectionId ObjectFile)
open bald_layout_placement (Deletions)
namespace DriverPcItems
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def expected (i : Std.Usize) (x : StoreInput.Item) : Payload :=
  ⟨i.val,OutputNames.bytes x.called,OutputNames.bytes x.called,none,false,false,false,0,
   x.flags.val,x.kind.val,x.entsize.val,x.room.val,x.align.val⟩

def idOf (f : Nat) (i : Std.Usize) : InputSectionId :=
  ⟨⟨BitVec.ofNat 32 f⟩,⟨BitVec.ofNat 32 i.val⟩⟩

theorem castId (f n : Std.Usize) (hf : f.val ≤ Std.U32.max) (hn : n.val ≤ Std.U32.max) :
    InputSectionId.from_usize_unchecked f n = ok ⟨UScalar.cast .U32 f, UScalar.cast .U32 n⟩ := by
  have low (v : Std.Usize) (small : v.val ≤ Std.U32.max) : v ≤ UScalar.cast .Usize core.num.U32.MAX := by
    simp
    exact small.trans_eq (by rw [U32.max_eq,U32.rMax])
  have _file := Straight.holds _ (low f hf)
  have _section := Straight.holds _ (low n hn)
  clear low hf hn
  simp only [InputSectionId.from_usize_unchecked,bald_input_types.FileId.from_usize_unchecked,
    bald_input_types.SectionId.from_usize_unchecked,lift,bind_ok,InputSectionId.new, *]

theorem bindId (f n : Std.Usize) (a : (idOf f.val n).file.val = f.val)
    (b : (idOf f.val n).section.val = n.val) :
    InputSectionId.from_usize_unchecked f n = ok (idOf f.val n) := by
  have hf : f.val ≤ Std.U32.max := by rw [← a]; scalar_tac
  have hn : n.val ≤ Std.U32.max := by rw [← b]; scalar_tac
  have eq (u : Std.Usize) : (UScalar.cast .U32 u : Std.U32) = ⟨BitVec.ofNat 32 u.val⟩ := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    rfl
  rw [castId f n hf hn,eq f,eq n]
  rfl

def Fits (b : ByteArray) (f : Nat) (es : List SerialRows.Step) : Prop :=
  ∀ e ∈ es, (e.2.map fun z =>
    let n := e.1
    let x := z.1
    (observations b f)[n.val]? = some (.send (expected n x)) ∧
    x.called ∈ [code.name,datum.name,tail.name] ∧
    nameAt b n.val = OutputNames.bytes x.called ∧
    Details.inputId f n.val = some (f,n.val) ∧
    (idOf f n).file.val = f ∧ (idOf f n).section.val = n.val ∧
    Details.alignment x.align.val = some x.align.val).getD False

theorem fits : Fits PC.first 0 left ∧ Fits LinkShared.second 1 right := by
  simp only [Fits,left,right,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,Option.map_some,Option.getD_some,each.1,each.2]
  repeat' apply And.intro
  all_goals first | exact List.Mem.head _ | exact List.Mem.tail _ (.head _) |
    exact List.Mem.tail _ (.tail _ (.head _)) | kernel_rfl

section
variable {σ : Type} [Foreign σ]

/-- The same byte column and the same header at the index selected by
the caller. The default on missing indices in rowAt is never used. -/
theorem live {b : ByteArray} (f : Nat) (obj : ObjectFile (σ := σ))
    (secs : obj.sections.val = raw b)
    (byte : bald_section_class.SectionClass (σ := σ) → Std.U8)
    (plain : Plain b (obj.sec_class.val.map byte)) (n : Std.Usize)
    (lt : n.val < (raw b).length) :
    obj.sections.val[n.val]? = some (header b n.val) ∧
    ∃ c, Slice.index_usize obj.sec_class n = ok c ∧
      bald_input_parse.bald_section_class.SectionClass.named (byte c) = ok (rowAt b f n.val).named := by
  obtain ⟨c,at_,call,pos⟩ := retained_named obj.sec_class byte plain n lt
  refine ⟨?_,c,at_,?_⟩
  · simp only [raw,List.length_map,List.length_range] at lt
    rw [secs,raw,List.getElem?_map,List.getElem?_range lt]
    rfl
  · simp only [rowAt,pos,Option.getD_some,call]

/-- Specialize by either file. The serial step's output id and offset
are not inspected. Any CRT callback is allowed for the default names. -/
theorem host {b : ByteArray} {es : List SerialRows.Step} {f : Std.Usize}
    (side : (b = PC.first ∧ f.val = 0 ∧ es = left) ∨ (b = LinkShared.second ∧ f.val = 1 ∧ es = right))
    (obj : ObjectFile (σ := σ)) (secs : obj.sections.val = raw b)
    (plain : obj.decompressed = none) (machine : obj.e_machine = 62#u16)
    (del : Deletions) (empty : del.map = ⟨[]⟩) (crt : Str → Result Bool)
    {n : Std.Usize} {x : StoreInput.Item} {i o} (mem : (n,some (x,i,o)) ∈ es) :
    letI := nameCalls crt
    observe (rowAt b f.val n.val) = .send (expected n x) ∧
    nameAt b n.val = OutputNames.bytes x.called ∧
    bald_layout_bin_names.default_orphan_name obj.name obj.e_machine x.called naming = ok x.called ∧
    obj.section_geometry n = ok (x.room,x.align) ∧
    Details.alignment x.align.val = some x.align.val ∧
    Details.inputId f.val n.val = some ((idOf f.val n).file.val,(idOf f.val n).section.val) ∧
    InputSectionId.from_usize_unchecked f n = ok (idOf f.val n) ∧
    del.total (idOf f.val n) = ok 0#u64 ∧ x.room - 0#u64 = ok x.room ∧
    Std.U64.wrapping_sub x.room 0#u64 = x.room := by
  have h : ReadsAll b es ∧ Fits b f.val es := by
    rcases side with ⟨rfl,fv,rfl⟩|⟨rfl,fv,rfl⟩ <;> rw [fv]
    · exact ⟨headers.1,fits.1⟩
    · exact ⟨headers.2,fits.2⟩
  have read : Reads b n x := h.1 _ mem
  have matched := h.2 _ mem
  simp only [Option.map_some,Option.getD_some] at matched
  obtain ⟨sent_,ordinaryName,rawName,key,file,section_,align⟩ := matched
  rw [indexed b f.val n.val read.1] at sent_
  rw [machine,file,section_]
  exact ⟨Option.some.inj sent_,rawName,names obj.name crt x.called ordinaryName,
    (geometry read obj secs plain).1,align,key,bindId f n file section_,advance del empty _ x⟩
end

#print axioms bindId
#print axioms fits
#print axioms live
#print axioms host
end DriverPcItems
