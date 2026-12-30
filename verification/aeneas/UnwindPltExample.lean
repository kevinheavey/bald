import FrameFinishes
import FramePltWitness
import FrameResized
import FrameWholeWitness
import UnwindPltLists
import UnwindKeep127Whole

/-! A link with records for its PLT: the function of [FrameRightsWitness](FrameRightsWitness.lean), and behind it a `.plt` and a `.plt.sec`, which get one record each. Both use
the header that the input has. The bytes of the entries themselves are no part of this. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference
open SystemLink SystemLink.Meaning
open SystemLink.Stages (Listing)
open bald_output_apply_eh
open FrameSections (Image bytes place)
open FrameShippedWitness (weight weight_is bound far ok_same)
open FrameWholeWitness (digit)
open FrameRightsWitness (link source id function)
namespace UnwindPltExample

/-- The section also has room for the two records. -/
abbrev context := FrameResized.resize (τ := FrameWrittenWitness.Modeled) FrameWrittenWitness.context 108#u64

/-- The crates that `bald-output-apply-eh` calls: those of `FrameShippedWitness`, for this link, and `place` of `bald-plt-unwind`. -/
inductive Modeled

local instance (priority := high) foreign_ : bald_output_apply_eh.Foreign Modeled := by constructor <;> exact Unit

noncomputable local instance (priority := high) calls_ : bald_output_apply_eh.Calls Modeled := by
  constructor
  all_goals first
    | exact FramePltWitness.place_
    | exact fun _ _ inst _ rows f => ok (.from (rows.val.mergeSort fun x y => weight inst f x ≤ weight inst f y) (by rw [List.length_mergeSort]; exact rows.property))
    | exact fun W B par out base frames table count => do
        let (r,out') ← _root_.bald_eh_frame_hdr.write W B par out base frames table count
        ok ((match r with | .Ok x => .Ok x | .Err e => .Err (far e)),out')
    | exact fun par _ header preserve out => do
        let (r,out') ← _root_.bald_output_eh_record.runs.write_records (σ := FrameWrittenWitness.Modeled) par context header preserve out
        ok ((match r with | .Ok (rows,_) => .Ok (rows,.new _) | .Err _ => .Err ()),out')
    | exact fun _ => ok ()
    | exact fun _ => ok false
    | intros; exact fail .panic

theorem linked : FramePlt.Linked Modeled := ⟨fun p base file address code r ran => by
  show FramePltWitness.place_ p base file address code = _
  unfold FramePltWitness.place_
  rw [ran]; exact bind_ok _ _⟩

abbrev Section_ := bald_layout_merge_types.OutputSection (σ := Modeled)
def empty : Section_ := by blank_

/-- `.eh_frame` at 0x2000, and `.eh_frame_hdr` after it. -/
def osec : Section_ := { empty with addr := 0x2000#u64, offset := 0x150#u64, size := 108#u64, sh_type := 1#u32 }
def hdr : Section_ := { osec with addr := 0x2070#u64, offset := 0x1c0#u64, size := 36#u64 }
def plt : Section_ := { empty with addr := 0x1010#u64, size := 48#u64 }
def pltSec : Section_ := { empty with addr := 0x1040#u64, size := 32#u64 }

def layout (first : Option FramePlans.Plan) : _root_.bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := Modeled) :=
  let l : _root_.bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := Modeled) := by blank_
  { l with
    arch := .X86_64
    outsecs := .from [osec,hdr,plt,pltSec] (by scalar_tac)
    sections := some ⟨0#u32,some 1#u32⟩
    eh := { l.eh with base := 0#u64, size := 108#u64, fde_count := 3#usize, table := .All, wide_hdr := false, generated := first } }

theorem index_ {l : Slice Section_} {i : Std.U32} {s : Section_} (h : l.val[i.val]? = some s) :
    SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index l i = ok s := by
  have same : (UScalar.cast .Usize i).val = i.val := by simp
  unfold SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index bald_layout_merge_types.OutputSectionId.index
  rw [bind_ok]
  unfold Slice.index_usize
  simp [same,h]

theorem same {first : Option FramePlans.Plan} (par : bald_par.Par) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) :
    FrameStored.Same (σ := Modeled) par { files, layout := layout first, osec, recording := false } context := by
  refine ⟨fun {header preserve old body rows} => ?_,fun {out r base f table count} => ?_,rfl,rfl,rfl⟩
  · constructor
    · rintro ⟨slots,h⟩
      obtain ⟨⟨r,out'⟩,ran,h⟩ := bound.mp h
      cases r with
      | Err e => cases congrArg Prod.fst (ok_same h)
      | Ok x =>
        obtain ⟨x,slots'⟩ := x
        have h := ok_same h
        simp only [Prod.mk.injEq,core.result.Result.Ok.injEq] at h
        obtain ⟨⟨rfl,_⟩,rfl⟩ := h
        exact ⟨slots',ran⟩
    · rintro ⟨slots,h⟩
      exact ⟨_,bound.mpr ⟨_,h,rfl⟩⟩
  · constructor
    · intro h
      obtain ⟨⟨r,out'⟩,ran,h⟩ := bound.mp h
      cases r with
      | Err e => cases congrArg Prod.fst (ok_same h)
      | Ok x =>
        obtain rfl := congrArg Prod.snd (ok_same h)
        exact ran
    · intro h
      exact bound.mpr ⟨_,h,rfl⟩

theorem sorts (par : bald_par.Par) : FrameStored.Sorts (σ := Modeled) par := by
  refine ⟨fun rows _ => ⟨_,rfl,?_,?_⟩⟩
  · rw [alloc.vec.Vec.from_val]; exact List.mergeSort_perm _ _
  · rw [alloc.vec.Vec.from_val]
    refine (List.pairwise_mergeSort (fun a b c h h' => ?_) (fun a b => ?_) _).imp fun {x y} h => ?_
    · simp only [decide_eq_true_eq] at h h' ⊢; omega
    · simp only [Bool.or_eq_true,decide_eq_true_eq]; omega
    · have h := of_decide_eq_true h
      rwa [weight_is (k := x.1) rfl,weight_is (k := y.1) rfl] at h

/-- The finished program of 484 bytes. The function is at 0x1000, `.plt` at 0x1010 and `.plt.sec` at 0x1040. -/
def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,2,0,62,0,1,0,0,0,0,16,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,64,0,0,0,0,0,1,0,0,0,5,0,0,0,232,0,0,0,0,0,0,
  0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,96,0,0,0,0,0,0,0,96,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,4,0,0,0,80,1,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,32,0,0,0,0,0,0,148,0,0,0,0,0,0,0,
  148,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,80,229,116,100,4,0,0,0,192,1,0,0,0,0,0,0,112,32,0,0,0,0,0,0,112,32,0,0,0,0,0,0,36,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,195,195,
  195,195,195,195,195,195,195,195,195,195,195,195,195,195,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,
  204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,
  204,204,204,204,204,204,204,204,204,204,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,1,122,82,0,1,120,16,1,27,12,7,8,144,1,0,0,20,0,0,0,28,0,0,0,224,239,255,255,16,0,0,0,0,0,0,0,0,0,
  0,0,32,0,0,0,52,0,0,0,216,239,255,255,48,0,0,0,0,14,16,70,14,24,74,15,11,119,8,128,0,63,26,57,42,51,36,34,16,0,0,0,88,0,0,0,228,239,255,255,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,1,27,3,59,140,255,255,255,3,0,0,0,144,239,255,255,168,255,255,255,160,239,255,255,192,255,255,255,208,239,255,255,228,255,255,255]

def program : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool :=
  let writable := fun (a n : Nat) => v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+n && a < s.vaddr+s.memsz
  v.machine == .x86 && v.allows 4 0x2000 108 && !writable 0x2000 108 && v.offset program 0x2000 148 == some 336 &&
    (v.segments.find? (·.kind == 0x6474e550)).any (fun s => s.vaddr == 0x2070 && s.filesz == 36) && v.offset program 0x2070 36 == some 448 &&
    (v.segments.findSome? fun s => if s.kind == 1 && s.vaddr ≤ 0x2000 && 0x2000 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-0x2000) else none) == some 148

theorem opens : ∃ f, File.open program (some (0,0)) = .ok f ∧ facts f.view = true ∧ f.view.writes f.bytes = [] ∧ f.bytes = program := FrameRightsWitness.opens_ (by decide +kernel)

section
variable {f : File} (own : f.bytes = program) (facts_ : facts f.view = true) (quiet : f.view.writes f.bytes = [])
include own facts_ quiet

/-- The loader maps the records and the table. -/
theorem mapped : FrameFilled.Mapped (link f) 0x2000 336 108 0x2070 448 3 := by
  simp only [facts,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at facts_
  obtain ⟨⟨⟨⟨⟨⟨machine,allows⟩,calm⟩,near⟩,seg⟩,table⟩,_⟩ := facts_
  have full : (link f).near 0x2000 148 = some 336 := by
    change f.view.offset f.bytes _ _ = _
    rw [own]; exact near
  refine UnwindKeep127.mapped (Relr.Mapping.mapRange_shrink full (by decide)) (Relr.Mapping.mapRange_subrange f.read.layout full 108 0 (by decide) (by decide)) ?_ machine fun _ => ?_
  · unfold Case.constant
    simp only [Bool.and_eq_true,Bool.not_eq_true']
    exact ⟨⟨allows,calm⟩,by unfold File.still; rw [quiet]; rfl⟩
  · obtain ⟨s,is,both⟩ : ∃ s, f.view.segments.find? (·.kind == 0x6474e550) = some s ∧ (s.vaddr == 0x2070 && s.filesz == 36) = true := by
      cases h : f.view.segments.find? (·.kind == 0x6474e550) with
      | none => rw [h] at seg; cases seg
      | some s => rw [h] at seg; exact ⟨s,rfl,seg⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at both
    refine ⟨_,is,both.1,?_,by rw [both.2]⟩
    change f.view.offset f.bytes _ _ = _
    rw [own,both.1,both.2]; exact table

omit quiet in
theorem starts : (f.view.segments.findSome? fun s => if s.kind == 1 && s.vaddr ≤ 0x2000 && 0x2000 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-0x2000) else none) = some 148 ∧
    (link f).near 0x2000 148 = some 336 := by
  unfold facts at facts_
  have both := Bool.and_eq_true _ _ ▸ facts_
  simp only [Bool.and_eq_true,beq_iff_eq] at facts_
  refine ⟨eq_of_beq both.2,?_⟩
  change f.view.offset f.bytes _ _ = _
  rw [own]; exact facts_.1.1.1.2
end

/-- The records of the input, as they are in both examples. -/
abbrev ps : List FrameImage.Piece := FrameWholeWitness.ps
def records : List Std.U8 := (FrameWholeWitness.full.drop 0x100).take 48

/-- The numbers in them settle all of their bytes. -/
theorem settled {out : List Std.U8} (placed : FrameImage.Placed 0x2000 0 ps out) (size : out.length = 48) : out = records := by
  have held := FrameImage.pieces_hold 0x2000 0 ps 0 out placed (by omega) (by omega) FrameWholeWitness.reaches
  have has : FrameIndexed.Has (LinkBytes.bytes out) 0 out := fun i x h => by
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
    rw [Nat.zero_add]; exact FrameCopied.byte_at _ i lt
  have cells := has.cells held
  have covered : ∀ i < 48, ∃ c ∈ FrameImage.pieceCells 0x2000 0 (FrameImage.spots 0 ps), c.pos ≤ i ∧ i < c.pos+c.width ∧ (records[i]?.map (·.val)) = some (c.val/256^(i-c.pos)%256) := by
    decide +kernel
  have long_ : records.length = 48 := by decide +kernel
  refine List.ext_getElem? fun i => ?_
  by_cases lt : i < 48
  · obtain ⟨c,m,le,lt',val⟩ := covered i lt
    obtain ⟨y,here,same⟩ := Option.map_eq_some_iff.mp val
    have := digit (b := LinkBytes.bytes out) c.width c.pos (i-c.pos) (by omega)
    rw [cells c m,show c.pos+(i-c.pos) = i by omega,FrameCopied.byte_at _ i (by omega),← same] at this
    rw [here,List.getElem?_eq_getElem (by omega)]
    exact congrArg some (UScalar.eq_of_val_eq this)
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- The program, and the file before the writer runs: both sections are empty. -/
def full : List Std.U8 := stored.map fun n => ⟨BitVec.ofNat 8 n⟩
def before : List Std.U8 := full.take 336 ++ List.replicate 148 0#u8
theorem lengths : full.length = 484 ∧ before.length = 484 := by decide +kernel
def old : FrameSections.Image := { bytes := { ptr := .from before (by rw [lengths.2]; scalar_tac), len := 0#usize, borrow := () } }
theorem old_bytes : bytes old = before := Slice.from_val _ _

/-- A plan that `describe` makes for a section with entries. It uses the header at the start of the section. -/
structure Made (p : FramePlans.Plan) (offset : Std.U64) (section_ : Std.U32) (span : Std.U64) (e : _root_.bald_plt_unwind.x86.Entries) : Prop where
  ready : ∃ len back, FramePlt.Ready p false e len back
  offset_ : p.offset = offset
  part : p.section = section_
  span_ : p.span = span
  zero : p.code_offset = 0#u64
  cie : p.cie = 0#u64

theorem made (next : Option FramePlans.Plan) (offset : Std.U64) (small : offset.val ≤ 200) (section_ : Std.U32) (span : Std.U64) (e : _root_.bald_plt_unwind.x86.Entries) (plain : e.bias = false) :
    ∃ p, Made p offset section_ span e ∧ p.next = next := by
  obtain ⟨p,len,back,ready,after,a,b,c,d,cie⟩ := FramePltWitness.plan next offset small section_ span (some 0#u64) (by simp) e plain
  exact ⟨p,⟨⟨len,back,ready⟩,a,b,c,d,cie⟩,after⟩

open FramePltWitness (lazy bound)

/-- Both plans, the last one first, as the layout has them. -/
structure Both (p q : FramePlans.Plan) : Prop where
  first : Made p 48#u64 2#u32 48#u64 lazy
  second : Made q 84#u64 3#u32 32#u64 bound
  last : p.next = none
  next : q.next = some p

theorem both : ∃ p q, Both p q := by
  obtain ⟨p,a,last⟩ := made none 48#u64 (by decide) 2#u32 48#u64 lazy rfl
  obtain ⟨q,b,next⟩ := made (some p) 84#u64 (by decide) 3#u32 32#u64 bound rfl
  exact ⟨p,q,a,b,last,next⟩

variable {p q : FramePlans.Plan}

theorem Both.chain (h : Both p q) : FramePlans.Chain (layout (some q)).eh.generated [q,p] :=
  .next (by rw [h.next]; exact .next (by rw [h.last]; exact .done))

theorem Made.sizes {o s n e} (h : Made p o s n e) : p.fde.val = 0 ∧ p.len.val = PltRecord.rounded false (17+(PltRecord.ops e).length) := by
  obtain ⟨len,back,ready⟩ := h.ready
  exact ⟨ready.start,ready.size⟩

theorem Both.lens (h : Both p q) : p.len.val = 36 ∧ q.len.val = 20 := ⟨h.first.sizes.2,h.second.sizes.2⟩

theorem Both.sites (h : Both p q) : FramePlt.Site (layout (some q)).eh osec (layout (some q)).outsecs p 0x1010#u64 ∧ FramePlt.Site (layout (some q)).eh osec (layout (some q)).outsecs q 0x1040#u64 := by
  have at_ : place osec = 336 := rfl
  have addr : osec.addr.val = 0x2000 := rfl
  have base : (layout (some q)).eh.base.val = 0 := rfl
  have top := Std.Usize.max_def
  have files : 1000 ≤ Std.Usize.max := by scalar_tac
  have fde := h.first.sizes.1
  have fde' := h.second.sizes.1
  constructor
  · refine ⟨⟨plt,by rw [h.first.part]; exact index_ (by simp [layout]),by rw [h.first.zero]; rfl⟩,by rw [h.first.span_]; decide,?_,?_,?_⟩ <;> rw [h.first.offset_] <;> (try rw [fde]) <;>
      simp only [at_,addr,base]
    · change 336+0+48 ≤ _; omega
    · decide
    · decide
  · refine ⟨⟨pltSec,by rw [h.second.part]; exact index_ (by simp [layout]),by rw [h.second.zero]; rfl⟩,by rw [h.second.span_]; decide,?_,?_,?_⟩ <;> rw [h.second.offset_] <;> (try rw [fde']) <;>
      simp only [at_,addr,base]
    · change 336+0+84 ≤ _; omega
    · decide
    · decide

theorem given (par : bald_par.Par) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) (first : Option FramePlans.Plan) :
    FrameBody.Given (σ := Modeled) par () old files (layout first) osec hdr context := by
  have long_ : (bytes old).length = 484 := by rw [old_bytes]; exact lengths.2
  refine ⟨⟨⟨0#u32,1#u32,rfl,index_ (by simp [layout]),index_ (by simp [layout])⟩,by decide,by decide,by show 0+108 ≤ 108; decide,?_,?_,rfl,rfl,.inl rfl⟩,⟨(),rfl,rfl⟩,same par files,sorts par,
    FrameWrittenWitness.linked.toLinked,FrameWrittenWitness.shared,⟨rfl,rfl⟩,(fun _ h => by cases h),.inl (by decide),?_⟩
  · exact ⟨by change 336+108 ≤ _; omega,by change 448+(12+8*3) ≤ _; omega⟩
  · change 0x2000+108 ≤ _; scalar_tac
  · rw [old_bytes]
    exact (by decide +kernel : ∀ i < 108, before[336+i]? = some 0#u8)

/-- What `place` gives for the two plans. -/
theorem Both.placed (h : Both p q) : ∃ a b, let l := layout (some q)
    (FramePlans.Places l.eh osec l.outsecs p a ∧ FramePlans.Places l.eh osec l.outsecs q b) ∧ (a.at.val = 384 ∧ b.at.val = 420) ∧
    a.bytes.val.take 36 = (full.drop 384).take 36 ∧ b.bytes.val.take 20 = (full.drop 420).take 20 ∧
    (a.row.1.val,a.row.2.val) = (0x1010,0x2030) ∧ (b.row.1.val,b.row.2.val) = (0x1040,0x2054) := by
  have word {x : Std.U32} {n : Nat} (is : x.val = n) (small : n < 2^32) : x = UScalar.ofNatCore n small := UScalar.eq_of_val_eq (by rw [is]; rfl)
  obtain ⟨len,back,ready⟩ := h.first.ready
  obtain ⟨len',back',ready'⟩ := h.second.ready
  obtain ⟨a,away,size,places,at_,bytes_,span,leads,row1,row2⟩ := FramePlt.goes linked ready h.sites.1
  obtain ⟨b,away',size',places',at_',bytes_',span',leads',row1',row2'⟩ := FramePlt.goes linked ready' h.sites.2
  have start : place osec+(layout (some q)).eh.base.val = 336 := rfl
  have base : osec.addr.val+(layout (some q)).eh.base.val = 0x2000 := rfl
  have a1 := ready.len_
  have a2 := ready.back_
  have b1 := ready'.len_
  have b2 := ready'.back_
  rw [h.lens.1,h.first.sizes.1] at a1
  rw [h.first.offset_,h.first.sizes.1,h.first.cie] at a2
  rw [h.lens.2,h.second.sizes.1] at b1
  rw [h.second.offset_,h.second.sizes.1,h.second.cie] at b2
  rw [start,h.first.offset_] at at_
  rw [start,h.second.offset_] at at_'
  rw [h.first.span_] at span
  rw [h.second.span_] at span'
  rw [base,h.first.offset_,h.first.sizes.1] at leads row2
  rw [base,h.second.offset_,h.second.sizes.1] at leads' row2'
  rw [h.lens.1] at bytes_
  rw [h.lens.2] at bytes_'
  refine ⟨a,b,⟨places,places'⟩,⟨at_,at_'⟩,?_,?_,by rw [row1,row2]; rfl,by rw [row1',row2']; rfl⟩
  · rw [bytes_,word (n := 32) a1 (by decide),word (n := 52) a2 (by decide),word (n := 48) span (by decide),word (n := 0xffffefd8) leads (by decide)]
    decide +kernel
  · rw [bytes_',word (n := 16) b1 (by decide),word (n := 88) b2 (by decide),word (n := 32) span' (by decide),word (n := 0xffffefe4) leads' (by decide)]
    decide +kernel

/-- **Bald's writer turns the file with empty sections into the program**, with both records for the PLT and a row for each. -/
theorem Both.writes (h : Both p q) (par : bald_par.Par) (preserve : Bool) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) :
    ∃ after, write_eh_frame (σ := Modeled) par () preserve old files (layout (some q)) = ok (.Ok (),after) ∧ bytes after = full := by
  obtain ⟨a,b,⟨pa,pb⟩,⟨ata,atb⟩,ba,bb,ra,rb⟩ := h.placed
  obtain ⟨la,lb⟩ := h.lens
  have long_ : (bytes old).length = 484 := by rw [old_bytes]; exact lengths.2
  obtain ⟨places,sources⟩ := FrameServedWitness.sourced
  have rows : FrameFinishes.rows 0x2000 ps [b,a] = [(0x1000,0x2018),(0x1040,0x2054),(0x1010,0x2030)] := by
    have own : ((FrameImage.pieceRows 0x2000 (FrameImage.spots 0 ps)).map fun r => (r.span.start,r.fde)) = [(0x1000,0x2018)] := by decide +kernel
    unfold FrameFinishes.rows
    rw [own]
    simp only [List.map_cons,List.map_nil,ra,rb]
    rfl
  have close : (([(0x2000,0x2074),(0x1000,0x2070),(0x2018,0x2070),(0x1040,0x2070),(0x2054,0x2070),(0x1010,0x2070),(0x2030,0x2070)] : List (Nat × Nat)).all fun r =>
      match Frames.relative r.1 r.2 with | .ok _ => true | .error _ => false) = true := by decide +kernel
  have near {x y : Nat} (m : (x,y) ∈ ([(0x2000,0x2074),(0x1000,0x2070),(0x2018,0x2070),(0x1040,0x2070),(0x2054,0x2070),(0x1010,0x2070),(0x2030,0x2070)] : List (Nat × Nat))) :
      ∃ v, Frames.relative x y = .ok v := by
    have := List.all_eq_true.mp close _ m
    revert this
    cases e : Frames.relative x y with
    | ok v => exact fun _ => ⟨v,rfl⟩
    | error _ => intro this; simp at this
  have sum : (ps.map FrameImage.Piece.size).sum = 48 := by decide +kernel
  obtain ⟨after,body,table,n,ran,size,placed,zeros,perm,strict,isN,result⟩ := FrameFinishes.finishes (preserve := preserve) (given par files (some q)).fits ⟨rfl,rfl,rfl⟩ rfl places
    (fun i off f p x y => FrameResized.source (sources i off f p x y)) (by rw [sum]; change 48 ≤ 108; decide) h.chain (rs := [b,a])
    (.cons ⟨pb,by rw [lb]; decide,by rw [atb,lb,long_]; decide⟩ (.cons ⟨pa,by rw [la]; decide,by rw [ata,la,long_]; decide⟩ .nil))
    (frames := 0x2000#u64) rfl (by change ((FrameFinishes.rows 0x2000 ps [b,a]).map _).Nodup; rw [rows]; decide) (by change (FrameFinishes.rows 0x2000 ps [b,a]).length = 3; rw [rows]; rfl) (by change 3 < 2^32; decide)
    (fun s m => by
      have := FrameWholeWitness.reaches
      obtain ⟨at_,piece⟩ := s
      cases piece with
      | cie _ => trivial
      | fde c origin r => exact (this at_ c origin r m).2) (by decide) (near (by decide)) (by
      change ∀ r ∈ FrameFinishes.rows 0x2000 ps [b,a], _
      rw [rows]
      intro r m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl <;> exact ⟨near (by decide),near (by decide)⟩)
  replace zeros := zeros (given par files (some q)).zero
  refine ⟨after,ran,?_⟩
  change (FrameFinishes.values table).Perm (FrameFinishes.rows 0x2000 ps [b,a]) at perm
  rw [rows] at perm
  -- The table is sorted, so its rows are known.
  have table_ : table = [(0x1000#u64,0x2018#u64),(0x1010#u64,0x2030#u64),(0x1040#u64,0x2054#u64)] := by
    have same : FrameFinishes.values table = [(0x1000,0x2018),(0x1010,0x2030),(0x1040,0x2054)] := by
      refine List.Perm.eq_of_pairwise (le := fun a b => a.1 < b.1) (fun a b _ _ x y => absurd x (Nat.lt_asymm y)) (List.pairwise_map.mpr strict) (by decide) (perm.trans (by decide))
    have inj : Function.Injective fun t : Std.U64 × Std.U64 => (t.1.val,t.2.val) := fun x y h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (UScalar.eq_of_val_eq h.1) (UScalar.eq_of_val_eq h.2)
    exact List.map_injective_iff.mpr inj (by change FrameFinishes.values table = _; rw [same]; rfl)
  obtain rfl : n = 3#u32 := UScalar.eq_of_val_eq isN
  have body_ : body = records ++ List.replicate 60 0#u8 := by
    change body.length = 108 at size
    rw [sum] at placed zeros
    rw [← settled placed (by rw [List.length_take]; omega)]
    refine List.ext_getElem? fun i => ?_
    by_cases lt : i < 48
    · rw [List.getElem?_append_left (by rw [List.length_take]; omega),List.getElem?_take_of_lt lt]
    · rw [List.getElem?_append_right (by rw [List.length_take]; omega),List.getElem?_replicate,List.length_take]
      by_cases top : i < 108
      · rw [zeros i top (by omega),ite_eq_left (by omega)]
      · rw [List.getElem?_eq_none (by omega),ite_eq_right (by omega)]
  rw [result,old_bytes,body_,table_]
  unfold FrameFinishes.left
  simp only [List.zip_cons_cons,List.zip_nil_right,List.foldl_cons,List.foldl_nil,ata,atb,la,lb,ba,bb]
  change (((before.setSlice! 336 _).setSlice! 420 _).setSlice! 384 _).setSlice! 448 (FrameHeader.header 0x2070#u64 _ _ _) = full
  decide +kernel

/-- `.plt` and `.plt.sec` follow the function, one behind the other. -/
theorem Both.beside (h : Both p q) (f : File) : UnwindPltLists.Beside (link f) [function] (layout (some q)) osec [q,p] := by
  have one {a} (site : FramePlt.Site (layout (some q)).eh osec (layout (some q)).outsecs p a) : a.val = 0x1010 := by
    obtain ⟨s,is,rfl⟩ := site.section_
    rw [h.first.part,index_ (s := plt) (by simp [layout])] at is
    obtain rfl := Result.ok_injective is
    rw [h.first.zero]; rfl
  have two {a} (site : FramePlt.Site (layout (some q)).eh osec (layout (some q)).outsecs q a) : a.val = 0x1040 := by
    obtain ⟨s,is,rfl⟩ := site.section_
    rw [h.second.part,index_ (s := pltSec) (by simp [layout])] at is
    obtain rfl := Result.ok_injective is
    rw [h.second.zero]; rfl
  refine ⟨fun r m a site => ⟨site.span.1,?_,fun d md b is => .inr ?_⟩,.cons (fun r m a b sa sb => ?_) (List.pairwise_singleton _ _)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · rw [two site]; decide
    · rw [one site]; decide
  · obtain rfl := List.mem_singleton.mp md
    obtain rfl := Option.some.inj ((FrameWholeWitness.base_ f).symm.trans is)
    change 0x1000+16 ≤ _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · rw [two site]; decide
    · exact (one site).ge
  · obtain rfl := List.mem_singleton.mp m
    exact .inr (by rw [one sb,two sa,h.first.span_]; decide)

open UnwindKeep127.Example (Frames) in
/-- Both plans use the header of the input, which has the usual bytes. -/
theorem Both.records (h : Both p q) (f : File) {by_ : Frames} {out : List (FrameGather.Item bald_eh_frame.CieKey × Nat)} (made : FrameGather.Collected by_ out)
    (are : by_.frags.val = FrameServedWitness.collected) (size : by_.size.val = 52) : FrameRights.Plt (link f) (layout (some q)) osec by_ out (FrameComes.origin (link f) fun _ => 1) [q,p] where
  linked := fun _ => linked
  chain := h.chain
  stack := by
    rw [size]
    exact ⟨by rw [h.first.offset_]; rfl,by rw [h.first.sizes.2,h.second.offset_]; rfl,trivial⟩
  attached := fun r m => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · obtain ⟨_,_,ready⟩ := h.second.ready
      exact ⟨⟨_,_,_,_,ready⟩,_,h.sites.2⟩
    · obtain ⟨_,_,ready⟩ := h.first.ready
      exact ⟨⟨_,_,_,_,ready⟩,_,h.sites.1⟩
  reuse := fun r m _ => by
    have zero : r.cie.val = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl
      · rw [h.second.cie]; rfl
      · rw [h.first.cie]; rfl
    have draws := made.frags
    rw [are] at draws ⊢
    unfold FrameServedWitness.collected at draws ⊢
    match out, draws with
    | (y,k) :: _, .cons one _ =>
      obtain ⟨file,in_,_,kind⟩ := one
      have no : FrameGather.isFde y.record = false := by
        cases e : FrameGather.isFde y.record with
        | false => rfl
        | true => rw [ite_eq_left e] at kind; obtain ⟨_,h,_⟩ := kind; cases h
      have records : SystemLink.Frames.records ((link f).data 1) = .ok #[FrameRightsWitness.header,FrameRightsWitness.record] := by
        rw [FrameRightsWitness.data_,← FrameRightsWitness.found_]; exact FrameWitness.records
      have its : (FrameComes.origin (link f) (fun _ => 1) y).record = FrameRightsWitness.header := by
        unfold FrameComes.origin
        simp only
        rw [← in_]
        exact FrameComes.record_at records (r := FrameRightsWitness.header) (by simp)
      refine ⟨0,y,k,_,rfl,rfl,no,zero.symm,by rw [its]; rfl,by rw [its]; rfl,fun i lt => ?_⟩
      rw [its]
      change Relr.Elf.bytes ((link f).data 1).data (0+i) = _
      rw [FrameRightsWitness.data_]
      exact (by decide +kernel : ∀ i (_ : i < 24), Relr.Elf.bytes FrameWitness.reads.data (0+i) = (PltRecord.header false)[i].val) i lt

/-- **`plt_lists` for a link that has records for its PLT.** The collector's result goes to the writer, `describe` makes the plans, the finished file can be read, and the claim's
own list of functions gets a record for each. -/
theorem plt_whole (par : bald_par.Par) (preserve : Bool) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) :
    ∃ eh, ∃ (by_ : UnwindKeep127.Example.Frames) (p q : FramePlans.Plan) (f : File) (after : FrameSections.Image) (l : Listing),
      bald_eh_frame.collect_with_policy (σ := FrameWitness.Modeled) par () FrameWitness.files FrameWitness.names FrameWitness.placements FrameWitness.gnu = ok (.Ok eh) ∧
      eh.frags.val = by_.frags.val.map FrameWholeLink.frag ∧ context.layout.eh.frags.val = by_.frags.val.map FrameServed.frag ∧ Both p q ∧
      write_eh_frame (σ := Modeled) par () preserve old files (layout (some q)) = ok (.Ok (),after) ∧ File.open program (some (0,0)) = .ok f ∧
      FrameStored.IsFile (link f).bytes (bytes after) ∧ SystemLink.Stages.described (link f).program (fun _ => true) = .ok [function] ∧ l.length = 1 ∧ l.Lists (link f) [function] := by
  obtain ⟨eh,ps,by_,out,run,frags,_,same,_,seen,ownParts,result⟩ := UnwindKeep127.Example.collected par
  obtain ⟨ne,size,count⟩ := UnwindKeep127.Example.sizes result.made same
  have passed : context.layout.eh.frags.val = by_.frags.val.map FrameServed.frag := by rw [same]; rfl
  obtain ⟨p,q,h⟩ := both
  obtain ⟨f,opened,facts,quiet,own⟩ := opens
  obtain ⟨sect,walk⟩ := UnwindKeep127.Example.sectionFacts f seen
  have inputs : FrameAll.Inputs (link f) context (fun _ => source) (fun _ => 1) [(id,ps)] :=
    ⟨fun z m => by obtain rfl := List.mem_singleton.mp m; exact ⟨FrameResized.section_resized sect,ownParts⟩,FrameRightsWitness.one f⟩
  have few : (FrameMany.all [(id,ps)]).length ≤ [function].length := by
    rw [result.has.length_eq,FrameGather.fdes,List.filter_map,List.length_map]
    exact result.made.fdes.ge.trans count.le
  obtain ⟨after,ran,done_⟩ := h.writes par preserve files
  have file : FrameStored.IsFile (link f).bytes (bytes after) := by
    have same : program = LinkBytes.bytes full := by decide +kernel
    change FrameStored.IsFile f.bytes _
    rw [own,same,done_]
    intro k x h
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact FrameCopied.byte_at _ k lt
  obtain ⟨la,lb⟩ := h.lens
  have lists_ := UnwindPltLists.plt_lists (FrameBody.left (given par files (some q)) (by change 0x2070+4 < _; decide) ran (FrameBody.has file _ _ _ _)) FrameWrittenWitness.linked ⟨rfl,rfl,rfl⟩ rfl inputs result ne (h.records f result.made same size)
    ⟨by rw [size]; change 108 = 52+(q.len.val+(p.len.val+0)); omega,by rw [count]; rfl⟩ passed rfl (by change 108 < _; decide) (by change 3 < _; decide)
    (by change 0x2000+0+108 < _; decide) (mapped own facts quiet)
    (by
      intro _ x mem named
      rw [UnwindKeep127.Example.present f x mem named]
      exact ⟨rfl,148,(starts own facts).1,(starts own facts).2,by change 108 ≤ 148; decide⟩)
    FrameWholeWitness.described (UnwindKeep127.Example.bounds f)
    (by
      intro i lt named
      change i < 2 at lt
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact absurd named (by change ¬ SystemLink.Frames.named FrameRightsWitness.code = true; decide)
      · exact ⟨_,List.mem_singleton_self _,rfl,walk⟩)
    few (by decide +kernel) (h.beside f)
  exact ⟨eh,by_,p,q,f,after,_,run,frags,passed,h,ran,opened,file,FrameWholeWitness.described,by simp,lists_⟩

#print axioms plt_whole
end UnwindPltExample
