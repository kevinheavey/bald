import FrameFilled
import FrameLists
import PltRecord

/-! Bald's own record for its PLT, as the reader of unwind data sees it: a header, unless an input has the same one, and a description that leads to the PLT. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (Case)
open SystemLink.Frames (Piece Step)
open SystemLink.Stages (Back)
open FrameCopied (Region)
open PltRecord (header front rulesAt rounded ops made)
namespace FramePlt

/-- The description, which starts with its size, the distance to the header, the distance to the code and the size of the code. -/
def body (own : Bool) (e : bald_plt_unwind.x86.Entries) (len back away size : List Std.U8) : List Std.U8 :=
  len ++ (back ++ (away ++ (size ++ (0#u8 :: (ops e ++ List.replicate (rounded false (rulesAt own false+(ops e).length)-(rulesAt own false+(ops e).length)) 0#u8)))))

theorem four (l : List Std.U8) (h : l.length = 4) : ∃ a b c d, l = [a,b,c,d] := by
  match l, h with
  | [a,b,c,d], _ => exact ⟨a,b,c,d,rfl⟩

/-- `relocate` fills in the description, and leaves the header. -/
theorem filled_in (own : Bool) (e : bald_plt_unwind.x86.Entries) {len back away size : List Std.U8} (h1 : len.length = 4) (h2 : back.length = 4) (h3 : away.length = 4) (h4 : size.length = 4) :
    (made own false e len back).setSlice! ((front own false).length+8) (away ++ size) = front own false ++ body own e len back away size := by
  obtain ⟨a0,a1,a2,a3,rfl⟩ := four _ h1
  obtain ⟨b0,b1,b2,b3,rfl⟩ := four _ h2
  obtain ⟨c0,c1,c2,c3,rfl⟩ := four _ h3
  obtain ⟨d0,d1,d2,d3,rfl⟩ := four _ h4
  cases own <;> simp [made,front,header,body,List.setSlice!,List.replicate]

theorem body_length (own : Bool) (e : bald_plt_unwind.x86.Entries) {len back away size : List Std.U8} (h1 : len.length = 4) (h2 : back.length = 4) (h3 : away.length = 4) (h4 : size.length = 4) :
    (body own e len back away size).length = rounded false (rulesAt own false+(ops e).length)-(front own false).length ∧ 20 ≤ (body own e len back away size).length ∧
      (front own false).length ≤ rounded false (rulesAt own false+(ops e).length) := by
  obtain ⟨a0,a1,a2,a3,rfl⟩ := four _ h1
  obtain ⟨b0,b1,b2,b3,rfl⟩ := four _ h2
  obtain ⟨c0,c1,c2,c3,rfl⟩ := four _ h3
  obtain ⟨d0,d1,d2,d3,rfl⟩ := four _ h4
  obtain ⟨p,q,r,s⟩ := e
  cases own <;> cases p <;> cases q <;> cases r <;> simp [body,front,header,rulesAt,rounded,UScalar.roundUp,ops]

/-- The words at the start of the description. -/
theorem words (own : Bool) (e : bald_plt_unwind.x86.Entries) {len back away size : List Std.U8} (h1 : len.length = 4) (h2 : back.length = 4) (h3 : away.length = 4) (h4 : size.length = 4) :
    let o := body own e len back away size
    (o.drop 0).take 4 = len ∧ (o.drop 4).take 4 = back ∧ (o.drop 8).take 4 = away ∧ (o.drop 12).take 4 = size := by
  obtain ⟨a0,a1,a2,a3,rfl⟩ := four _ h1
  obtain ⟨b0,b1,b2,b3,rfl⟩ := four _ h2
  obtain ⟨c0,c1,c2,c3,rfl⟩ := four _ h3
  obtain ⟨d0,d1,d2,d3,rfl⟩ := four _ h4
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem standard_encoding : SystemLink.Frames.readable (LinkBytes.bytes (header false)) .x86 0 (0+24) = true ∧
    SystemLink.Frames.encoding (LinkBytes.bytes (header false)) 0 = .ok 0x1b := by
  have size : (LinkBytes.bytes (header false)).size = 24 := by simp [header]
  have b8 : Relr.Elf.bytes (LinkBytes.bytes (header false)) 8 = 1 := FrameCopied.byte_at (header false) 8 (by decide)
  have b9 : Relr.Elf.bytes (LinkBytes.bytes (header false)) 9 = 122 := FrameCopied.byte_at (header false) 9 (by decide)
  have b10 : Relr.Elf.bytes (LinkBytes.bytes (header false)) 10 = 82 := FrameCopied.byte_at (header false) 10 (by decide)
  have b11 : Relr.Elf.bytes (LinkBytes.bytes (header false)) 11 = 0 := FrameCopied.byte_at (header false) 11 (by decide)
  have b12 : Relr.Elf.bytes (LinkBytes.bytes (header false)) 12 = 1 := FrameCopied.byte_at (header false) 12 (by decide)
  have b13 : Relr.Elf.bytes (LinkBytes.bytes (header false)) 13 = 120 := FrameCopied.byte_at (header false) 13 (by decide)
  have b14 : Relr.Elf.bytes (LinkBytes.bytes (header false)) 14 = 16 := FrameCopied.byte_at (header false) 14 (by decide)
  have b15 : Relr.Elf.bytes (LinkBytes.bytes (header false)) 15 = 1 := FrameCopied.byte_at (header false) 15 (by decide)
  have b16 : Relr.Elf.bytes (LinkBytes.bytes (header false)) 16 = 27 := FrameCopied.byte_at (header false) 16 (by decide)
  generalize LinkBytes.bytes (header false) = b at *
  have t : SystemLink.Frames.text b 9 = [122,82] := by
    have last : SystemLink.Frames.text b (10+1) = [] := SystemLink.Frames.text_zero b11
    have next : SystemLink.Frames.text b (9+1) = [82] := by
      rw [show 9+1 = 10 from rfl,SystemLink.Frames.text_next (by omega) (by omega),last,b10]
    rw [SystemLink.Frames.text_next (by omega) (by omega),next,b9]
  have l12 := SystemLink.Frames.leb_short (b := b) (q := 12) (by omega)
  have l13 := SystemLink.Frames.leb_short (b := b) (q := 13) (by omega)
  have l14 := SystemLink.Frames.leb_short (b := b) (q := 14) (by omega)
  have l15 := SystemLink.Frames.leb_short (b := b) (q := 15) (by omega)
  constructor
  · simp [SystemLink.Frames.readable,SystemLink.Frames.pastRegister,SystemLink.Frames.past,SystemLink.Frames.lettersFit,t,l15,b8,b12,b13,b15]
  · simp [SystemLink.Frames.encoding,SystemLink.Frames.lettersEncoding,t,l12,l13,l15,b8,b12,b13,b15,b16]
    rfl

theorem header_encoding {cs : Case} {a p : Nat} (region : Region cs a p (header false)) : SystemLink.Frames.encoding cs.bytes p = .ok 0x1b := by
  rw [← standard_encoding.2]
  have whole := (region.held).2
  refine SystemLink.Frames.encoding_same standard_encoding.1 (by simp [header]) whole fun i lt _ _ => ?_
  rw [Nat.zero_add,region.bytes i lt,FrameCopied.byte_at (header false) i lt]

/-- **A reader takes the header as a header.** -/
theorem header_step {cs : Case} {a p off addr : Nat} (region : Region cs a p (header false)) : Step cs.bytes off addr p ⟨24,none⟩ ∧ Back cs.bytes off p ⟨24,none⟩ := by
  refine ⟨⟨by decide,?_,?_⟩,fun h => by cases h⟩
  · have := region.reads 0 4 (by decide)
    rw [Nat.add_zero] at this
    rw [this]; rfl
  · show Relr.Elf.number cs.bytes (p+4) 4 = 0
    rw [region.reads 4 4 (by decide)]; rfl

/-- **And the description as one of the PLT**, if its words are right. -/
theorem body_step {cs : Case} {a p ah ph off addr code : Nat} (own : Bool) (e : bald_plt_unwind.x86.Entries) {len back away size : Std.U32}
    (region : Region cs a p (body own e (LeFields.bytes len).val (LeFields.bytes back).val (LeFields.bytes away).val (LeFields.bytes size).val))
    (its : Region cs ah ph (header false)) (length : len.val+4 = (body own e (LeFields.bytes len).val (LeFields.bytes back).val (LeFields.bytes away).val (LeFields.bytes size).val).length)
    (behind : ah < a+4) (points : back.val = a+4-ah) (files : ph+(a+4-ah) = p+4) (origin : off ≤ p) (itsOrigin : off ≤ ph) (at_ : a = addr+(p-off))
    (space : code < 2^64 ∧ a+8 < 2^64) (reach : -2^31 ≤ (code : Int)-(a+8 : Nat) ∧ (code : Int)-(a+8 : Nat) < 2^31) (leads : away.val = (((code : Int)-(a+8 : Nat)) % 2^32).toNat) :
    let x : Piece := ⟨(body own e (LeFields.bytes len).val (LeFields.bytes back).val (LeFields.bytes away).val (LeFields.bytes size).val).length,some ⟨code,size.val,a⟩⟩
    Step cs.bytes off addr p x ∧ Back cs.bytes off p x := by
  have h := LeFields.bytes_length
  obtain ⟨w0,w4,w8,w12⟩ := words own e (h len) (h back) (h away) (h size)
  have long_ := (body_length own e (h len) (h back) (h away) (h size)).2.1
  have n0 := region.reads 0 4 (by omega)
  have n4 := region.reads 4 4 (by omega)
  have n8 := region.reads 8 4 (by omega)
  have n12 := region.reads 12 4 (by omega)
  rw [w0,LeFields.bytes_value,Nat.add_zero] at n0
  rw [w4,LeFields.bytes_value] at n4
  rw [w8,LeFields.bytes_value] at n8
  rw [w12,LeFields.bytes_value] at n12
  have there : p+4-(a+4-ah) = ph := by omega
  refine ⟨⟨by show 8 ≤ List.length _; omega,by show Relr.Elf.number _ _ _+4 = List.length _; rw [n0]; exact length,?_⟩,fun _ => ⟨by show 16 ≤ List.length _; omega,by rw [n4]; omega,?_⟩⟩
  · refine ⟨by rw [n4]; omega,at_,0x1b,by rw [n4,points,there]; exact header_encoding its,?_,?_⟩
    · have width : SystemLink.Frames.pointerSize .x86 0x1b = some 4 := rfl
      have small : away.val < 2^32 := away.bv.isLt
      unfold SystemLink.Frames.address
      rw [width]
      show Except.ok _ = _
      refine congrArg Except.ok ?_
      show ((if (decide (0x1b%16 ≥ 8) && decide (Relr.Elf.number cs.bytes (p+8) 4 ≥ 2^31)) = true then Relr.Elf.number cs.bytes (p+8) 4+2^64-2^32 else Relr.Elf.number cs.bytes (p+8) 4)+(addr+(p+8-off))) % 2^64 = code
      rw [n8]
      split
      · rename_i big
        have : 2^31 ≤ away.val := by simpa using big
        omega
      · rename_i big
        have : ¬2^31 ≤ away.val := by simpa using big
        omega
    · have width : SystemLink.Frames.pointerSize .x86 0x1b = some 4 := rfl
      unfold SystemLink.Frames.extent
      rw [width]
      exact congrArg Except.ok (show Relr.Elf.number cs.bytes (p+8+4) 4 = size.val from n12)
  · rw [n4,points,there,its.reads 4 4 (by decide)]; rfl

section
open bald_output_apply_eh
open FrameSections (place)
open FramePlans (Places Wrote Chain Rows)
open FrameBody (Frag)
open FrameFilled (Record Parts Lined)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The plan in the translation of `bald-plt-unwind`. `place` does not look at the next one. -/
def shipped : FramePlans.Plan → _root_.bald_plt_unwind.bald_plt_unwind_types.Plan
  | .mk _ offset section_ span code_offset bytes len wide x64 big cie fde phase mask bias =>
    .mk none offset section_ span code_offset bytes len wide x64 big cie fde phase mask (bias.map fun b => ⟨b.index⟩)

/-- `write_plan` calls the shipped `place`. -/
structure Linked (σ : Type) [Foreign σ] [Calls σ] : Prop where
  place_ : ∀ (p : FramePlans.Plan) base file address code r, _root_.bald_plt_unwind.x86.place (shipped p) base file address code = ok (.Ok r) →
    _root_.bald_output_apply_eh.bald_plt_unwind.x86.place (σ := σ) p base file address code = ok (.Ok ⟨r.at,r.bytes,r.row⟩)

/-- What `describe` makes of a plan. `own` says whether it has its own header. -/
structure Ready (p : FramePlans.Plan) (own : Bool) (e : _root_.bald_plt_unwind.x86.Entries) (len back : Std.U32) : Prop where
  x64 : p.x64 = true
  narrow : p.wide = false
  little : p.big = false
  plain : p.bias = none
  start : p.fde.val = (front own false).length
  size : p.len.val = rounded false (rulesAt own false+(ops e).length)
  cie : (own = true → p.cie = p.offset) ∧ p.cie.val ≤ p.offset.val
  len_ : len.val = p.len.val-p.fde.val-4
  back_ : back.val = p.offset.val+p.fde.val+4-p.cie.val
  bytes : p.bytes.val.take p.len.val = made own false e (LeFields.bytes len).val (LeFields.bytes back).val

theorem Ready.within {p : FramePlans.Plan} {own : Bool} {e : _root_.bald_plt_unwind.x86.Entries} {len back : Std.U32} (ready : Ready p own e len back) : p.fde.val < p.len.val := by
  have := body_length own e (LeFields.bytes_length len) (LeFields.bytes_length back) (LeFields.bytes_length len) (LeFields.bytes_length back)
  rw [ready.size,ready.start]; omega

theorem Ready.short {p : FramePlans.Plan} {own : Bool} {e : _root_.bald_plt_unwind.x86.Entries} {len back : Std.U32} (ready : Ready p own e len back) : p.len.val ≤ 128 := by
  rw [ready.size]; obtain ⟨a,b,c,d⟩ := e; cases own <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Where a plan goes: `code` is the address of its PLT, and `at_` that of `.eh_frame`. -/
structure Site (eh : bald_layout_script_types.EhFrames (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ)) (sections : Slice (bald_layout_merge_types.OutputSection (σ := σ)))
    (p : FramePlans.Plan) (code : Std.U64) : Prop where
  section_ : ∃ s, SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index sections p.section = ok s ∧ core.num.U64.wrapping_add s.addr p.code_offset = code
  span : 0 < p.span.val ∧ p.span.val < 2^31
  files : place osec+eh.base.val+p.offset.val ≤ Std.Usize.max
  space : osec.addr.val+eh.base.val+p.offset.val+p.fde.val+8 < 2^64
  reach : -2^31 ≤ (code.val : Int)-(osec.addr.val+eh.base.val+p.offset.val+p.fde.val+8 : Nat) ∧ (code.val : Int)-(osec.addr.val+eh.base.val+p.offset.val+p.fde.val+8 : Nat) < 2^31

variable {eh : bald_layout_script_types.EhFrames (σ := σ)} {osec : bald_layout_merge_types.OutputSection (σ := σ)} {sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))}

/-- The bytes that `write_plan` stores for a plan. -/
theorem goes (linked : Linked σ) {p : FramePlans.Plan} {own : Bool} {e : _root_.bald_plt_unwind.x86.Entries} {len back : Std.U32} (ready : Ready p own e len back) {code : Std.U64}
    (site : Site eh osec sections p code) : ∃ r, ∃ away size : Std.U32, Places eh osec sections p r ∧ r.at.val = place osec+eh.base.val+p.offset.val ∧
      r.bytes.val.take p.len.val = front own false ++ body own e (LeFields.bytes len).val (LeFields.bytes back).val (LeFields.bytes away).val (LeFields.bytes size).val ∧
      size.val = p.span.val ∧ away.val = (((code.val : Int)-(osec.addr.val+eh.base.val+p.offset.val+p.fde.val+8 : Nat)) % 2^32).toNat ∧
      r.row.1 = code ∧ r.row.2.val = osec.addr.val+eh.base.val+p.offset.val+p.fde.val := by
  obtain ⟨s,index,rfl⟩ := site.section_
  obtain ⟨o,hs,same⟩ : ∃ o, bald_address_domains.FileOffset.get osec.offset = ok o ∧ o.val = place osec := ⟨_,rfl,rfl⟩
  have shape := body_length own e (LeFields.bytes_length len) (LeFields.bytes_length back) (LeFields.bytes_length len) (LeFields.bytes_length back)
  have few := ready.short
  have room : p.fde.val+16 ≤ p.len.val := by rw [ready.size,ready.start]; omega
  have run : _ := PltRecord.placed (shipped p) eh.base o osec.addr s.addr (by cases p; exact ready.x64) (by cases p; exact ready.narrow) (by cases p; exact ready.little)
    (by have := ready.plain; cases p; simp only [shipped,bald_plt_unwind_types.Plan.bias] at this ⊢; rw [this]; rfl)
    (by cases p; exact room)
    (by cases p; exact few) (by cases p; exact site.span.2) (by have := site.files; rw [same]; cases p; exact this) (by have := site.space; cases p; exact this) (by have := site.reach; cases p; exact this)
  obtain ⟨r,away,size,ran,at_,bytes,span,leads,row1,row2⟩ := run
  refine ⟨⟨r.at,r.bytes,r.row⟩,away,size,⟨s,o,index,hs,linked.place_ _ _ _ _ _ _ ran⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [same] at at_; cases p; exact at_
  · have full : r.bytes.val.take p.len.val = (p.bytes.val.take p.len.val).setSlice! (p.fde.val+8) ((LeFields.bytes away).val ++ (LeFields.bytes size).val) := by cases p; exact bytes
    show r.bytes.val.take p.len.val = _
    rw [full,ready.bytes,ready.start]
    exact filled_in own e (LeFields.bytes_length _) (LeFields.bytes_length _) (LeFields.bytes_length _) (LeFields.bytes_length _)
  · cases p; exact span
  · cases p; exact leads
  · cases p; exact row1
  · cases p; exact row2

/-- **`describe` leaves a plan like that**, with a header of its own unless it gets one of the inputs' at `cie`. -/
theorem describes {q : _root_.bald_plt_unwind.bald_plt_unwind_types.Plan} {cie : Option Std.U64} {e : _root_.bald_plt_unwind.x86.Entries} (x64 : q.x64 = true) (narrow : q.wide = false)
    (little : q.big = false) (none_ : q.bias = none) (plain : e.bias = false) (blank : q.bytes.val = List.replicate 128 0#u8) (short : q.offset.val+28 < 2^32)
    (before : ∀ c ∈ cie, c.val ≤ q.offset.val) {p : FramePlans.Plan} (ran : _root_.bald_plt_unwind.x86.describe q cie e = ok (.Ok (),shipped p)) :
    ∃ len back, Ready p cie.isNone e len back ∧ p.offset = q.offset ∧ p.span = q.span ∧ p.cie = cie.getD q.offset ∧
      p.section = q.section ∧ p.code_offset = q.code_offset := by
  obtain ⟨a,len',start,mask,len,back,run,s,l,h1,h2,h3⟩ := PltRecord.described q cie e x64 plain blank short before
  rw [ran] at run
  have same := (Prod.mk.inj (Result.ok_injective run)).2
  obtain ⟨next,offset,section_,span,code_offset,bytes,len_,wide,x64_,big,cie_,fde,phase,mask_,bias⟩ := p
  simp only [shipped,_root_.bald_plt_unwind.bald_plt_unwind_types.Plan.mk.injEq] at same
  obtain ⟨_,rfl,part,rfl,start_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_,bias_⟩ := same
  rw [narrow] at s l h1 h3
  have low : (cie.getD q.offset).val ≤ q.offset.val := by
    cases cie with
    | none => exact Nat.le_refl _
    | some c => exact before c rfl
  refine ⟨len,back,⟨x64,narrow,little,?_,s,l,⟨fun own => ?_,low⟩,?_,h2,?_⟩,rfl,rfl,rfl,part,start_⟩
  · rw [none_] at bias_
    show bias = none
    cases bias with
    | none => rfl
    | some b => cases bias_
  · cases cie with
    | none => rfl
    | some c => cases own
  · show len.val = len_.val-fde.val-4
    rw [h1,l]
  · show bytes.val.take len_.val = _
    rw [l]; exact h3

omit [Calls σ] in
/-- **Once the layout has settled, the plan has a place** from which it reaches its PLT. -/
theorem sited {p : FramePlans.Plan} {own : Bool} {e : _root_.bald_plt_unwind.x86.Entries} {len back : Std.U32} (ready : Ready p own e len back) {s : bald_layout_merge_types.OutputSection (σ := σ)}
    (index : SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index sections p.section = ok s) {frames : Std.U64} (at_ : frames.val = osec.addr.val+eh.base.val)
    {h : _root_.bald_plt_unwind.bald_plt_unwind_types.Hints} (run : _root_.bald_plt_unwind.bald_plt_unwind_types.Plan.hints (shipped p) frames s.addr = ok h) (same : h.wide = false)
    (some_ : 0 < p.span.val) (low : (core.num.U64.wrapping_add s.addr p.code_offset).val < 2^63) (space : osec.addr.val+eh.base.val+p.offset.val+p.fde.val+8 < 2^63)
    (files : place osec+eh.base.val+p.offset.val ≤ Std.Usize.max) : Site eh osec sections p (core.num.U64.wrapping_add s.addr p.code_offset) := by
  have settled := PltRecord.settled (shipped p) frames s.addr (by cases p; exact ready.x64) (by cases p; exact ready.narrow) h run same (by cases p; exact low)
    (by rw [at_]; cases p; exact space)
  rw [at_] at settled
  refine ⟨⟨s,index,rfl⟩,⟨some_,by cases p; exact settled.1⟩,files,by omega,by cases p; exact settled.2.2⟩

/-- One of Bald's own records: its place in the section, what it says, and its rows in the search table. -/
structure Rec where
  frag : Frag
  bytes : List Std.U8
  rows : Rows

def says_ (rs : List Rec) (f : Frag) (o : List Std.U8) : Prop := ∃ r ∈ rs, r.frag.out_off.val = f.out_off.val ∧ o = r.bytes
def rows_ (rs : List Rec) (f : Frag) : Rows := ((rs.find? fun r => r.frag.out_off.val == f.out_off.val).map Rec.rows).getD []
def all_ (rs : List Rec) : List Std.U8 := rs.flatMap Rec.bytes

/-- They lie one after another from `n` on. -/
def Strip : Nat → List Rec → Prop
  | _, [] => True
  | n, r :: rs => r.frag.out_off.val = n ∧ r.bytes.length = r.frag.len.val ∧ 0 < r.frag.len.val ∧ Strip (n+r.frag.len.val) rs

theorem strip_append : ∀ {ls bs : List Rec} {n : Nat}, Strip n ls → Strip (n+(all_ ls).length) bs → Strip n (ls ++ bs)
  | [], _, _, _, h => by simpa [all_] using h
  | a :: ls, bs, n, ⟨x,y,z,rest⟩, h => ⟨x,y,z,strip_append rest (by
      simp only [all_,List.flatMap_cons,List.length_append] at h ⊢
      rw [y,← Nat.add_assoc] at h; exact h)⟩

theorem strip_lined : ∀ {rs : List Rec} {n : Nat}, Strip n rs → Lined n (rs.map Rec.frag)
  | [], _, _ => trivial
  | _ :: _, _, ⟨x,_,_,rest⟩ => ⟨x,strip_lined rest⟩

theorem strip_sum : ∀ {rs : List Rec} {n : Nat}, Strip n rs → ((rs.map Rec.frag).map (·.len.val)).sum = (all_ rs).length
  | [], _, _ => rfl
  | r :: rs, _, ⟨_,y,_,rest⟩ => by
    have := strip_sum rest
    simp only [all_] at this
    simp only [List.map_cons,List.sum_cons,this,all_,List.flatMap_cons,List.length_append,y]

theorem strip_cut : ∀ {rs : List Rec} {n : Nat}, Strip n rs → ∀ r ∈ rs, n ≤ r.frag.out_off.val ∧ r.frag.out_off.val+r.frag.len.val ≤ n+(all_ rs).length ∧
    0 < r.frag.len.val ∧ ((all_ rs).drop (r.frag.out_off.val-n)).take r.frag.len.val = r.bytes
  | [], _, _, _, m => by cases m
  | a :: ls, n, ⟨x,y,z,rest⟩, r, m => by
    have split : all_ (a :: ls) = a.bytes ++ all_ ls := rfl
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨by omega,by rw [split,List.length_append]; omega,z,?_⟩
      rw [x,Nat.sub_self,List.drop_zero,split,← y,List.take_left]
    · obtain ⟨i,j,k,l⟩ := strip_cut rest r m
      refine ⟨by omega,by rw [split,List.length_append]; omega,k,?_⟩
      rw [split,show r.frag.out_off.val-n = a.bytes.length+(r.frag.out_off.val-(n+a.frag.len.val)) by omega,List.drop_append]
      simpa using l

/-- `says_` and `rows_` give each record its own. -/
theorem strip_own : ∀ {rs : List Rec} {n : Nat}, Strip n rs → ∀ r ∈ rs, (∀ o, says_ rs r.frag o ↔ o = r.bytes) ∧ rows_ rs r.frag = r.rows
  | [], _, _, _, m => by cases m
  | a :: ls, n, ⟨x,y,z,rest⟩, r, m => by
    have later := strip_cut rest
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨fun o => ⟨fun ⟨s,ms,e,is⟩ => ?_,fun h => ⟨r,List.mem_cons_self,rfl,h⟩⟩,by simp [rows_]⟩
      rcases List.mem_cons.mp ms with rfl | ms
      · exact is
      · have := (later s ms).1; omega
    · have far := (later r m).1
      obtain ⟨b,c⟩ := strip_own rest r m
      refine ⟨fun o => Iff.trans (b := says_ ls r.frag o) ⟨fun ⟨s,ms,e,is⟩ => ?_,fun ⟨s,ms,e,is⟩ => ⟨s,List.mem_cons_of_mem _ ms,e,is⟩⟩ (b o),?_⟩
      · rcases List.mem_cons.mp ms with rfl | ms
        · omega
        · exact ⟨s,ms,e,is⟩
      · rw [← c]
        have : (a.frag.out_off.val == r.frag.out_off.val) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [rows_,List.find?_cons,this]

theorem strip_rows {rs : List Rec} {n : Nat} (h : Strip n rs) : (rs.map Rec.frag).flatMap (rows_ rs) = rs.flatMap Rec.rows := by
  have own := strip_own h
  rw [List.flatMap_map]
  exact List.flatMap_congr fun r m => (own r m).2

/-- The header that a description of Bald uses is one of the inputs', and has the bytes of the usual one. -/
def Reuses (p : FramePlans.Plan) (S : Frag → List Std.U8 → Prop) (frags : List Frag) : Prop :=
  ∃ g ∈ frags, g.out_off.val = p.cie.val ∧ ∀ o, S g o → o.length = g.len.val → o = header false

omit [Calls σ] in
/-- **What `write_plan` stores is a description of the PLT**, behind its header if it has its own. -/
theorem plt_records {p : FramePlans.Plan} {own : Bool} {e : _root_.bald_plt_unwind.x86.Entries} {len back away size : Std.U32} (ready : Ready p own e len back) {code : Std.U64}
    (site : Site eh osec sections p code) (row : Std.U64 × Std.U64) (span : size.val = p.span.val)
    (leads : away.val = (((code.val : Int)-(osec.addr.val+eh.base.val+p.offset.val+p.fde.val+8 : Nat)) % 2^32).toNat) (row1 : row.1 = code)
    (row2 : row.2.val = osec.addr.val+eh.base.val+p.offset.val+p.fde.val) (room : p.offset.val+p.len.val < 2^64) {cs : Case}
    (fixed : ∀ k m, p.offset.val ≤ k → k+m ≤ p.offset.val+p.len.val → cs.constant (osec.addr.val+eh.base.val+k) m 4 = true) :
    ∃ (rs : List Rec) (ys : List Piece), Strip p.offset.val rs ∧
      all_ rs = front own false ++ body own e (LeFields.bytes len).val (LeFields.bytes back).val (LeFields.bytes away).val (LeFields.bytes size).val ∧
      rs.flatMap Rec.rows = [row] ∧ SystemLink.Stages.spans ys = [⟨code.val,p.span.val,osec.addr.val+eh.base.val+p.offset.val+p.fde.val⟩] ∧
      ∀ {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {frags : List Frag}, (∀ r ∈ rs, r.frag ∈ frags ∧ (∀ o, S r.frag o → o = r.bytes) ∧ new r.frag = r.rows) →
        (own = false → Reuses p S frags) → List.Forall₂ (Record cs (osec.addr.val+eh.base.val) (place osec+eh.base.val) S new frags) (rs.map Rec.frag) ys := by
  obtain ⟨long_,least,before⟩ := body_length own e (LeFields.bytes_length len) (LeFields.bytes_length back) (LeFields.bytes_length away) (LeFields.bytes_length size)
  rw [← ready.size,← ready.start] at long_
  rw [← ready.size,← ready.start] at before
  have few : p.len.val < 2^8 := p.len.bv.isLt
  have fde_ := PltRecord.front_length own false
  rw [← ready.start] at fde_
  generalize words_ : body own e (LeFields.bytes len).val (LeFields.bytes back).val (LeFields.bytes away).val (LeFields.bytes size).val = o at *
  obtain ⟨n,hn⟩ : ∃ n : Std.U32, n.val = p.len.val-p.fde.val := ⟨Std.U32.ofNat (p.len.val-p.fde.val) (by scalar_tac),by simp⟩
  obtain ⟨at_,hat⟩ : ∃ a : Std.U64, a.val = p.offset.val+p.fde.val := ⟨Std.U64.ofNat (p.offset.val+p.fde.val) (by scalar_tac),by simp⟩
  have sp : 0 < p.span.val := site.span.1
  let it : Rec := ⟨⟨⟨0#u32,0#u32⟩,0#u32,n,at_,.Cie 0#u32⟩,o,[row]⟩
  let y : Piece := ⟨o.length,some ⟨code.val,size.val,osec.addr.val+eh.base.val+p.offset.val+p.fde.val⟩⟩
  have entry {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {frags : List Frag} (tells : ∀ o, S it.frag o → o = it.bytes) (has : it.frag ∈ frags) (its : new it.frag = it.rows)
      (head : Parts cs (osec.addr.val+eh.base.val) (place osec+eh.base.val) S frags → Region cs (osec.addr.val+eh.base.val+p.cie.val) (place osec+eh.base.val+p.cie.val) (header false)) :
      Record cs (osec.addr.val+eh.base.val) (place osec+eh.base.val) S new frags it.frag y := by
    refine ⟨by show o.length = n.val; omega,fun parts => ?_,?_,by show cs.constant (_+at_.val) n.val 4 = true; exact fixed _ _ (by omega) (by omega)⟩
    · obtain ⟨o',is,_,region⟩ := parts _ has
      rw [tells _ is] at region
      have := ready.cie.2
      have := ready.back_
      have := ready.len_
      have := site.space
      change Region cs (osec.addr.val+eh.base.val+at_.val) (place osec+eh.base.val+at_.val) o at region
      have place_ : place osec+eh.base.val+it.frag.out_off.val = place osec+eh.base.val+at_.val := rfl
      rw [place_]
      rw [hat,← Nat.add_assoc,← Nat.add_assoc] at region
      rw [hat,← Nat.add_assoc]
      subst words_
      exact body_step own e region (head parts) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨code.bv.isLt,by omega⟩ site.reach leads
    · rw [its]
      simp only [it,y,FrameBody.numbers,SystemLink.Stages.spans,List.map_cons,List.map_nil,row1,row2,List.filterMap_cons,List.filterMap_nil]
      simp [SystemLink.Stages.spanOf,SystemLink.Stages.Span.row,span,Nat.ne_of_gt sp]
  have spans_ : SystemLink.Stages.spans [y] = [⟨code.val,p.span.val,osec.addr.val+eh.base.val+p.offset.val+p.fde.val⟩] := by
    simp [y,SystemLink.Stages.spans,SystemLink.Stages.spanOf,span,Nat.ne_of_gt sp]
  cases own with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at fde_
    refine ⟨[it],[y],⟨by show at_.val = _; omega,by show o.length = n.val; omega,by show 0 < n.val; omega,trivial⟩,by simp [all_,it,front],rfl,spans_,fun each reuse => .cons ?_ .nil⟩
    obtain ⟨has,tells,its⟩ := each it List.mem_cons_self
    refine entry tells has its fun parts => ?_
    obtain ⟨g,mg,at_g,is⟩ := reuse rfl
    obtain ⟨o',s,l,region⟩ := parts g mg
    rw [is o' s l,at_g] at region
    exact region
  | true =>
    simp only [ite_true] at fde_
    let top : Rec := ⟨⟨⟨0#u32,0#u32⟩,0#u32,24#u32,p.offset,.Cie 0#u32⟩,header false,[]⟩
    refine ⟨[top,it],[⟨24,none⟩,y],⟨rfl,rfl,by show 0 < 24; omega,by show at_.val = p.offset.val+24; omega,by show o.length = n.val; omega,by show 0 < n.val; omega,trivial⟩,by simp [all_,it,top,front],rfl,
      by rw [← spans_]; rfl,fun {S new frags} each _ => ?_⟩
    obtain ⟨has,tells,its⟩ := each it (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨has',says',its'⟩ := each top List.mem_cons_self
    have head (parts : Parts cs (osec.addr.val+eh.base.val) (place osec+eh.base.val) S frags) : Region cs (osec.addr.val+eh.base.val+p.offset.val) (place osec+eh.base.val+p.offset.val) (header false) := by
      obtain ⟨o',s,_,region⟩ := parts _ has'
      rw [says' o' s] at region
      exact region
    refine .cons ⟨rfl,fun parts => header_step (head parts),by rw [its']; rfl,by show cs.constant (_+p.offset.val) 24 4 = true; exact fixed _ _ (by omega) (by omega)⟩ (.cons ?_ .nil)
    exact entry tells has its fun parts => by rw [ready.cie.1 rfl]; exact head parts

theorem strip_covers : ∀ {rs : List Rec} {n : Nat}, Strip n rs → ∀ i, n ≤ i → i < n+(all_ rs).length → ∃ x ∈ rs, x.frag.out_off.val ≤ i ∧ i < x.frag.out_off.val+x.frag.len.val
  | [], _, _, i, a, b => by simp [all_] at b; omega
  | r :: rs, n, ⟨x,y,z,rest⟩, i, a, b => by
    have split : all_ (r :: rs) = r.bytes ++ all_ rs := rfl
    rw [split,List.length_append] at b
    by_cases lt : i < n+r.frag.len.val
    · exact ⟨r,List.mem_cons_self,by omega,by omega⟩
    · obtain ⟨x,m,h⟩ := strip_covers rest i (by omega) (by omega)
      exact ⟨x,List.mem_cons_of_mem _ m,h⟩

/-- The plans lie one after another from `n` on. -/
def Stack : Nat → List FramePlans.Plan → Prop
  | _, [] => True
  | n, p :: ps => p.offset.val = n ∧ Stack (n+p.len.val) ps

def total_ (ps : List FramePlans.Plan) : Nat := (ps.map (·.len.val)).sum

theorem stack_in : ∀ {ps : List FramePlans.Plan} {n : Nat}, Stack n ps → ∀ p ∈ ps, n ≤ p.offset.val ∧ p.offset.val+p.len.val ≤ n+total_ ps
  | [], _, _, _, m => by cases m
  | q :: qs, n, ⟨x,rest⟩, p, m => by
    have split : total_ (q :: qs) = q.len.val+total_ qs := rfl
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := stack_in rest p m; omega

theorem stack_apart : ∀ {ps : List FramePlans.Plan} {n : Nat}, Stack n ps → ps.Pairwise fun p q => p.offset.val+p.len.val ≤ q.offset.val
  | [], _, _ => .nil
  | q :: qs, n, ⟨x,rest⟩ => .cons (fun p m => by have := (stack_in rest p m).1; omega) (stack_apart rest)

/-- What the file has after all of the chain, if no two plans share a byte. -/
theorem wrote_all {start : Nat} : ∀ {ps : List FramePlans.Plan}, (ps.Pairwise fun p q => q.offset.val+q.len.val ≤ p.offset.val) →
    (∀ p ∈ ps, ∃ r, Places eh osec sections p r ∧ r.at.val = start+p.offset.val) → ∀ {b b' : List Std.U8} {rows : Rows}, Wrote eh osec sections ps b b' rows →
    List.Forall₂ (fun p row => ∃ r, Places eh osec sections p r ∧ r.row = row) ps rows ∧
    (∀ p ∈ ps, start+p.offset.val+p.len.val ≤ b.length) ∧
    (∀ p ∈ ps, ∀ r, Places eh osec sections p r → (b'.drop (start+p.offset.val)).take p.len.val = r.bytes.val.take p.len.val) ∧
    ∀ i, (∀ p ∈ ps, ¬(start+p.offset.val ≤ i ∧ i < start+p.offset.val+p.len.val)) → b'[i]? = b[i]?
  | [], _, _, _, _, _, ⟨rfl,rfl⟩ => ⟨.nil,by simp,by simp,by simp⟩
  | p :: ps, apart, known, b, b', rows, ⟨r,rest,places,few,room,is_,wrote⟩ => by
    subst is_
    obtain ⟨far,apart⟩ := List.pairwise_cons.mp apart
    have same_ : ∀ {q : FramePlans.Plan} {r r'}, Places eh osec sections q r → Places eh osec sections q r' → r = r' := by
      intro q r r' ⟨a,o,x,y,z⟩ ⟨a',o',x',y',z'⟩
      obtain rfl : a = a' := by simpa using x.symm.trans x'
      obtain rfl : o = o' := by simpa using y.symm.trans y'
      simpa using z.symm.trans z'
    obtain ⟨r',places',at_⟩ := known p List.mem_cons_self
    obtain rfl := same_ places places'
    have long_ : (r.bytes.val.take p.len.val).length = p.len.val := by
      have : r.bytes.val.length = 128 := by simp
      rw [List.length_take]; omega
    obtain ⟨rows_,fits,each,others⟩ := wrote_all apart (fun q m => known q (List.mem_cons_of_mem _ m)) wrote
    simp only [List.length_setSlice!] at fits
    refine ⟨.cons ⟨r,places,rfl⟩ rows_,fun q m => ?_,fun q m r' h => ?_,fun i out => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · omega
      · exact fits q m
    · rcases List.mem_cons.mp m with rfl | m
      · obtain rfl := same_ places h
        refine List.ext_getElem? fun k => ?_
        by_cases lt : k < q.len.val
        · rw [List.getElem?_take_of_lt lt,List.getElem?_drop,others _ (fun q' m' => by have := far q' m'; omega),FrameSections.stored_at _ _ _ _ (by omega),
            ite_eq_left (by omega)]
          congr 1; omega
        · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),List.getElem?_eq_none (by omega)]
      · exact each q m r' h
    · rw [others i fun q m => out q (List.mem_cons_of_mem _ m),FrameSections.stored_at _ _ _ _ (by omega),ite_eq_right (by have := out p List.mem_cons_self; omega)]

theorem chain_same : ∀ {o : Option FramePlans.Plan} {ps qs : List FramePlans.Plan}, Chain o ps → Chain o qs → ps = qs
  | _, _, _, .done, .done => rfl
  | _, _, _, .next a, .next b => by rw [chain_same a b]

/-- One section with entries, as the layout has left it. -/
structure Attached (eh : bald_layout_script_types.EhFrames (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ)) (sections : Slice (bald_layout_merge_types.OutputSection (σ := σ)))
    (p : FramePlans.Plan) : Prop where
  ready : ∃ own e len back, Ready p own e len back
  site : ∃ code, Site eh osec sections p code

/-- The span of code that the record of a plan is for. -/
def Spans (eh : bald_layout_script_types.EhFrames (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ)) (sections : Slice (bald_layout_merge_types.OutputSection (σ := σ)))
    (p : FramePlans.Plan) (s : SystemLink.Stages.Span) : Prop :=
  ∃ code, Site eh osec sections p code ∧ s = ⟨code.val,p.span.val,osec.addr.val+eh.base.val+p.offset.val+p.fde.val⟩

/-- The records of all plans. -/
theorem stacked {cs : Case} : ∀ {qs : List FramePlans.Plan} {n : Nat}, (qs ≠ [] → Linked σ) → Stack n qs → (∀ p ∈ qs, Attached eh osec sections p) → n+total_ qs < 2^64 →
    (∀ k m, n ≤ k → k+m ≤ n+total_ qs → cs.constant (osec.addr.val+eh.base.val+k) m 4 = true) →
    ∃ (rs : List Rec) (ys : List Piece), Strip n rs ∧ (all_ rs).length = total_ qs ∧ List.Forall₂ (Spans eh osec sections) qs (SystemLink.Stages.spans ys) ∧
      List.Forall₂ (fun p row => ∃ r, Places eh osec sections p r ∧ r.row = row) qs (rs.flatMap Rec.rows) ∧
      (∀ x ∈ rs, ∃ p ∈ qs, ∃ r, Places eh osec sections p r ∧ p.offset.val ≤ x.frag.out_off.val ∧ x.frag.out_off.val+x.frag.len.val ≤ p.offset.val+p.len.val ∧
        ((r.bytes.val.take p.len.val).drop (x.frag.out_off.val-p.offset.val)).take x.frag.len.val = x.bytes) ∧
      ∀ {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {frags : List Frag}, (∀ r ∈ rs, r.frag ∈ frags ∧ (∀ o, S r.frag o → o = r.bytes) ∧ new r.frag = r.rows) →
        (∀ p ∈ qs, p.fde.val = 0 → Reuses p S frags) → List.Forall₂ (Record cs (osec.addr.val+eh.base.val) (place osec+eh.base.val) S new frags) (rs.map Rec.frag) ys
  | [], _, _, _, _, _, _ => ⟨[],[],trivial,rfl,.nil,.nil,by simp,fun _ _ => .nil⟩
  | p :: qs, n, linked, ⟨x,rest⟩, attached, room, fixed => by
    have linked := linked (List.cons_ne_nil _ _)
    have split : total_ (p :: qs) = p.len.val+total_ qs := rfl
    obtain ⟨⟨own,e,len,back,ready⟩,code,site⟩ := attached p List.mem_cons_self
    obtain ⟨r,away,size,places,_,content,span,leads,row1,row2⟩ := goes linked ready site
    obtain ⟨as_,ys,strip,all_as,rows1,spans1,records1⟩ := plt_records ready site r.row span leads row1 row2 (by omega) (cs := cs) fun k m a b => fixed k m (by omega) (by omega)
    obtain ⟨bs,zs,strip',total',spans2,rows2,from2,records2⟩ := stacked (fun _ => linked) rest (fun q m => attached q (List.mem_cons_of_mem _ m)) (by omega) (cs := cs)
      fun k m a b => fixed k m (by omega) (by omega)
    have few : r.bytes.val.take p.len.val = all_ as_ := content.trans all_as.symm
    have long_ : (all_ as_).length = p.len.val := by
      have : p.len.val ≤ 128 := by
        rw [ready.size]; obtain ⟨a,b,c,d⟩ := e; cases own <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
      rw [← few,List.length_take]; have : r.bytes.val.length = 128 := by simp
      omega
    have both : all_ (as_ ++ bs) = all_ as_ ++ all_ bs := List.flatMap_append
    refine ⟨as_ ++ bs,ys ++ zs,strip_append (x ▸ strip) (by rw [long_]; exact strip'),by rw [both,List.length_append]; omega,?_,?_,fun y m => ?_,fun {S new frags} each reuse => ?_⟩
    · rw [SystemLink.Stages.spans_append,spans1]; exact .cons ⟨code,site,rfl⟩ spans2
    · rw [List.flatMap_append,rows1]; exact .cons ⟨r,places,rfl⟩ rows2
    · rcases List.mem_append.mp m with m | m
      · have := strip_cut strip y m
        exact ⟨p,List.mem_cons_self,r,places,by omega,by omega,by rw [few]; exact this.2.2.2⟩
      · obtain ⟨q,mq,h⟩ := from2 y m
        exact ⟨q,List.mem_cons_of_mem _ mq,h⟩
    · rw [List.map_append]
      refine List.rel_append (records1 (fun r m => each r (List.mem_append_left _ m)) fun none_ => reuse p List.mem_cons_self ?_)
        (records2 (fun r m => each r (List.mem_append_right _ m)) fun q m => reuse q (List.mem_cons_of_mem _ m))
      rw [ready.start,none_]; rfl

/-- **Bald's own records for all sections with entries**, as `FrameBody.Own` asks for them. `n` is where the records of the inputs end. -/
theorem owns {layout : _root_.bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {ps : List FramePlans.Plan} (linked : ps ≠ [] → Linked σ) (chain : Chain layout.eh.generated ps) {n : Nat}
    (stack : Stack n ps.reverse) (attached : ∀ p ∈ ps, Attached layout.eh osec layout.outsecs p) (size : n+total_ ps ≤ layout.eh.size.val) {frags : List Frag}
    (ends : ∀ f ∈ frags, f.out_off.val+f.len.val ≤ n) {cs : Case} (fixed : ∀ k m, k+m ≤ layout.eh.size.val → cs.constant (osec.addr.val+layout.eh.base.val+k) m 4 = true) :
    ∃ (rs : List Rec) (ys : List Piece), Strip n rs ∧ (all_ rs).length = total_ ps ∧ (rs.flatMap Rec.rows).length = ps.length ∧
      List.Forall₂ (Spans layout.eh osec layout.outsecs) ps.reverse (SystemLink.Stages.spans ys) ∧ FrameBody.Own layout osec frags (rs.map Rec.frag) (says_ rs) (rows_ rs) ∧
      ∀ {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {frags : List Frag}, (∀ r ∈ rs, r.frag ∈ frags ∧ (∀ o, S r.frag o → o = r.bytes) ∧ new r.frag = r.rows) →
        (∀ p ∈ ps, p.fde.val = 0 → Reuses p S frags) → List.Forall₂ (Record cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) S new frags) (rs.map Rec.frag) ys := by
  have same_ : total_ ps.reverse = total_ ps := by unfold total_; rw [List.map_reverse,List.sum_reverse]
  have top : layout.eh.size.val < 2^64 := layout.eh.size.bv.isLt
  obtain ⟨rs,ys,strip,long_,spans_,rows,from_,records_⟩ := stacked (fun some_ => linked fun none_ => some_ (by rw [none_]; rfl)) stack (fun p m => attached p (List.mem_reverse.mp m)) (by omega) (cs := cs) fun k m _ b => fixed k m (by omega)
  have cut := strip_cut strip
  refine ⟨rs,ys,strip,long_.trans same_,by rw [← rows.length_eq,List.length_reverse],spans_,⟨?_,?_,?_⟩,fun each reuse => records_ each fun p m => reuse p (List.mem_reverse.mp m)⟩
  · intro f m g mg
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mg
    exact Nat.le_trans (ends f m) (cut x mx).1
  · intro g mg
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mg
    have := (cut x mx).2.1
    omega
  · intro qs b b' new chain' wrote room
    obtain rfl := chain_same chain chain'
    have apart := List.pairwise_reverse.mp (stack_apart stack)
    have known : ∀ p ∈ ps, ∃ r, Places layout.eh osec layout.outsecs p r ∧ r.at.val = place osec+layout.eh.base.val+p.offset.val := fun p m => by
      obtain ⟨⟨own,e,len,back,ready⟩,code,site⟩ := attached p m
      obtain ⟨r,_,_,places,at_,_⟩ := goes (linked (List.ne_nil_of_mem m)) ready site
      exact ⟨r,places,at_⟩
    obtain ⟨rows',_,each,others⟩ := wrote_all apart known wrote
    refine ⟨FramePlans.wrote_length wrote,?_,fun g mg => ?_,fun i out => others i fun p m inside => ?_⟩
    · rw [strip_rows strip]
      have back : new.reverse = rs.flatMap Rec.rows := by
        have a := List.forall₂_reverse_iff.mpr rows'
        generalize ps.reverse = l at a rows
        generalize new.reverse = u at a
        generalize rs.flatMap Rec.rows = v at rows
        clear * - a rows
        induction a generalizing v with
        | nil => cases rows; rfl
        | cons h _ ih =>
          cases rows with
          | cons h' rest =>
            obtain ⟨r,⟨_,_,x,y,z⟩,rfl⟩ := h
            obtain ⟨r',⟨_,_,x',y',z'⟩,rfl⟩ := h'
            obtain rfl := (Result.ok_injective (x.symm.trans x'))
            obtain rfl := (Result.ok_injective (y.symm.trans y'))
            obtain rfl := core.result.Result.Ok.inj (Result.ok_injective (z.symm.trans z'))
            rw [ih _ rest]
      rw [← back]; exact (List.reverse_perm new).symm
    · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mg
      obtain ⟨p,mp,r,places,lo,hi,is⟩ := from_ x mx
      refine ⟨x,mx,rfl,?_⟩
      rw [← is,← each p (List.mem_reverse.mp mp) r places,List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega)]
      congr 2; omega
    · obtain ⟨lo,hi⟩ := stack_in stack p (List.mem_reverse.mpr m)
      obtain ⟨x,mx,h⟩ : ∃ x ∈ rs, x.frag.out_off.val ≤ i-(place osec+layout.eh.base.val) ∧ i-(place osec+layout.eh.base.val) < x.frag.out_off.val+x.frag.len.val :=
        strip_covers strip _ (by omega) (by omega)
      exact out x.frag (List.mem_map_of_mem mx) (by omega)
end

/-- A part of a span that nothing changes. -/
theorem constant_part {cs : Case} {a b n m flags : Nat} (whole : cs.constant a n flags = true) (lo : a ≤ b) (hi : b+m ≤ a+n) (still : cs.file.still b m = true) :
    cs.constant b m flags = true := by
  simp only [Case.constant,Bool.and_eq_true,Bool.not_eq_true'] at whole ⊢
  obtain ⟨⟨allows,calm⟩,_⟩ := whole
  refine ⟨⟨?_,?_⟩,still⟩
  · unfold SystemLink.View.allows at allows ⊢
    rw [List.any_eq_true] at allows ⊢
    obtain ⟨x,mx,h⟩ := allows
    refine ⟨x,mx,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1,by omega⟩,by omega⟩
  · exact Case.writable_part calm lo hi

/-- `Own` is about nothing but Bald's own records. -/
theorem own_same {σ : Type} [bald_output_apply_eh.Foreign σ] [bald_output_apply_eh.Calls σ] {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)}
    {osec : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := σ)} {frags own : List FrameBody.Frag} {S S' : FrameBody.Frag → List Std.U8 → Prop}
    {new new' : FrameBody.Frag → FrameBody.Rows} (h : FrameBody.Own layout osec frags own S new) (same : ∀ g ∈ own, S' g = S g ∧ new' g = new g) :
    FrameBody.Own layout osec frags own S' new' where
  behind := h.behind
  inside := h.inside
  stores chain wrote room := by
    obtain ⟨a,b,c,d⟩ := h.stores chain wrote room
    exact ⟨a,by rw [List.flatMap_congr fun g m => (same g m).2]; exact b,fun g m => by rw [(same g m).1]; exact c g m,d⟩

#print axioms filled_in
#print axioms header_step
#print axioms body_step
#print axioms goes
#print axioms describes
#print axioms sited
#print axioms strip_own
#print axioms plt_records
#print axioms wrote_all
#print axioms owns
#print axioms constant_part
end FramePlt
