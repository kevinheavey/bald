import FrameCollected
import FrameThreadPlaces

/-! The writer finds each record that the collector kept: its bytes, its header, and the relocation of its code address. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open LinkObjects LinkReference LinkReference.Frames Relr.Elf Relr.Elf.Objects
open FrameWriter FrameWriteRun
namespace FrameServed
variable {σ : Type} [Foreign σ]

theorem sym_exact (r : bald_elf_abi.Rela) : ∃ s, bald_elf_abi.Rela.sym r = ok s ∧ s.val = r.r_info.val/2^32 := by
  have wide : r.r_info.val < 2^64 := r.r_info.hBounds
  have high : (⟨r.r_info.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64).val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨run,is⟩ := FrameParse.thin64 (v := ⟨r.r_info.bv >>> (32#i32 : Std.I32).toNat⟩) (by rw [high]; omega)
  refine ⟨_,?_,is.trans high⟩
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro
    (Straight.shr r.r_info _ (show 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < UScalarTy.U64.numBits by decide))
    (Straight.shrU64 r.r_info _ (show 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < 64 by decide))) @pure_
  simp only [bald_elf_abi.Rela.sym,both,bind_ok,run,core.result.Result.expect]

theorem kind_exact (r : bald_elf_abi.Rela) : ∃ k, bald_elf_abi.Rela.rtype r = ok k ∧ k.val = r.r_info.val%2^32 := by
  have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
    change r.r_info.val &&& (2^32-1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  obtain ⟨run,is⟩ := FrameParse.thin64 (v := r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX) (by rw [low]; omega)
  refine ⟨_,?_,is.trans low⟩
  simp only [bald_elf_abi.Rela.rtype,lift,bind_ok,run,core.result.Result.expect]

/-- The writer's copy of a record of the collector. -/
def kind : _root_.bald_eh_frame_collect.bald_layout_script_types.FragKind → bald_layout_script_types.FragKind
  | .Cie r => .Cie r
  | .Fde c e => .Fde c e

def ident (s : _root_.bald_eh_frame_collect.bald_input_types.InputSectionId) : bald_input_types.InputSectionId := ⟨s.file,s.section⟩

def frag (f : _root_.bald_eh_frame_collect.bald_layout_script_types.Frag) : bald_layout_script_types.Frag :=
  ⟨ident f.section,f.in_off,f.len,f.out_off,kind f.kind⟩

/-- `r` is the relocation at `q` in the file `b`. -/
structure Row (b : ByteArray) (r : bald_elf_abi.Rela) (q : Nat) : Prop where
  offset : r.r_offset.val = number b q 8
  symbol : r.r_info.val/2^32 = number b (q+12) 4
  kind : r.r_info.val%2^32 = number b (q+8) 4
  addend : number b (q+16) 8 < 2^63 → r.r_addend.val = number b (q+16) 8

variable [Calls σ]

/-- Symbol `n` of file `file` is local. Its section is neither divided to merge its contents nor has it lost bytes. -/
structure Whole (layout : EhLayout (σ := σ)) (obj : bald_input_types.ObjectFile (σ := σ)) (file : bald_input_types.FileId) (n : bald_input_types.SymbolId) : Prop where
  own : n.val < obj.first_global.val
  symbol : ∃ y, Slice.index_usize obj.symbols (UScalar.cast .Usize n) = ok y
  home : ∃ «section» row placement mark, bald_input_types.ObjectFile.sym_real_section obj (UScalar.cast .Usize n) = ok (some «section») ∧
    Slice.index_usize layout.placements (UScalar.cast .Usize file) = ok row ∧ Slice.index_usize row (UScalar.cast .Usize «section») = ok placement ∧
    bald_layout_placement.PlacementTarget.MERGE (σ := σ) = ok mark ∧
    bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq (σ := σ) placement.out_sec mark = ok false
  /-- `Deletions` has nothing for the section. -/
  empty : ∃ e, bald_layout_placement.Deletions.is_empty (σ := σ) layout.deletions = ok e
  remap : ∀ at_ base a, bald_layout_placement.Deletions.remap_addend (σ := σ) layout.deletions at_ base a 0#i64 = ok a

/-- **`section_target` keeps the address and the addend of such a symbol**, and it is no import. -/
theorem target_exact {layout : EhLayout (σ := σ)} {obj : bald_input_types.ObjectFile (σ := σ)} {file : bald_input_types.FileId} {n : bald_input_types.SymbolId}
    (whole : Whole layout obj file n) (v : Std.U64) (a : Std.I64) :
    EhLayout.imported layout obj ⟨file,n⟩ = ok false ∧ EhLayout.section_target layout obj ⟨file,n⟩ v a = ok (.Ok (v,a)) := by
  obtain ⟨own,⟨y,symbol⟩,⟨«section»,row,placement,mark,home,at_,one,merge,other⟩,⟨e,empty⟩,remap⟩ := whole
  constructor
  · have few : Std.Usize.checked_sub (UScalar.cast .Usize n) obj.first_global = none := by
      have spec := Std.Usize.checked_sub_bv_spec (UScalar.cast .Usize n) obj.first_global
      have wide : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
      cases h : Std.Usize.checked_sub (UScalar.cast .Usize n) obj.first_global with
      | none => rfl
      | some x => rw [h] at spec; have := spec.1; omega
    unfold EhLayout.imported
    simp only [bald_input_types.SymbolId.index,bind_ok,lift,few]
  · unfold EhLayout.section_target
    split
    · rfl
    simp only [empty,bind_ok,lift,bald_input_types.SymbolId.index,bald_input_types.FileId.index,bald_input_types.SectionId.index,symbol,
      bald_elf_abi.Sym.sym_type,home,bald_layout_placement.Placements.at,at_,one,bald_layout_placement.MERGE_SEC,merge,other,bald_input_types.InputSectionId.new,remap,core.slice.Slice.is_empty]
    repeat' split
    all_goals first | rfl | simp_all

/-- What the writer reads of the section that is `p` for the reference and `s` for Bald. The link keeps the code sections of `kept`,
and `l` gives them their addresses. -/
structure Serves (c : FragContext (σ := σ)) (link : List ByteArray) (kept : Nat → Bool) (l : LinkPlan.Layout) (p : Part) (s : InputFrames (σ := σ)) : Prop where
  finds : FragContext.open c s.id = ok (.Ok s)
  machine : s.obj.e_machine = 62#u16
  file : ∀ b f t, link[p.block.id/LinkIndex.stride]? = some b → readInfoAs 8 1 b = .ok f → f.sections[p.block.id%LinkIndex.stride]? = some t →
    t.size < 2^32-16 ∧ (∃ file, LinkBytes.bytes file = b ∧ EhFrame.Holds file t s.bytes) ∧ List.Forall₂ (Row b) (FrameTake.held (relas s)) (rowOffsets f t)
  /-- The symbol of a code section leads to the place of that section in the output. -/
  target : ∀ b f, link[p.block.id/LinkIndex.stride]? = some b → readInfoAs 8 1 b = .ok f → ∀ (n : Std.U32) sym (a : Std.I64), f.symbols[n.val]? = some sym →
    sym.info = 3 → sym.value = 0 → kept (sym.sect+LinkIndex.stride*(p.block.id/LinkIndex.stride)) = true → 0 ≤ a.val →
    ∃ v flags file, s.values.val[n.val]? = some v ∧ s.symbol_flags.val[n.val]? = some flags ∧ bald_input_types.SymbolValue.get v flags = ok (some v) ∧
      bald_input_types.InputSectionId.impl.file s.id = ok file ∧ Whole c.layout s.obj file n ∧
      v.val = (LinkPlan.atId l (sym.sect+LinkIndex.stride*(p.block.id/LinkIndex.stride))).address

theorem sorted {c : FragContext (σ := σ)} {link : List ByteArray} {kept : Nat → Bool} {l : LinkPlan.Layout} {p : Part} {s : InputFrames (σ := σ)}
    (serves : Serves c link kept l p s) (valid : FrameReads.Valid link p) : Opened c s := by
  obtain ⟨b,f,t,file,info,section_,valid⟩ := valid
  obtain ⟨_,_,rows⟩ := serves.file b f t file info section_
  refine ⟨serves.finds,?_⟩
  simp only [Cfi.valid,Bool.and_eq_true] at valid
  have apart := (FrameReads.one_each valid.2).2
  unfold offsets
  rw [List.pairwise_map]
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
  have at_ (k) (hk : k < (FrameTake.held (relas s)).length) := (List.forall₂_iff_get.mp rows).2 k hk (rows.length_eq ▸ hk)
  have := (List.pairwise_iff_getElem.mp apart i j (rows.length_eq ▸ hi) (rows.length_eq ▸ hj) lt).1
  have one := (at_ i hi).offset
  have two := (at_ j hj).offset
  simp only [List.get_eq_getElem] at one two
  omega

/-- A part of the section in the file. -/
theorem read_part {file : List Std.U8} {t : Section} {data : Slice Std.U8} (holds : EhFrame.Holds file t data) (off n : Nat) (fits : off+n ≤ t.size) :
    ((data.val.drop off).take n).map (·.val) = Relr.Store.read (bytes (LinkBytes.bytes file)) (t.start+off) n := by
  have size := holds.length
  have room := holds.1
  rw [holds.2]
  refine List.ext_getElem (by simp [Relr.Store.read]; omega) fun i a b => ?_
  have lt : i < n := by simp [Relr.Store.read] at b; exact b
  simp only [Relr.Store.read,List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_range]
  rw [FrameCollected.byte file _ (by omega)]
  simp only [Nat.add_assoc]

/-- The writer has the bytes of the record `f` as `raw`. -/
theorem here {c : FragContext (σ := σ)} {s : InputFrames (σ := σ)} (opened : Opened c s) (machine : s.obj.e_machine = 62#u16) {f : bald_layout_script_types.Frag}
    (id : s.id = f.section) (inside : f.in_off.val+f.len.val ≤ s.bytes.val.length) (small : f.in_off.val+f.len.val < 2^32) {place : Std.U64}
    (at_ : place.val = c.osec.addr.val+c.layout.eh.base.val+f.out_off.val) :
    ∃ raw : Slice Std.U8, Here false c f s raw place ∧ raw.val = (s.bytes.val.drop f.in_off.val).take f.len.val := by
  have fits : ((s.bytes.val.drop f.in_off.val).take f.len.val).length ≤ Std.Usize.max := by have := s.bytes.property; simp; omega
  exact ⟨.from _ fits,⟨id,machine,opened,inside,small,Slice.from_val _ _,at_,rfl⟩,Slice.from_val _ _⟩

/-- **Every record of the collector is one that the writer can write** (`FrameStored.Link.sources`). -/
theorem source {c : FragContext (σ := σ)} {link : List ByteArray} {ps : List Part} {kept : Nat → Bool} {l : LinkPlan.Layout}
    {id : Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId} (serves : ∀ p ∈ ps, ∃ s, s.id = ident (id p) ∧ Serves c link kept l p s)
    {first : bald_layout_script_types.Frag} (head : c.layout.eh.frags.val[0]? = some first) (front : first.out_off.val = 0)
    {g : _root_.bald_eh_frame_collect.bald_layout_script_types.Frag} {off : Nat} {q : FrameImage.Piece} (shown : FrameRecords.Shown link ps kept id l g (off,q))
    (room : off+q.size < 2^32-16) (low : c.osec.addr.val+c.layout.eh.base.val+off+q.size < 2^63) (near : ∀ live, q = .fde Cfi.cie 0 live → live.span.start < 2^63) :
    Source c (frag g) q := by
  have spot : ∃ place : Std.U64, place.val = c.osec.addr.val+c.layout.eh.base.val+off :=
    ⟨UScalar.ofNatCore (c.osec.addr.val+c.layout.eh.base.val+off) (by simp only [UScalarTy.numBits]; omega),by simp⟩
  obtain ⟨place,isPlace⟩ := spot
  cases shown with
  | @cie _ p at_ len kind_ section_ in_ mine valid =>
    obtain ⟨s,ids,serves⟩ := serves p mine
    have opened := sorted serves valid
    obtain ⟨b,f,t,file_,info,sect,valid⟩ := valid
    obtain ⟨big,⟨file,rfl,holds⟩,rows⟩ := serves.file b f t file_ info sect
    have start := FrameCollected.lead holds big valid
    have fits := FrameParsed.room holds big valid
    have size := holds.length
    have len : g.len.val = 24 := len
    have isIn : (frag g).in_off.val = 0 := in_
    have isLen : (frag g).len.val = 24 := len
    simp only [FrameImage.Piece.size,show Cfi.cie.length = 24 from rfl] at room low
    obtain ⟨raw,here_,israw⟩ := here opened serves.machine (f := frag g) (place := place) (by rw [ids]; exact congrArg ident section_.symm)
      (by omega) (by omega) (isPlace.trans (by rw [show (frag g).out_off.val = off from at_]))
    have same : raw.val.map (·.val) = Cfi.cie := by rw [israw,isIn,isLen]; exact start
    have := Source.cie here_ (by simp only [frag,kind_,kind]) (by omega) (by omega) fun k y at_ _ lt => by
      simp only [Cfi.valid,Bool.and_eq_true] at valid
      have above := (FrameReads.one_each valid.2).1
      obtain ⟨hk,is⟩ := List.getElem?_eq_some_iff.mp at_
      have row := (List.forall₂_iff_get.mp rows).2 k hk (rows.length_eq ▸ hk)
      have := above _ (List.getElem_mem (rows.length_eq ▸ hk))
      have o := row.offset
      simp only [List.get_eq_getElem,is] at o
      omega
    rwa [same] at this
  | @fde _ p i r at_ len kind_ section_ in_ mine shows_ live =>
    obtain ⟨b,f,t,file_,info,sect,size_,inside,length,body,valid,stop,some_,q,mq,points⟩ := shows_
    obtain ⟨s,ids,serves⟩ := serves p mine
    have opened := sorted serves ⟨b,f,t,file_,info,sect,valid⟩
    obtain ⟨big,⟨file,rfl,holds⟩,rows⟩ := serves.file b f t file_ info sect
    have size := holds.length
    simp only [Cfi.valid,Bool.and_eq_true] at valid
    have apart := (FrameReads.one_each valid.2).2
    have isIn : (frag g).in_off.val = i.start.val := in_
    have isLen : (frag g).len.val = 16+r.instructions.length := len
    simp only [FrameImage.Piece.size,Audit.placed] at room low
    simp only at size_ inside stop length body
    have near := near _ rfl
    have ids' : s.id = (frag g).section := by rw [ids]; exact congrArg ident section_.symm
    obtain ⟨raw,here_,israw⟩ := here opened serves.machine (f := frag g) (place := place) ids'
      (by omega) (by omega) (isPlace.trans (by rw [show (frag g).out_off.val = off from at_]))
    have cut (k n) (h : k+n ≤ 16+r.instructions.length) : (raw.val.drop k).take n = (s.bytes.val.drop (i.start.val+k)).take n := by
      rw [israw,isIn,isLen,List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega)]
    have reads : FrameImage.Reads raw.val (Audit.placed l r) := by
      have long_ : raw.val.length = 16+r.instructions.length := by rw [israw,isIn,isLen,List.length_take,List.length_drop]; omega
      refine ⟨long_,?_,?_,?_⟩
      · have := holds.number i.start.val 4 (by omega)
        simp only [Cfi.stop] at stop
        rw [LeFields.word,cut 0 4 (by omega),Nat.add_zero,this]
        simp only [Audit.placed]; omega
      · have := holds.number (i.start.val+12) 4 (by omega)
        rw [LeFields.word,cut 12 4 (by omega),this,← Nat.add_assoc,length]; rfl
      · have := read_part holds (i.start.val+16) r.instructions.length (by omega)
        rw [← cut 16 _ (by omega),← Nat.add_assoc,body,List.take_of_length_le (by rw [List.length_drop,long_]; omega)] at this
        exact this
    obtain ⟨j,hj,isq⟩ := List.getElem_of_mem mq
    have hj' : j < (FrameTake.held (relas s)).length := rows.length_eq ▸ hj
    have row (k) (hk : k < (FrameTake.held (relas s)).length) := (List.forall₂_iff_get.mp rows).2 k hk (rows.length_eq ▸ hk)
    have one := row j hj'
    simp only [List.get_eq_getElem,isq] at one
    generalize isx : (FrameTake.held (relas s))[j] = x at one
    have known : (FrameTake.held (relas s))[j]? = some x := by rw [← isx]; exact List.getElem?_eq_getElem hj'
    obtain ⟨sym,isSym,func,zero,code⟩ := points.symbol
    obtain ⟨n,named,isn⟩ := sym_exact x
    obtain ⟨k2,kind2,isk⟩ := kind_exact x
    obtain rfl : k2 = 2#u32 := UScalar.eq_of_val_eq (by rw [isk,one.kind,points.kind]; rfl)
    have nis : n.val = number (LinkBytes.bytes file) (q+12) 4 := isn.trans one.symbol
    have add := points.addend
    have addend_ := one.addend (add ▸ points.low)
    obtain ⟨v,flags,home,isv,isf,get,isHome,whole,sum⟩ := serves.target _ f file_ info n sym x.r_addend (by rw [nis]; exact isSym) func zero
      (code ▸ live) (by rw [addend_]; omega)
    obtain ⟨imported,targets⟩ := target_exact whole v x.r_addend
    have start : ∃ a : Std.U64, a.val = (Audit.placed l r).span.start := ⟨UScalar.ofNatCore (Audit.placed l r).span.start (by simp only [UScalarTy.numBits]; omega),by simp⟩
    obtain ⟨start,isStart⟩ := start
    have cie : ∃ a : Std.U64, a.val = c.osec.addr.val+c.layout.eh.base.val := ⟨UScalar.ofNatCore (c.osec.addr.val+c.layout.eh.base.val) (by simp only [UScalarTy.numBits]; omega),by simp⟩
    obtain ⟨cieAddr,isCie⟩ := cie
    obtain ⟨back,back_,_⟩ := FrameField.points_back place cieAddr cieAddr off 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    have := Source.fde here_ (by simp only [frag,kind_,kind]) (g := first) (by exact head) reads known (cie := 0#u32) (symbol := v) (addend := x.r_addend)
      (fun record => ⟨kind2,by rw [one.offset,points.place]; simp only [fields]; omega,n,v,flags,home,named,by simp only [fields]; rw [← ids']; exact isHome,isv,isf,get,imported,targets⟩)
      (fun k y at_ ne lo hi => by
        exfalso
        obtain ⟨hk,is⟩ := List.getElem?_eq_some_iff.mp at_
        have other := (row k hk).offset
        simp only [List.get_eq_getElem,is] at other
        have place_ : number (LinkBytes.bytes file) q 8 = i.start.val+8 := points.place
        rcases Nat.lt_or_gt_of_ne ne with lt | gt
        · have := (List.pairwise_iff_getElem.mp apart k j (rows.length_eq ▸ hk) hj lt).1
          rw [isq] at this; omega
        · have := (List.pairwise_iff_getElem.mp apart j k hj (rows.length_eq ▸ hk) gt).2 i.start.val (by rw [isq]; omega)
          omega)
      (by rw [sum,addend_,← add,← code]; simp [Audit.placed]) (by rw [front]; omega) (by omega) (by rw [show (frag g).out_off.val = off from at_]; omega) ⟨near,by omega⟩ isStart
      (by simp only [Audit.placed]; omega) (by rw [front]; exact isCie) back_ Cfi.cie
    rwa [front] at this

/-- **The records of the collector are where the writer looks for them, and it can write each.** These are `places` and `sources` of `FrameStored.Link`. -/
theorem found {c : FragContext (σ := σ)} {link : List ByteArray} {ps : List Part} {kept : Nat → Bool} {l : LinkPlan.Layout}
    {id : Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId} (serves : ∀ p ∈ ps, ∃ s, s.id = ident (id p) ∧ Serves c link kept l p s)
    {fs : List _root_.bald_eh_frame_collect.bald_layout_script_types.Frag} {rs : List Frames.Record}
    (shown : List.Forall₂ (FrameRecords.Shown link ps kept id l) fs (FrameImage.spots 0 (FrameRecords.pieces l rs))) (carried : c.layout.eh.frags.val = fs.map frag)
    (room : ((FrameRecords.pieces l rs).map FrameImage.Piece.size).sum < 2^32-16)
    (low : c.osec.addr.val+c.layout.eh.base.val+((FrameRecords.pieces l rs).map FrameImage.Piece.size).sum < 2^63)
    (near : ∀ r ∈ rs, (Audit.placed l r).span.start < 2^63) :
    c.layout.eh.frags.val.map (fun f => (f.out_off.val,f.len.val)) = (FrameImage.spots 0 (FrameRecords.pieces l rs)).map (fun s => (s.1,s.2.size)) ∧
      ∀ (i off : Nat) f p, c.layout.eh.frags.val[i]? = some f → (FrameImage.spots 0 (FrameRecords.pieces l rs))[i]? = some (off,p) → Source c f p := by
  refine ⟨?_,fun i off f p at_ spot => ?_⟩
  · rw [carried,List.map_map,← FrameRecords.shown_places shown]; rfl
  have stop := FrameThreadPlaces.spots_end _ 0 i off p spot
  have get (k : Nat) {g x} (hg : fs[k]? = some g) (hx : (FrameImage.spots 0 (FrameRecords.pieces l rs))[k]? = some x) : FrameRecords.Shown link ps kept id l g x := by
    obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp hg
    obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact (List.forall₂_iff_get.mp shown).2 k a b
  obtain ⟨g,first,isg⟩ : ∃ g, fs[0]? = some g ∧ FrameRecords.Shown link ps kept id l g (0,.cie Cfi.cie) := by
    have front : (FrameImage.spots 0 (FrameRecords.pieces l rs))[0]? = some (0,.cie Cfi.cie) := rfl
    have some_ : 0 < fs.length := by rw [shown.length_eq]; exact (List.getElem?_eq_some_iff.mp front).1
    exact ⟨fs[0],List.getElem?_eq_getElem some_,get 0 (List.getElem?_eq_getElem some_) front⟩
  have front : (frag g).out_off.val = 0 := by cases isg; assumption
  rw [carried,List.getElem?_map] at at_
  obtain ⟨f,here_,rfl⟩ := Option.map_eq_some_iff.mp at_
  refine source serves (first := frag g) (by rw [carried,List.getElem?_map,first]; rfl) front (get i here_ spot) (by omega) (by omega) fun live is => ?_
  subst is
  rcases List.mem_cons.mp (List.mem_of_getElem? spot) with h | h
  · cases h
  · obtain ⟨r,m,is⟩ := FrameRecords.spots_fde l _ _ _ _ h
    cases is
    exact near r m

#print axioms target_exact
#print axioms sorted
#print axioms source
#print axioms found
end FrameServed
