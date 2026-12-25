import FrameFilled

/-! Each record that Bald takes over from an input is what the claim calls it: a header, or the description of a function that leads back to its header. The facts
about the input that this needs are in `Header` and `Entry`. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open SystemLink.Meaning (Case)
open SystemLink.Frames (Piece personality readable)
open SystemLink.Stages (Copied)
open FrameField FrameFields FrameWriter FrameWritten FrameCopied FrameWriteRun
open FrameWrittenRun (Shows)
open FrameBody (Frag Rows numbers)
open FrameFilled (Parts Record)
namespace FrameTaken
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What Bald's writer knows about a record: the input section, the bytes there, the address in the output, and what each relocation asks for. -/
structure Data (σ : Type) [Foreign σ] [Calls σ] where
  s : InputFrames (σ := σ)
  raw : Slice Std.U8
  place : Std.U64
  what : Plan

/-- The record `r` of input `i` is the fragment `f`: the same bytes, and the same relocations, which lead to the symbols of the claim. Bald writes equal headers of
several inputs only once, so `f` can come from another input than `i`. -/
structure Taken (cs : Case) (c : FragContext (σ := σ)) (base : Nat) (i : Nat) (f : Frag) (r : SystemLink.Frames.Record) (d : Data σ) : Prop where
  here : Here false c f d.s d.raw d.place
  planned : ∀ record, Planned c record f d.s d.raw d.place d.what
  alone : Alone d.s f d.what
  behind : ∀ j y, Row d.s f j y → ∀ k at_ v n, d.what j = some (k,at_,v,n) → 8 ≤ at_.val
  sized : d.raw.val.length = r.size
  long_ : 8 ≤ r.size
  length : Stub.unsigned (d.raw.val.take 4) = r.size-4
  input : ∀ q (h : q < d.raw.val.length), Relr.Elf.bytes (cs.data i).data (r.start+q) = d.raw.val[q].val
  address : c.osec.addr.val+c.layout.eh.base.val = base
  room : base+f.out_off.val+r.size < 2^64
  references : ∀ x ∈ r.relocs, r.start ≤ x.offset ∧ x.offset+4 ≤ r.start+r.size ∧ ∃ (kind : bald_output_eh_reloc.EhReloc) (j : Nat) (y : bald_elf_abi.Rela) (at_ : Std.Usize) (value : Std.U64) (addend : Std.I64)
    (symbol : Nat), Row d.s f j y ∧ x.offset = r.start+at_.val ∧ d.what j = some (kind,at_,value,addend) ∧ Leads cs i x kind value addend symbol
  none_else : ∀ j y, Row d.s f j y → ∀ k at_ v n, d.what j = some (k,at_,v,n) → ∃ x ∈ r.relocs, x.offset = r.start+at_.val ∧ Means x.code k
  fixed : cs.constant (base+f.out_off.val) f.len.val 4 = true

namespace Taken
variable {cs : Case} {c : FragContext (σ := σ)} {base p i : Nat} {f : Frag} {r : SystemLink.Frames.Record} {d : Data σ}

theorem len (t : Taken cs c base i f r d) : f.len.val = r.size := by
  rw [← t.sized,t.here.raw,List.length_take,List.length_drop]; have := t.here.inside; omega

theorem spot (t : Taken cs c base i f r d) : d.place.val = base+f.out_off.val := by rw [t.here.place,t.address]

/-- Its bytes in the file are a copy in the sense of the claim. -/
theorem copied {free : Nat → Prop} (t : Taken cs c base i f r d) (only_ : ∀ q, free q → 4 ≤ q ∧ q < 8) {o : List Std.U8} (wrote : Wrote d.s f d.place d.what free d.raw.val o)
    (region : Region cs (base+f.out_off.val) (p+f.out_off.val) o) : Copied cs i r (base+f.out_off.val) (p+f.out_off.val) := by
  refine FrameCopied.copied wrote region t.spot t.sized t.long_ ?_ (fun q h => (only_ q h).2) t.input (by rw [wrote.length,t.sized]; exact t.room) t.references t.none_else
  have := FrameLists.kept wrote 0 4 (fun q _ lt h => by have := only_ q h; omega) fun j y row k at_ v n is => by have := t.behind j y row k at_ v n is; omega
  rw [List.drop_zero,List.drop_zero] at this
  rw [this]; exact t.length
end Taken

/-- A header. -/
structure Header (cs : Case) (c : FragContext (σ := σ)) (base i : Nat) (f : Frag) (r : SystemLink.Frames.Record) (d : Data σ) : Prop extends Taken cs c base i f r d where
  kind : f.kind = .Cie 0#u32
  zero : Stub.unsigned ((d.raw.val.drop 4).take 4) = 0

/-- The bytes of a header. -/
def isHeader (f : Frag) (d : Data σ) (o : List Std.U8) : Prop := Wrote d.s f d.place d.what (fun _ => False) d.raw.val o

theorem Header.shows_ {cs : Case} {c : FragContext (σ := σ)} {base i : Nat} {f : Frag} {r : SystemLink.Frames.Record} {d : Data σ} (h : Header cs c base i f r d)
    (linked : Stored σ) (fixed : Static c) {part : Slice Frag} {n : Nat} (at_ : part.val[n]? = some f) : Shows c part (collects c) n f.len.val (isHeader f d) [] :=
  FrameWrittenRun.cie_shows linked fixed at_ h.here h.kind (by rw [h.len]; have := h.long_; omega) h.planned h.alone

/-- **A header of the inputs is a header for the claim.** -/
theorem Header.record {cs : Case} {c : FragContext (σ := σ)} {base p i : Nat} {f : Frag} {r : SystemLink.Frames.Record} {d : Data σ} (h : Header cs c base i f r d)
    {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {frags : List Frag} (mem : f ∈ frags) (bytes : S f = isHeader f d) (rows : new f = []) :
    Record cs base p S new frags f ⟨r.size,none⟩ := by
  refine ⟨h.len.symm,fun parts => ?_,by rw [rows]; rfl,h.fixed⟩
  obtain ⟨o,is,len,region⟩ := parts f mem
  rw [bytes] at is
  have copy := h.toTaken.copied (fun _ h => h.elim) is region
  exact ⟨FrameLists.header is region copy (len.trans h.len) h.behind h.zero,fun yes => by cases yes⟩

/-- The description of a function, whose header is the fragment `g` before it. -/
structure Entry (cs : Case) (c : FragContext (σ := σ)) (base i : Nat) (f : Frag) (r : SystemLink.Frames.Record) (d : Data σ) (g : Frag) (h : SystemLink.Frames.Record) (e : Data σ)
    (back : Std.U32) (start : Std.U64) (size enc w : Nat) : Prop extends Taken cs c base i f r d where
  header : Header cs c base i g h e
  owner : ∃ (cie : bald_layout_script_types.EhFrameFragmentId) (code : Std.U8), f.kind = .Fde cie code ∧ code.val = enc ∧ c.layout.eh.frags.val[cie.val]? = some g
  before : g.out_off.val < f.out_off.val+4
  points : ∀ cie : Std.U64, cie.val = base+g.out_off.val → _root_.bald_output_eh_reloc.cie_pointer d.place cie = ok (some back)
  distance : back.val = f.out_off.val+4-g.out_off.val
  width : SystemLink.Frames.pointerSize .x86 enc = some w
  wide : 8+2*w ≤ r.size ∧ 16 ≤ r.size
  reads : ∀ out, Described d.s f d.place d.what back d.raw.val out → SystemLink.Frames.address (LinkBytes.bytes (out.drop 8)) enc 0 (d.place.val+8) = .ok start.val ∧
    SystemLink.Frames.extent (LinkBytes.bytes (out.drop 8)) enc 0 = .ok size
  fit : readable (cs.data i).data .x86 h.start (h.start+h.size) = true
  whole : h.start+h.size ≤ (cs.data i).data.size
  calm : ∀ s ∈ h.relocs, ∀ rule, SystemLink.X86.rule s.code = some rule → ∀ q, s.offset-h.start ≤ q → q < s.offset-h.start+rule.width →
    ∃ f ∈ personality (cs.data i).data h.start, f.1 ≤ h.start+q ∧ h.start+q < f.1+f.2
  encodes : SystemLink.Frames.encoding (cs.data i).data h.start = .ok enc
  still : ∀ s ∈ r.relocs, ∀ rule, SystemLink.X86.rule s.code = some rule → s.offset-r.start+rule.width ≤ 8+w ∨ 8+2*w ≤ s.offset-r.start
  extent_ : SystemLink.Frames.extent (cs.data i).data enc (r.start+8) = .ok size

/-- The bytes of a description. -/
def isEntry (f : Frag) (d : Data σ) (back : Std.U32) (o : List Std.U8) : Prop := Described d.s f d.place d.what back d.raw.val o

section
variable {cs : Case} {c : FragContext (σ := σ)} {base p i : Nat} {f g : Frag} {r h : SystemLink.Frames.Record} {d e : Data σ} {back : Std.U32} {start : Std.U64} {size enc w : Nat}

theorem Entry.shows_ (t : Entry cs c base i f r d g h e back start size enc w) (linked : Stored σ) (fixed : Static c) {part : Slice Frag} {n : Nat} (at_ : part.val[n]? = some f) :
    Shows c part (collects c) n f.len.val (isEntry f d back) (row (collects c) size start d.place) := by
  obtain ⟨cie,code,kind,rfl,owner⟩ := t.owner
  have low : base+g.out_off.val < 2^64 := by have := t.header.room; omega
  have cv : (⟨BitVec.ofNat 64 (base+g.out_off.val)⟩ : Std.U64).val = base+g.out_off.val := Nat.mod_eq_of_lt low
  have wide := t.wide
  have room := t.room
  exact FrameWrittenRun.fde_shows linked fixed at_ t.here kind owner t.planned t.alone t.behind (cieAddr := ⟨BitVec.ofNat 64 (base+g.out_off.val)⟩)
    (by rw [cv,t.address]) (t.points _ cv) (by rw [t.spot]; omega) t.width (by rw [t.len]; exact wide.1) t.reads

/-- **The description of a function in the inputs is one for the claim**, for the same code. -/
theorem Entry.record (t : Entry cs c base i f r d g h e back start size enc w) {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {frags : List Frag}
    (mf : f ∈ frags) (mg : g ∈ frags) (bytes : S f = isEntry f d back) (its : S g = isHeader g e) (all : collects c = true) (rows : new f = row (collects c) size start d.place) :
    Record cs base p S new frags f ⟨r.size,some ⟨start.val,size,base+f.out_off.val⟩⟩ := by
  have before := t.before
  have distance := t.distance
  refine ⟨t.len.symm,fun parts => ?_,?_,t.fixed⟩
  · obtain ⟨o,is,len,region⟩ := parts f mf
    obtain ⟨o',is',len',region'⟩ := parts g mg
    rw [bytes] at is
    rw [its] at is'
    have copy := t.toTaken.copied (fun _ h => h) is.wrote region
    have copy' := t.header.toTaken.copied (fun _ h => h.elim) is' region'
    have hl := t.header.long_
    have gl := t.header.len
    have fl := t.len
    have wide := t.wide
    refine ⟨FrameLists.description is region copy (len.trans t.len) copy' region' (len'.trans t.header.len) (by omega) (by omega) (by omega) (by omega) (by omega) t.fit t.whole t.calm t.encodes
      t.width wide.1 wide.2 t.still ?_ t.extent_,?_⟩
    · rw [← t.spot]; exact (t.reads o is).1
    · have := FrameLists.back (code := start.val) (n := size) (off := p) is region (by omega) is' region' (by omega) (by omega) (by omega) (by omega) t.header.behind t.header.zero
      rwa [len,t.len] at this
  · rw [rows,all]
    unfold row numbers SystemLink.Stages.spans
    have spot := t.spot
    by_cases z : size = 0
    · simp [z,SystemLink.Stages.spanOf]
    · simp [z,SystemLink.Stages.spanOf,SystemLink.Stages.Span.row,spot]
end

/-- What a description says: the distance to its header, the address of the code and its size, and in which header of the inputs its encoding is. -/
structure Says where
  back : Std.U32
  start : Std.U64
  size : Nat
  header : SystemLink.Frames.Record
  encoding : Nat

/-- What is known of a fragment: the input record that it is for the claim, what the writer knows, and what it says if it is a description. -/
structure Known (σ : Type) [Foreign σ] [Calls σ] where
  input : Nat
  record : SystemLink.Frames.Record
  data : Data σ
  entry : Option Says

section
/-- The bytes of the fragment in the output. -/
def Known.shape (k : Known σ) (f : Frag) : List Std.U8 → Prop := match k.entry with
  | none => isHeader f k.data
  | some x => isEntry f k.data x.back

/-- Its rows in the search table. -/
def Known.rows (k : Known σ) : Rows := match k.entry with
  | none => []
  | some x => row true x.size x.start k.data.place

/-- What the claim calls it. -/
def Known.piece (k : Known σ) (base : Nat) (f : Frag) : Piece := ⟨k.record.size,k.entry.map fun x => ⟨x.start.val,x.size,base+f.out_off.val⟩⟩

/-- All of this is right. -/
def Known.Right (cs : Case) (c : FragContext (σ := σ)) (base : Nat) (info : Frag → Known σ) (f : Frag) : Prop := match (info f).entry with
  | none => Header cs c base (info f).input f (info f).record (info f).data
  | some x => ∃ g ∈ c.layout.eh.frags.val, (info g).entry = none ∧ ∃ w,
      Entry cs c base (info f).input f (info f).record (info f).data g x.header (info g).data x.back x.start x.size x.encoding w

variable {cs : Case} {c : FragContext (σ := σ)} {base p : Nat} {info : Frag → Known σ}

theorem Known.shows_ (linked : Stored σ) (fixed : Static c) (collect : collects c = true) {f : Frag} (right : Known.Right cs c base info f) {part : Slice Frag} {n : Nat}
    (at_ : part.val[n]? = some f) : Shows c part (collects c) n f.len.val ((info f).shape f) (info f).rows := by
  unfold Known.Right at right
  unfold Known.shape Known.rows
  cases is : (info f).entry with
  | none => rw [is] at right; exact right.shows_ linked fixed at_
  | some x =>
    rw [is] at right
    obtain ⟨g,_,_,w,entry⟩ := right
    have := entry.shows_ linked fixed at_
    rw [collect] at this ⊢
    exact this

theorem Known.record_ (collect : collects c = true) {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {all : List Frag} (sub : ∀ f ∈ c.layout.eh.frags.val, f ∈ all)
    (agree : ∀ f ∈ c.layout.eh.frags.val, S f = (info f).shape f ∧ new f = (info f).rows) {f : Frag} (mem : f ∈ c.layout.eh.frags.val) (right : Known.Right cs c base info f) :
    Record cs base p S new all f ((info f).piece base f) := by
  obtain ⟨sh,an⟩ := agree f mem
  unfold Known.Right at right
  unfold Known.piece
  cases is : (info f).entry with
  | none => rw [is] at right; exact right.record (sub f mem) (by rw [sh]; simp only [Known.shape,is]) (by rw [an]; simp only [Known.rows,is])
  | some x =>
    rw [is] at right
    obtain ⟨g,mg,none_,w,entry⟩ := right
    exact entry.record (sub f mem) (sub g mg) (by rw [sh]; simp only [Known.shape,is]) (by rw [(agree g mg).1]; simp only [Known.shape,none_]) collect (by rw [an]; simp only [Known.rows,is,collect])

theorem Known.records (collect : collects c = true) {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {all : List Frag} (sub : ∀ f ∈ c.layout.eh.frags.val, f ∈ all)
    (agree : ∀ f ∈ c.layout.eh.frags.val, S f = (info f).shape f ∧ new f = (info f).rows) (right : ∀ f ∈ c.layout.eh.frags.val, Known.Right cs c base info f) :
    List.Forall₂ (Record cs base p S new all) c.layout.eh.frags.val
      (c.layout.eh.frags.val.map fun f => (info f).piece base f) := by
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun f mem => Known.record_ collect sub agree mem (right f mem)
end

open SystemLink.Stages (Described Listing) in
/-- A kept function `d` has a fragment at `a`. -/
structure Found (cs : Case) (base : Nat) (info : Frag → Known σ) (frags : List Frag) (d : Described) (a : Nat) (f : Frag) (x : Says) : Prop where
  mem : f ∈ frags
  entry : (info f).entry = some x
  at_ : a = base+f.out_off.val
  input : (info f).input = d.atom
  record : (info f).record = d.record
  header : x.header = d.header
  encoding : x.encoding = d.encoding
  size : x.size = d.size
  some_ : 0 < d.size
  owner : d.record.cie = some d.header.start
  rules : ∃ first, SystemLink.Frames.instructions cs.program.atoms[d.atom]!.data.data d.header.start d.encoding d.record.start = .ok first
  code : Listing.codeOf cs d = some x.start.val

section
variable {cs : Case} {c : FragContext (σ := σ)} {base p : Nat} {info : Frag → Known σ} {d : SystemLink.Stages.Described} {a : Nat} {f : Frag} {x : Says}

/-- The claim finds the record there. -/
theorem Found.written_ (found : Found cs base info c.layout.eh.frags.val d a f x) (right : ∀ f ∈ c.layout.eh.frags.val, Known.Right cs c base info f)
    (parts : FrameFilled.Parts cs base p (fun f => (info f).shape f) c.layout.eh.frags.val) : SystemLink.Stages.Listing.written cs d a = true := by
  have one := right f found.mem
  unfold Known.Right at one
  rw [found.entry] at one
  obtain ⟨g,mg,none_,w,t⟩ := one
  obtain ⟨o,is,len,region⟩ := parts f found.mem
  obtain ⟨o',is',len',region'⟩ := parts g mg
  simp only [Known.shape,found.entry] at is
  simp only [Known.shape,none_] at is'
  have copy := t.toTaken.copied (fun _ h => h) is.wrote region
  have copy' := t.header.toTaken.copied (fun _ h => h.elim) is' region'
  rw [found.input] at copy copy'
  rw [found.record] at copy
  rw [found.header] at copy'
  obtain ⟨first,rules⟩ := found.rules
  have before := t.before
  have distance := t.distance
  have wide := t.wide
  have fl := t.len
  rw [found.at_]
  refine FrameListed.listed found.owner rfl rules copy copy' is region (by omega) (by omega) (by omega) ?_ found.code
  rw [← found.encoding,← t.spot]
  exact (t.reads o is).1

/-- Its row is among those of the section. -/
theorem Found.has (found : Found cs base info c.layout.eh.frags.val d a f x) :
    ⟨x.start.val,d.size,a⟩ ∈ SystemLink.Stages.spans (c.layout.eh.frags.val.map fun f => (info f).piece base f) := by
  unfold SystemLink.Stages.spans
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_filterMap.mpr ⟨_,List.mem_map.mpr ⟨f,found.mem,rfl⟩,by simp only [Known.piece,found.entry,Option.map_some]; rfl⟩,?_⟩,?_⟩
  · simp [SystemLink.Stages.spanOf,found.size,found.at_]
  · have := found.some_; simp; omega
end

/-- Records that lie one after another have room in the section. -/
theorem fits_of_lined {size : Nat} (small : size < 2^64) : ∀ {frags : List Frag} {n : Nat}, FrameFilled.Lined n frags → n+(frags.map (·.len.val)).sum ≤ size →
    FrameRuns.Fits size n (frags.map fun f => (f.out_off,core.convert.num.FromU64U32.from f.len))
  | [], n, _, le => by simpa [FrameRuns.Fits] using le
  | f :: fs, n, ⟨at_,rest⟩, le => by
    simp only [List.map_cons,List.sum_cons] at le
    have wide : (core.convert.num.FromU64U32.from f.len : Std.U64).val = f.len.val := by simp
    have := fits_of_lined small rest (by omega)
    simp only [List.map_cons,FrameRuns.Fits,wide,at_]
    exact ⟨Nat.le_refl _,by omega,this⟩

theorem lined_left : ∀ {a b : List Frag} {n : Nat}, FrameFilled.Lined n (a ++ b) → FrameFilled.Lined n a
  | [], _, _, _ => trivial
  | _ :: _, _, _, ⟨at_,rest⟩ => ⟨at_,lined_left rest⟩

section
open FrameSections (bytes place)
open FrameStored (IsFile)
open bald_output_apply_eh (write_eh_frame)
open SystemLink.Stages (Described Listing Starts Disjoint spans Span)
variable {ρ : Type} [bald_output_apply_eh.Foreign ρ] [bald_output_apply_eh.Calls ρ]

/-- **After `write_eh_frame`, the claim about unwind data holds for the file**, if each fragment that the collector passes on is a header or a description of the
inputs (`Known.Right`), they lie one after another with an end mark behind the last, and each kept function has one (`Found`). -/
theorem taken_lists {par : bald_par.Par} {cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := ρ)} {preserve : Bool} {out image : FrameSections.Image}
    {files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := ρ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)}
    {osec hdr : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)} {c : FragContext (σ := σ)}
    (given : FrameBody.Given par cache out files layout osec hdr c) (linked : Stored σ) (fixed : Static c) (collect : collects c = true)
    {cs : Case} {info : Frag → Known σ} (right : ∀ f ∈ c.layout.eh.frags.val, Known.Right cs c (osec.addr.val+layout.eh.base.val) info f)
    {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} (agree : ∀ f ∈ c.layout.eh.frags.val, S f = (info f).shape f ∧ new f = (info f).rows)
    {own : List Frag} {ys : List Piece} (owned : FrameBody.Own layout osec c.layout.eh.frags.val own S new)
    (ownRecords : List.Forall₂ (Record cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) S new (c.layout.eh.frags.val ++ own)) own ys)
    (count : ((c.layout.eh.frags.val ++ own).flatMap new).length = layout.eh.fde_count.val) (short : layout.eh.fde_count.val < 2^32)
    (low : osec.addr.val+layout.eh.base.val < 2^63 ∧ hdr.addr.val+4 < 2^63 ∧ ∀ r ∈ (c.layout.eh.frags.val ++ own).flatMap new, r.1.val < 2^63 ∧ r.2.val < 2^63)
    (ran : write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) (file : IsFile cs.bytes (bytes image))
    (mapped : FrameFilled.Mapped cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) layout.eh.size.val hdr.addr.val (place hdr) layout.eh.fde_count.val)
    (lined : FrameFilled.Lined 0 (c.layout.eh.frags.val ++ own)) (length : layout.eh.size.val = ((c.layout.eh.frags.val ++ own).map (·.len.val)).sum+4) {xs : List Piece}
    (are : xs = (c.layout.eh.frags.val.map fun f => (info f).piece (osec.addr.val+layout.eh.base.val) f) ++ ys) (disjoint : Disjoint (spans xs)) {l : Listing} {ds : List Described}
    (list : l.length = ds.length) (found : ∀ x ∈ ds.zip l, ∃ f y, Found cs (osec.addr.val+layout.eh.base.val) info c.layout.eh.frags.val x.1 x.2 f y)
    (starts : cs.options.static = true → ∀ x ∈ cs.present, SystemLink.Frames.named (cs.data x.1) = true →
      Starts cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) xs (ds.zip l) x.1 x.2) : l.Lists cs ds := by
  have records := List.rel_append (Known.records collect (fun f m => List.mem_append_left _ m) agree right) ownRecords
  beta_reduce at records
  rw [← are] at records
  have total_ : SystemLink.Frames.total xs = ((c.layout.eh.frags.val ++ own).map (·.len.val)).sum := by
    unfold SystemLink.Frames.total
    refine congrArg List.sum ?_
    have : List.Forall₂ (fun (a : Nat) b => a = b) (xs.map (·.size)) ((c.layout.eh.frags.val ++ own).map (·.len.val)) := by
      rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      exact (records.imp fun f x r => r.size).flip
    exact List.forall₂_eq_eq_eq ▸ this
  have codes := FrameFilled.rows_of records
  have kept := fun (parts : FrameFilled.Parts cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) S (c.layout.eh.frags.val ++ own)) =>
    show FrameFilled.Parts cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) (fun f => (info f).shape f) c.layout.eh.frags.val from fun f m => by
    obtain ⟨o,is,rest⟩ := parts f (List.mem_append_left _ m)
    exact ⟨o,by have := (agree f m).1; rw [this] at is; exact is,rest⟩
  refine FrameFilled.filled_lists (S := S) (new := new) (own := own) (wrong := fun _ => True) given
    ⟨fun part i f at_ mem => by obtain ⟨a,b⟩ := agree f mem; rw [a,b]; exact Known.shows_ linked fixed collect (right f mem) at_,?_,?_,count,short⟩ owned low ran file mapped records lined (by rw [total_]; exact length) disjoint list
    (fun parts x m => by obtain ⟨f,y,this⟩ := found x m; exact this.written_ right (kept parts))
    (fun x m => by obtain ⟨f,y,this⟩ := found x m; exact ⟨_,this.code,by rw [are,SystemLink.Stages.spans_append]; exact List.mem_append_left _ this.has⟩) starts
  · unfold FrameWriteRun.spans alloc.vec.Vec.deref
    rw [Slice.from_val]
    exact fits_of_lined (size := layout.eh.size.val) layout.eh.size.hBounds (lined_left lined) (by
      have : (c.layout.eh.frags.val.map (·.len.val)).sum ≤ ((c.layout.eh.frags.val ++ own).map (·.len.val)).sum := by rw [List.map_append,List.sum_append]; exact Nat.le_add_right _ _
      rw [length]; exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans this (Nat.le_add_right _ 4)))
  · have : ((c.layout.eh.frags.val ++ own).flatMap new).map (·.1.val) = (spans xs).map (·.code) := by
      have := congrArg (List.map Prod.fst) codes
      simpa [numbers,Span.row,Function.comp_def] using this
    rw [this,List.Nodup,List.pairwise_map]
    exact disjoint.2.imp_of_mem fun ms mt either same => by
      have := disjoint.1 _ ms
      have := disjoint.1 _ mt
      omega
end

#print axioms Header.shows_
#print axioms Header.record
#print axioms Entry.shows_
#print axioms Entry.record
#print axioms Known.shows_
#print axioms Known.records
#print axioms Found.written_
#print axioms Found.has
#print axioms taken_lists
end FrameTaken
