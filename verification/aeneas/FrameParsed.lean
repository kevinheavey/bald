import CieRead
import EhFrameWalk
import FrameCies
import FrameLive
import FrameParse
import FramePc
import FrameRelocs

/-! In an input section that the reference accepts, the collector gets its CIE and the FDE of each relocation whose function the
link keeps. The reader, the CIE parser and the rest are the translations of the shipped crates. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
open Relr.Elf.Objects (Section FileInfo)
namespace FrameParsed

/-- The crates that `bald-eh-frame` calls. All errors are the same value. -/
inductive Shipped

instance : Foreign Shipped := ⟨Std.U32,Unit,Unit,_root_.bald_eh_frame_read.Records,_root_.bald_eh_frame_read.Record,
  _root_.bald_eh_frame_read.Error,_root_.bald_eh_frame_read.augmentation.CieError⟩

/-- `bald-eh-frame-read` is translated on its own and for its caller. -/
def entry : _root_.bald_eh_frame_read.Entry → bald_eh_frame_collect.bald_eh_frame_read.Entry
  | .Record r => .Record r
  | .Terminator n => .Terminator n

def scan : bald_eh_frame_collect.bald_eh_frame_read.augmentation.AugmentationScan → _root_.bald_eh_frame_read.augmentation.AugmentationScan
  | .All => .All
  | .UntilFirstR => .UntilFirstR

def format : _root_.bald_eh_frame_read.Format → bald_eh_frame_collect.bald_eh_frame_read.Format
  | .Dwarf32 => .Dwarf32
  | .Dwarf64 => .Dwarf64

instance : ForeignCalls Shipped where
  function0 _ := ok ()
  function1 _ := ok ()
  function2 _ _ := ok ()
  function3 := _root_.bald_eh_frame_read.Record.impl.offset
  function4 := _root_.bald_eh_frame_read.Record.end
  function5 := _root_.bald_eh_frame_read.Record.impl.id
  function6 r := do
    let f ← _root_.bald_eh_frame_read.Record.impl.format r
    ok (format f)
  function7 rs := do
    let (item,rs) ← EhFrame.next rs
    ok (item.map fun | .Ok e => .Ok (entry e) | .Err e => .Err e,rs)
  function8 bs e := _root_.bald_eh_frame_read.records bs (match e with | .Little => .Little | .Big => .Big)
  function9 bs word s := _root_.bald_eh_frame_read.augmentation.fde_encoding bs word (scan s)
  function10 := _root_.bald_eh_frame_pc_begin.range_extent
  function11 := _root_.bald_eh_frame_pc_begin.empty_range
  function12 _ := ok ()

variable {I O C K : Type} {inst : walk.Input I K} {watch : walk.Observer O C} {ctx : C} {input : I} {file : List Std.U8} {s : Section}
  {data : Slice Std.U8}

/-- One step of the walk over a record that the reader gives. -/
theorem step_record {r r' : _root_.bald_eh_frame_read.Records} {e : _root_.bald_eh_frame_read.Entry} {off stop id : Nat}
    (read : EhFrame.next r = ok (some (.Ok e),r')) (is : EhFrame.Is data.val off stop id e) (order : off ≤ stop) (inside : stop ≤ data.val.length) :
    ∃ x : walk.Span, walk.step (σ := Shipped) r = ok (.Ok (some x),r') ∧ x.start.val = off ∧ x.end.val = stop ∧ x.id.val = id := by
  obtain ⟨x,rfl,at_,number,dwarf,bytes⟩ := is
  obtain ⟨place,bs,num,fmt,idoff⟩ := x
  simp only at at_ number dwarf bytes
  subst dwarf
  have length : bs.val.length = stop-off := by rw [bytes]; simp; omega
  have mx := data.property
  obtain ⟨n,plus,wrap,sum⟩ := Straight.plusSize place (Slice.len bs) (by simp; omega)
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro plus wrap) @pure_
  refine ⟨⟨place,n,num⟩,?_,at_,by simp at sum; simp only; omega,number⟩
  simp only [walk.step,bald_eh_frame_collect.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next,ForeignCalls.function7,read,bind_ok,
    uncurry_apply_pair,Option.map,entry,core.result.Result.Insts.CoreOpsTry.branch,bald_eh_frame_collect.bald_eh_frame_read.Record.format,ForeignCalls.function6,
    _root_.bald_eh_frame_read.Record.impl.format,format,core.cmp.PartialEq.ne.trait_default,bald_eh_frame_collect.bald_eh_frame_read.Record.offset,ForeignCalls.function3,
    _root_.bald_eh_frame_read.Record.impl.offset,bald_eh_frame_collect.bald_eh_frame_read.Record.end,ForeignCalls.function4,_root_.bald_eh_frame_read.Record.end,
    bald_eh_frame_collect.bald_eh_frame_read.Record.id,ForeignCalls.function5,_root_.bald_eh_frame_read.Record.impl.id,both]
  have same : core.cmp.PartialEq.ne.default bald_eh_frame_collect.bald_eh_frame_read.Format.Insts.CoreCmpPartialEqFormat.eq .Dwarf32 .Dwarf32 = ok false := by
    simp [core.cmp.PartialEq.ne.default,bald_eh_frame_collect.bald_eh_frame_read.Format.Insts.CoreCmpPartialEqFormat.eq]
  simp only [same,bind_ok,Bool.false_eq_true,ite_false]

theorem step_end {r r' : _root_.bald_eh_frame_read.Records} (read : EhFrame.next r = ok (none,r')) :
    walk.step (σ := Shipped) r = ok (.Ok none,r') := by
  simp only [walk.step,bald_eh_frame_collect.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next,ForeignCalls.function7,read,bind_ok,
    uncurry_apply_pair,Option.map]

/-- The relocation that the reference reads at `p`. -/
def Row (b : ByteArray) (r : bald_elf_abi.Rela) (p : Nat) : Prop :=
  r.r_offset.val = Relr.Elf.number b p 8 ∧ r.r_info.val/2^32 = Relr.Elf.number b (p+12) 4 ∧ r.r_info.val%2^32 = Relr.Elf.number b (p+8) 4

/-- `bald-eh-frame-runs` too is translated on its own and for its caller. -/
def offsets (o : bald_eh_frame_collect.bald_eh_frame_runs.relocs.Offsets I) : _root_.bald_eh_frame_runs.relocs.Offsets I := ⟨o.count,o.offset⟩

def targets (t : bald_eh_frame_collect.bald_eh_frame_runs.live.Targets I) : _root_.bald_eh_frame_runs.live.Targets I := ⟨t.own,t.global,t.absolute⟩

theorem inside_same (o : bald_eh_frame_collect.bald_eh_frame_runs.relocs.Offsets I) (input : I) (first start stop : Std.Usize) :
    bald_eh_frame_collect.bald_eh_frame_runs.relocs.inside o input first start stop = _root_.bald_eh_frame_runs.relocs.inside (offsets o) input first start stop := rfl

theorem ordered_same (o : bald_eh_frame_collect.bald_eh_frame_runs.relocs.Offsets I) (input : I) (first stop : Std.Usize) :
    bald_eh_frame_collect.bald_eh_frame_runs.relocs.ordered_after o input first stop = _root_.bald_eh_frame_runs.relocs.ordered_after (offsets o) input first stop := rfl

theorem keeps_same (t : bald_eh_frame_collect.bald_eh_frame_runs.live.Targets I) (l : bald_eh_frame_collect.bald_eh_frame_runs.live.Last) (input : I) (s : Std.U32)
    (first : Std.Usize) (lld : Bool) :
    bald_eh_frame_collect.bald_eh_frame_runs.live.Last.keeps t l input s first lld = _root_.bald_eh_frame_runs.live.Last.keeps (targets t) l input s first lld := rfl

/-- What the walk asks and what the link answers, about the symbols that the relocations name. `here` says whether the section of a
symbol is dropped. -/
structure Asks (inst : walk.Input I K) (input : I) (data : Slice Std.U8) (relas : List bald_elf_abi.Rela)
    (here : Std.U32 → Option Bool) (key : K) : Prop where
  data : inst.data input = ok data
  rows : FrameRelocs.Lists (offsets inst.bald_eh_frame_runsrelocsOffsetsInst) input (relas.map (·.r_offset))
  rela : ∀ (i : Std.Usize) r, relas[i.val]? = some r → inst.rela input i = ok r
  empty : ∀ r ∈ relas, ∀ s : Std.U32, s.val = r.r_info.val/2^32 → ∃ b, inst.empty input s = ok b
  prefetch : ∀ i : Std.Usize, i.val ≤ relas.length → inst.prefetch input i = ok ()
  key : inst.key input 0#usize 24#usize 0#usize 0#usize = ok (.Ok key)
  symbols : ∀ r ∈ relas, ∀ s : Std.U32, s.val = r.r_info.val/2^32 → inst.bald_eh_frame_runsliveTargetsInst.own input s = ok (here s)

/-- The FDEs of the reference in the order of its relocations. One stays if its function's section does. -/
def Told (b : ByteArray) (f : FileInfo) (s : Section) (dropped : Nat → Bool) : Nat → List Nat → List FrameParse.Item → Prop
  | _, [], is => is = []
  | off, p :: ps, is => ∃ i rest, is = i :: rest ∧ i.start.val = off ∧ i.stop.val = LinkObjects.Cfi.stop b s off ∧
      (∃ sym, f.symbols[Relr.Elf.number b (p+12) 4]? = some sym ∧ i.stays = !dropped sym.sect) ∧
      Told b f s dropped (LinkObjects.Cfi.stop b s off) ps rest

theorem sym_exact (r : bald_elf_abi.Rela) : ∃ s, bald_eh_frame_collect.bald_elf_abi.Rela.sym r = ok s ∧ s.val = r.r_info.val/2^32 := by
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
  simp only [bald_eh_frame_collect.bald_elf_abi.Rela.sym,both,bind_ok,run,core.result.Result.expect]

theorem kind_exact (r : bald_elf_abi.Rela) : ∃ k, bald_eh_frame_collect.bald_elf_abi.Rela.rtype r = ok k ∧ k.val = r.r_info.val%2^32 := by
  have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
    change r.r_info.val &&& (2^32-1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  obtain ⟨run,is⟩ := FrameParse.thin64 (v := r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX) (by rw [low]; omega)
  refine ⟨_,?_,is.trans low⟩
  simp only [bald_eh_frame_collect.bald_elf_abi.Rela.rtype,lift,bind_ok,run,core.result.Result.expect]

/-- This CIE's encoding, whatever the policy. -/
theorem encoding (l : Slice Std.U8) (is : l.val.map (·.val) = LinkObjects.Cfi.cie) (big : Bool) (glob : Std.Usize)
    (p : bald_eh_frame_policy.Policy) (found : Found) :
    ∃ found', walk.pointers (σ := Shipped) l ⟨false,big,glob⟩ p found = ok (.Ok (27#u8,false),found') ∧ FrameParse.Same found found' := by
  have bytes : l.val = [20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,82#u8,0#u8,1#u8,120#u8,16#u8,1#u8,27#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8] := by
    refine List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h) (is.trans ?_)
    decide
  have scans (s : bald_eh_frame_collect.bald_eh_frame_read.augmentation.AugmentationScan) :
      _root_.bald_eh_frame_read.augmentation.fde_encoding l 8#usize (scan s) = ok (.Ok 27#u8) := by
    obtain ⟨out,run,gives⟩ := CieRead.encoding_exact l 8#usize (scan s)
    rw [bytes] at gives
    have made : CieRead.cie false (8#usize : Std.Usize).val (CieRead.first (scan s)) [20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,82#u8,0#u8,1#u8,120#u8,16#u8,1#u8,27#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8] = .ok ({ fde := 27#u8 },true) := by
      cases s <;> rfl
    rw [made] at gives
    cases out with
    | Ok x => rw [run,show x = 27#u8 from gives]
    | Err e => exact gives.elim
  obtain ⟨lld,pic,header,implied⟩ := p
  have a : (27#u8 &&& 15#u8 : Std.U8) = ⟨11#8⟩ := by decide
  have b : (27#u8 &&& 112#u8 : Std.U8) = ⟨16#8⟩ := by decide
  refine ⟨{ found with relative := found.relative || false },?_,rfl,by simp,rfl⟩
  cases lld <;> cases pic <;>
    simp [walk.pointers,bald_eh_frame_collect.bald_eh_frame_read.augmentation.fde_encoding,ForeignCalls.function9,scans,lift,a,b]

variable {here : Std.U32 → Option Bool} {key : K} {relas : List bald_elf_abi.Rela}

/-- The row of an FDE's code address is the only one inside it. -/
theorem only_row (rows : FrameRelocs.Lists (offsets inst.bald_eh_frame_runsrelocsOffsetsInst) input (relas.map (·.r_offset)))
    {r : bald_elf_abi.Rela} {row start stop : Std.Usize} (here_ : relas[row.val]? = some r) (at_ : r.r_offset.val = start.val+8)
    (order : start.val+8 < stop.val) (later : ∀ r', relas[row.val+1]? = some r' → stop.val ≤ r'.r_offset.val) :
    ∃ next, bald_eh_frame_collect.bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row start stop = ok next ∧
      next.val = row.val+1 := by
  have most := (List.getElem?_eq_some_iff.mp here_).1
  obtain ⟨next,run,low,high,all,ends⟩ := FrameRelocs.inside_exact rows row start stop (by simp; omega) (by omega)
  refine ⟨next,by rw [inside_same]; exact run,?_⟩
  rcases Nat.lt_trichotomy next.val (row.val+1) with lt | eq | gt
  · have same : next.val = row.val := by omega
    exact absurd ⟨by omega,by omega⟩ (ends r.r_offset (by rw [same]; simp [here_]))
  · exact eq
  · simp only [List.length_map] at high
    have get := List.getElem?_eq_getElem (show row.val+1 < relas.length by omega)
    have a := later _ get
    have b : relas[row.val+1].r_offset.val < stop.val := (all (row.val+1) _ (by omega) gt (by rw [List.getElem?_map,get]; rfl)).2
    omega

theorem at_first (asks : Asks inst input data relas here key) {r : bald_elf_abi.Rela} {row next at_ : Std.Usize}
    (here_ : relas[row.val]? = some r) (is : r.r_offset.val = at_.val) (order : row.val < next.val) :
    walk.at_offset inst input row next at_ = ok (some r) := by
  have cast : (UScalar.cast .Usize r.r_offset : Std.Usize) = at_ := by
    refine UScalar.eq_of_val_eq ?_
    rw [UScalar.cast_val_eq,is]
    exact Nat.mod_eq_of_lt at_.hBounds
  have less : row < next := order
  unfold walk.at_offset walk.at_offset_loop
  refine LoopRounds.last ?_
  simp only [walk.at_offset_loop.body,less,ite_true,asks.rela row r here_,bind_ok,lift,cast]

/-- What the walk shows of an FDE that stays: its place in the section, its relocations and the one at its code address. -/
structure Shown (relas : List bald_elf_abi.Rela) (x : walk.Fde) : Prop where
  place : x.pc_start.val < 2^32
  rows : x.first.val ≤ x.last.val ∧ x.last.val ≤ relas.length
  rela : ∃ r ∈ relas, x.pc_rela = some r

theorem fdes {f : FileInfo} (holds : EhFrame.Holds file s data) (big : s.size < 2^32-16) (glob : Std.Usize) (p : bald_eh_frame_policy.Policy)
    (asks : Asks inst input data relas here key) (dropped : Nat → Bool)
    (locals : ∀ i sym, f.symbols[i]? = some sym → sym.info = 3 → i < glob.val ∧ ∀ n : Std.U32, n.val = i → here n = some (dropped sym.sect)) :
    ∀ (ps : List Nat) (off : Nat) (es : List _root_.bald_eh_frame_read.Entry) (r : _root_.bald_eh_frame_read.Records) (at_ row : Std.Usize)
      (live : bald_eh_frame_collect.bald_eh_frame_runs.live.Last),
      LinkObjects.Cfi.records (LinkBytes.bytes file) f s off ps = true → EhFrame.Walk r es → EhFrame.Fdes (LinkBytes.bytes file) s data.val off ps es →
      at_.val = off → List.Forall₂ (Row (LinkBytes.bytes file)) (relas.drop row.val) ps → row.val ≤ relas.length →
      FrameLive.Right (FrameLive.stays here (fun _ => none) (fun _ => false) glob.val p.lld) live →
      ∃ is last rows, FrameParse.Fdes (σ := Shipped) inst input data ⟨false,false,glob⟩ p ⟨0#u32,27#u8,false⟩ (Shown relas) r at_ row live is last rows ∧
        Told (LinkBytes.bytes file) f s dropped off ps is ∧ rows.val = relas.length ∧ off + 17*is.length ≤ s.size
  | [], off, es, r, at_, row, live, valid, path, more, is, rest, le, _ => by
    simp only [LinkObjects.Cfi.records,beq_iff_eq] at valid
    have ended : relas.drop row.val = [] := by cases h : relas.drop row.val with | nil => rfl | cons => rw [h] at rest; cases rest
    obtain ⟨_,rfl⟩ := more
    cases path with
    | done read => exact ⟨[],at_,row,.done (step_end read),rfl,by have := List.drop_eq_nil_iff.mp ended; omega,by simp; omega⟩
  | pos :: ps, off, es, r, at_, row, live, valid, path, more, is, rest, le, right => by
    obtain ⟨e,es,rfl,holds_,place,inside,more⟩ := more
    rw [LinkObjects.Cfi.records,Bool.and_eq_true] at valid
    obtain ⟨first,valid⟩ := valid
    simp only [LinkObjects.Cfi.record,LinkObjects.Cfi.codeRange,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Option.any_eq_true,Nat.sub_zero] at first
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨long_,upto⟩,_⟩,back⟩,_⟩,_⟩,_⟩,kind⟩,sym,symRow,text,_,⟨⟨⟨⟨⟨⟨⟨⟨_,info⟩,_⟩,_⟩,_⟩,_⟩,some_⟩,_⟩,_⟩,_⟩ := first
    have total := holds.length
    cases path with
    | more read path =>
    rename_i r'
    obtain ⟨x,stepped,xs,xe,xi⟩ := step_record read holds_ (by omega) (by omega)
    obtain ⟨rela,relas',split⟩ : ∃ a l, relas.drop row.val = a :: l := by
      cases h : relas.drop row.val with | nil => rw [h] at rest; cases rest | cons a l => exact ⟨a,l,rfl⟩
    rw [split] at rest
    obtain ⟨⟨offset,symbol,type⟩,rest⟩ := List.forall₂_cons.mp rest
    have here_ : relas[row.val]? = some rela := by
      have := congrArg (·[0]?) split; simpa using this
    have tail : relas.drop (row.val+1) = relas' := by
      rw [← List.drop_drop,split]; rfl
    obtain ⟨next,run,next_is⟩ := only_row (inst := inst) asks.rows here_ (start := x.start) (stop := x.end) (by omega) (by omega) (by
      intro r2 at2
      cases ps with
      | nil =>
        cases rest
        rw [List.drop_eq_nil_iff] at tail
        rw [List.getElem?_eq_none (by omega)] at at2; cases at2
      | cons q qs =>
        obtain ⟨_,_,_,_,place2,_,_⟩ := more
        cases relas' with
        | nil => cases rest
        | cons a l =>
          have : relas[row.val+1]? = some a := by have := congrArg (·[0]?) tail; simpa using this
          rw [this] at at2; cases at2
          have := (List.forall₂_cons.mp rest).1.1
          omega)
    obtain ⟨field,_,_,fis⟩ := Straight.plusSize x.start 8#usize (by have := data.property; change _+8 ≤ _; omega)
    have fis : field.val = x.start.val+8 := fis
    obtain ⟨len,covers,len_is⟩ := FramePc.covers data x.start 27#u8 (Relr.Elf.number (LinkBytes.bytes file) (s.start+off+12) 4) 4
      (by
        have same : Relr.Elf.number (LinkBytes.bytes data.val) (x.start.val+8+4) 4 = Relr.Elf.number (LinkBytes.bytes file) (s.start+off+12) 4 := by
          rw [LinkFields.number_unsigned _ _ _ (by omega),show x.start.val+8+4 = off+12 by omega]
          exact holds.number (off+12) 4 (by omega)
        simp only [SystemLink.Frames.extent]
        exact congrArg _ same) rfl (by omega)
    have nonzero : ¬len = 0#u64 := fun h => by rw [h] at len_is; simp at len_is; omega
    obtain ⟨si,symRun,sis⟩ := sym_exact rela
    obtain ⟨ki,kindRun,kis⟩ := kind_exact rela
    have typed : ¬ki = 0#u32 := fun h => by rw [h] at kis; simp at kis; omega
    obtain ⟨low,told⟩ := locals _ _ symRow info
    have told := told si (by omega)
    obtain ⟨live',keeps,right'⟩ := FrameLive.last_exact (inst := targets inst.bald_eh_frame_runsliveTargetsInst) (t := input) glob p.lld live right si
      ⟨fun _ => asks.symbols rela (List.mem_of_getElem? here_) si sis,fun high => absurd high (by omega)⟩
    rw [FrameLive.in_section (by omega) told] at keeps
    have ext : ∃ v, walk.extent (σ := Shipped) data x.start 27#u8 ⟨false,false,glob⟩ p = ok v ∧ ¬v = some 0#u64 := by
      unfold walk.extent
      have := covers
      cases p.lld <;> cases p.header <;> simp only [Bool.false_eq_true,ite_true,ite_false]
      all_goals first
        | exact ⟨none,rfl,by simp⟩
        | exact ⟨some len,covers,by simpa using nonzero⟩
    obtain ⟨v,extent,some_v⟩ := ext
    have empty : walk.empty inst input v x.start 27#u8 false row next = ok false := by
      unfold walk.empty
      have : core.option.PartialEqOption.eq core.cmp.PartialEqU64 v (some 0#u64) = ok false := by
        cases v with
        | none => rfl
        | some v => simp [core.option.PartialEqOption.eq]; simpa using some_v
      simp only [this,bind_ok,Bool.false_eq_true,ite_false]
    have stays : walk.stays inst input live rela ⟨false,false,glob⟩ p = ok (!dropped sym.sect,live') := by
      simp only [walk.stays,kindRun,bind_ok,typed,ite_false,symRun,keeps_same,keeps]
    have code : ∃ b, walk.without_code (σ := Shipped) inst input data x.start 27#u8 rela ⟨false,false,glob⟩ = ok b := by
      have none_ : _root_.bald_eh_frame_pc_begin.empty_range data x.start 27#u8 false = ok false := by
        simp only [_root_.bald_eh_frame_pc_begin.empty_range,covers,bind_ok,core.option.PartialEqOption.eq]
        simpa using nonzero
      obtain ⟨b,answers⟩ := asks.empty rela (List.mem_of_getElem? here_) si sis
      simp only [walk.without_code,bald_eh_frame_collect.bald_eh_frame_pc_begin.empty_range,ForeignCalls.function11,none_,bind_ok,Bool.false_eq_true,
        ite_false,symRun,lift]
      split
      · exact ⟨b,answers⟩
      · exact ⟨false,rfl⟩
    obtain ⟨is,last,rows,rest_,told_,rows_,few⟩ := fdes holds big glob p asks dropped locals ps _ es r' x.end next live' valid path more xe
      (by rw [next_is,tail]; exact rest) (by have := (List.getElem?_eq_some_iff.mp here_).1; omega) right'
    refine ⟨⟨x.start,x.end,!dropped sym.sect⟩ :: is,last,rows,?_,⟨_,is,rfl,xs,xe,⟨sym,symRow,rfl⟩,told_⟩,rows_,by simp; omega⟩
    exact .more stepped (by omega) (by omega) (by omega) run (asks.prefetch _ (by have := (List.getElem?_eq_some_iff.mp here_).1; omega))
      (.target extent empty fis (at_first asks here_ (by omega) (by omega)) stays code
        ⟨by change field.val < _; omega,⟨by change row.val ≤ next.val; omega,by change next.val ≤ _; have := (List.getElem?_eq_some_iff.mp here_).1; omega⟩,
          rela,List.mem_of_getElem? here_,rfl⟩) rest_

theorem first_bytes (holds : EhFrame.Holds file s data) (n : Nat) (room : n ≤ s.size) :
    (data.val.take n).map (·.val) = Relr.Store.read (Relr.Elf.bytes (LinkBytes.bytes file)) s.start n := by
  have fits := holds.1
  refine List.ext_getElem (by simp [Relr.Store.read,holds.length]; omega) fun i a b => ?_
  have low : i < n := by simp [Relr.Store.read] at b; exact b
  have inside : s.start+i < (LinkBytes.bytes file).size := by simp; omega
  simp only [Relr.Store.read,Relr.Elf.bytes,List.getElem_map,List.getElem_range,List.getElem_take,holds.2,List.getElem_drop,inside,↓reduceDIte]
  change _ = ((LinkBytes.bytes file).data[s.start+i]).toNat
  simp [LinkBytes.bytes,LinkBytes.raw]

/-- An unwind section with relocations holds more than its CIE. -/
theorem room {f : FileInfo} {ps : List Nat} (holds : EhFrame.Holds file s data) (big : s.size < 2^32-16)
    (valid : LinkObjects.Cfi.valid (LinkBytes.bytes file) f s ps = true) : 24 ≤ data.val.length := by
  obtain ⟨r,e,es,made,path,first,rest⟩ := EhFrame.walks holds big valid
  simp only [LinkObjects.Cfi.valid,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at valid
  obtain ⟨⟨⟨_,some_⟩,cie⟩,valid⟩ := valid
  obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil some_
  rw [holds.length]
  obtain ⟨_,_,_,_,_,inside,_⟩ := rest
  simp only [LinkObjects.Cfi.records,LinkObjects.Cfi.record,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := valid
  omega

/-- **The collector gets, of a section that the reference accepts, its CIE and exactly the FDEs whose functions the link keeps**, in
order, and nothing if it keeps none. This holds for every policy: that of GNU ld, that of ld.lld, with a table or without. -/
theorem records_exact {f : FileInfo} {ps : List Nat} (holds : EhFrame.Holds file s data) (big : s.size < 2^32-16) (glob : Std.Usize)
    (p : bald_eh_frame_policy.Policy) (asks : Asks inst input data relas here key) (dropped : Nat → Bool)
    (locals : ∀ i sym, f.symbols[i]? = some sym → sym.info = 3 → i < glob.val ∧ ∀ n : Std.U32, n.val = i → here n = some (dropped sym.sect))
    (rows : List.Forall₂ (Row (LinkBytes.bytes file)) relas ps)
    (valid : LinkObjects.Cfi.valid (LinkBytes.bytes file) f s ps = true)
    {Held : Nat → O → Prop} (seen : FrameParse.Takes watch ctx (Shown relas) Held) (o : O) (held : Held 0 o) (found : Found) :
    ∃ w o' found' is, walk.records (σ := Shipped) inst watch input ctx o ⟨false,false,glob⟩ p found = ok (.Ok (some w),o',found') ∧ FrameParse.Same found found' ∧
      Told (LinkBytes.bytes file) f s dropped 24 ps is ∧ w.rows.val = relas.length ∧ Held (FrameParse.kept ⟨0#u32,27#u8,false⟩ is).length o' ∧
      if FrameParse.kept ⟨0#u32,27#u8,false⟩ is = [] then w.records.val = [] ∧ w.keys.val = []
      else w.records.val = FrameParse.cie ⟨0#u32,27#u8,false⟩ 24#usize :: FrameParse.kept ⟨0#u32,27#u8,false⟩ is ∧ w.keys.val = [key] := by
  have room := room holds big valid
  rw [holds.length] at room
  obtain ⟨r,e,es,made,path,first,rest⟩ := EhFrame.walks holds big valid
  simp only [LinkObjects.Cfi.valid,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at valid
  obtain ⟨⟨⟨_,some_⟩,cie⟩,valid⟩ := valid
  obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil some_
  have total := holds.length
  cases path with
  | more read path =>
  rename_i after
  obtain ⟨x,stepped,xs,xe,xi⟩ := step_record read first (by omega) (by omega)
  obtain ⟨start,stop,id⟩ := x
  obtain rfl : start = 0#usize := UScalar.eq_of_val_eq (by simpa using xs)
  obtain rfl : stop = 24#usize := UScalar.eq_of_val_eq (by simpa using xe)
  obtain rfl : id = 0#u64 := UScalar.eq_of_val_eq (by simpa using xi)
  obtain ⟨next,run,_,_,all,_⟩ := FrameRelocs.inside_exact asks.rows 0#usize 0#usize 24#usize (by simp) (by simp)
  obtain rfl : next = 0#usize := by
    refine UScalar.eq_of_val_eq ?_
    rcases Nat.eq_zero_or_pos next.val with zero | pos
    · simpa using zero
    · cases rows with
      | cons one more =>
        have a := one.1
        obtain ⟨_,_,_,_,place,_,_⟩ := rest
        have b := (all 0 _ (by simp) pos (by simp; rfl)).2
        have c : (24#usize : Std.Usize).val = 24 := rfl
        omega
  obtain ⟨is,last,end_,fdes_,told,ends,few⟩ := fdes holds big glob p asks dropped locals (q :: qs) 24 es after 24#usize 0#usize none valid path rest
    rfl (by simpa using rows) (by simp) trivial
  have starts : FrameParse.Starts (σ := Shipped) inst input data ⟨false,false,glob⟩ p ⟨0#u32,27#u8,false⟩ key 24#usize 0#usize after :=
    { bytes := asks.data
      read := ⟨r,made,stepped⟩
      size := ⟨by simp,by simp; omega⟩
      inside := by rw [inside_same]; exact run
      fetch := asks.prefetch _ (Nat.zero_le _)
      number := rfl
      encoding := fun b is found => encoding b (by
        rw [is]
        exact (first_bytes holds 24 room).trans (beq_iff_eq.mp cie)) false glob p found
      key := asks.key }
  obtain ⟨w,o',found',runs,rows_,same,held',holds_⟩ := FrameParse.parsed (watch := watch) (ctx := ctx) seen starts fdes_ (by
    rw [ordered_same,FrameRelocs.ordered_exact asks.rows,List.drop_eq_nil_of_le (by simp; omega)]
    exact congrArg ok (decide_eq_true trivial)) (by omega) o held found
  have more : is ≠ [] := by obtain ⟨_,_,rfl,_⟩ := told; simp
  exact ⟨w,o',found',is,runs,same,told,by rw [rows_]; exact ends,held',by simpa [more] using holds_⟩

#print axioms records_exact
end FrameParsed
