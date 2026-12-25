import CieAgrees
import FrameSizes
import SystemLinkFrameRecords

/-! The records that the collector gets of an input section are those that the Lean linker reads there (`Frames.records`), for any headers and any
number of relocations. This derives the hypothesis of `FrameMixed.walked` from the bytes of the section and its relocations. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
open SystemLink (Contribution Reloc)
open SystemLink.Frames (Record Split Rows ordered)
open FrameParsed (Shipped offsets targets)
open FrameMixed (Rest)
open FrameSizes (between converted)
namespace FrameFile
set_option linter.unusedVariables false

variable {I K : Type} {inst : walk.Input I K} {input : I} {data : Slice Std.U8} {c : Contribution} {relas : List bald_elf_abi.Rela}
  {here there : Std.U32 → Option Bool} {fixed : Std.U32 → Bool} {glob : Std.Usize} {p : bald_eh_frame_policy.Policy} {code : Nat → Prop}
  {Is : Nat → Nat → List bald_elf_abi.Rela → K → Prop}

/-- Both linkers have the same relocation. -/
def Names (x : Reloc) (r : bald_elf_abi.Rela) : Prop :=
  x.offset = r.r_offset.val ∧ x.symbol = r.r_info.val/2^32 ∧ r.r_info.val%2^32 ≠ 0 ∧ x.code = r.r_info.val%2^32 ∧ x.addend = r.r_addend.val

/-- What the walk asks about the section, and what the link answers. `code` has the offsets where a frame description stores the address of its
code. `Is a b rs k` says that the key `k` is that of the header from `a` to `b` with the relocations `rs`. -/
structure Asks (inst : walk.Input I K) (input : I) (data : Slice Std.U8) (c : Contribution) (relas : List bald_elf_abi.Rela)
    (here there : Std.U32 → Option Bool) (fixed : Std.U32 → Bool) (glob : Std.Usize) (code : Nat → Prop) (Is : Nat → Nat → List bald_elf_abi.Rela → K → Prop) : Prop where
  bytes : inst.data input = ok data
  rows : FrameRelocs.Lists (offsets inst.bald_eh_frame_runsrelocsOffsetsInst) input (relas.map (·.r_offset))
  rela : ∀ (i : Std.Usize) r, relas[i.val]? = some r → inst.rela input i = ok r
  names : List.Forall₂ Names c.relocs.toList relas
  fits : ∀ r ∈ relas, r.r_offset.val ≤ Std.Usize.max
  prefetch : ∀ i : Std.Usize, i.val ≤ relas.length → inst.prefetch input i = ok ()
  key : ∀ a b x y : Std.Usize, a.val ≤ b.val → b.val ≤ data.val.length → x.val ≤ y.val → y.val ≤ relas.length →
    (∀ r ∈ between relas x.val y.val, a.val ≤ r.r_offset.val ∧ r.r_offset.val < b.val) →
    ∃ k, inst.key input a b x y = ok (.Ok k) ∧ Is a.val b.val (between relas x.val y.val) k
  empty : ∀ r ∈ relas, code r.r_offset.val → ∀ s : Std.U32, s.val = r.r_info.val/2^32 → s.val < glob.val → ∃ b, inst.empty input s = ok b
  symbols : ∀ r ∈ relas, code r.r_offset.val → ∀ s : Std.U32, s.val = r.r_info.val/2^32 →
    FrameLive.Answers (targets inst.bald_eh_frame_runsliveTargetsInst) input here there fixed glob.val s

/-- The walk has read the header at `o`. -/
def Header (data : Slice Std.U8) (pic : Bool) (o : Nat) (h : CachedCie) : Prop :=
  ∃ (b : Slice Std.U8) (raw : Std.U8) (n : Nat), b.val = (data.val.drop o).take n ∧
    _root_.bald_eh_frame_read.augmentation.fde_encoding b 8#usize .All = ok (.Ok raw) ∧ (h.encoding,h.relative) = converted pic raw

/-- The collector's record for one of the Lean linker. A frame description stays if the link keeps the code of its symbol, unless that code is
empty. -/
def Tells (data : Slice Std.U8) (c : Contribution) (pic : Bool) (keeps : Std.U32 → Bool) (Is : Nat → Nat → List bald_elf_abi.Rela → K → Prop) (r : Record)
    (part : FrameMixed.Part K) : Prop :=
  match r.cie with
  | none => ∃ a b h key, part = .cie a b h key ∧ a.val = r.start ∧ b.val = r.start+r.size ∧ Header data pic r.start h ∧
      ∃ rs, List.Forall₂ Names r.relocs.toList rs ∧ Is a.val b.val rs key
  | some at_ => ∃ a b o h k, part = .fde a b o h k ∧ a.val = r.start ∧ b.val = r.start+r.size ∧ o.val = at_ ∧ Header data pic at_ h ∧
      ∃ x s, r.subject = .ok x ∧ s.val = x.symbol ∧ (k = true → keeps s = true) ∧
        (keeps s = true → (∃ enc size, SystemLink.Frames.encoding c.data at_ = .ok enc ∧ SystemLink.Frames.extent c.data enc (r.start+8) = .ok size ∧ size ≠ 0) → k = true) ∧
        (k = true → r.start+16 ≤ c.data.size → SystemLink.Frames.encoding c.data at_ = .ok 0x1b → SystemLink.Frames.extent c.data 0x1b (r.start+8) = .ok 0 →
          ∃ z ∈ r.relocs, r.start+12 ≤ z.offset ∧ z.offset < r.start+16)

theorem starts {m : SystemLink.Machine} : ∀ {pos next : Nat} {rs : List Record}, Split c m pos next rs → ∀ x ∈ rs, pos ≤ x.start := by
  intro pos next rs s
  induction s with
  | done => simp
  | more _ _ _ _ _ _ _ _ _ _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.le_refl _
    · have := ih x m; omega

theorem forall_get {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs.length = ys.length ∧
    ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → R x y
  | _, _, .nil => ⟨rfl,by simp⟩
  | _, _, .cons a rest => by
    obtain ⟨len,all⟩ := forall_get rest
    refine ⟨by simp [len],fun i x y => ?_⟩
    cases i with
    | zero => intro h g; simp at h g; subst h g; exact a
    | succ i => simpa using all i x y

theorem forall_cut {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β} (a n : Nat), List.Forall₂ R xs ys →
    List.Forall₂ R ((xs.drop a).take n) ((ys.drop a).take n)
  | _, _, a, n, .nil => by simp
  | _, _, 0, 0, .cons _ _ => by simp
  | _, _, 0, n+1, .cons r rest => by simpa using And.intro r (by simpa using forall_cut 0 n rest)
  | _, _, a+1, n, .cons r rest => by simpa using forall_cut a n rest

/-- Both find the relocation at an offset, or neither does. -/
theorem finds {xs : List Reloc} {ys : List bald_elf_abi.Rela} (names : List.Forall₂ Names xs ys) (o : Nat) {x : Reloc}
    (h : xs.find? (·.offset == o) = some x) : ∃ r, ys.find? (fun r => r.r_offset.val == o) = some r ∧ Names x r ∧ r ∈ ys := by
  induction names with
  | nil => simp at h
  | @cons a b xs ys one rest ih =>
    rw [List.find?_cons] at h ⊢
    rw [← one.1]
    by_cases same : (a.offset == o) = true
    · simp only [same] at h ⊢
      cases h
      exact ⟨b,rfl,one,List.mem_cons_self⟩
    · simp only [Bool.eq_false_of_ne_true same] at h ⊢
      obtain ⟨r,a,b,m⟩ := ih h
      exact ⟨r,a,b,List.mem_cons_of_mem _ m⟩

/-- A zero word ends the walk. -/
theorem step_zero (at_ : Std.Usize) (inside : at_.val < data.val.length) (fits : at_.val+4 ≤ data.val.length)
    (zero : Relr.Elf.number (LinkBytes.bytes data.val) at_.val 4 = 0) :
    ∃ e', walk.step (σ := Shipped) (⟨data,at_,false,false⟩ : _root_.bald_eh_frame_read.Records) = ok (.Ok none,e') := by
  obtain ⟨item,t,run,ans⟩ := EhFrame.step ⟨data,at_,false,false⟩ rfl inside
  have shape : EhFrame.frame false (data.val.drop at_.val) = .terminator := by
    have : EhFrame.number false ((data.val.drop at_.val).take 4) = 0 := by
      simp only [EhFrame.number,Bool.false_eq_true,ite_false]
      rw [LinkFields.number_unsigned _ _ _ (by omega)] at zero; exact zero
    unfold EhFrame.frame
    rw [ite_eq_right (by simp; omega)]
    simp only [this,ite_true]
  simp only [shape] at ans
  obtain ⟨rfl,-⟩ := ans
  refine ⟨t,?_⟩
  simp only [walk.step,bald_eh_frame_collect.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next,ForeignCalls.function7,run,bind_ok,
    uncurry_apply_pair,Option.map,FrameParsed.entry,core.result.Result.Insts.CoreOpsTry.branch]

/-- Both linkers give a record the same relocations. -/
theorem same_rows (asks : Asks inst input data c relas here there fixed glob code Is) {start stop row : Std.Usize} {after : Nat} {rs : Array Reloc}
    (order : start.val+8 ≤ stop.val) (rows : Rows c (start.val+8) stop.val row.val after rs) :
    ∃ next, bald_eh_frame_collect.bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row start stop = ok next ∧ next.val = after := by
  obtain ⟨len,all⟩ := forall_get asks.names
  simp only [Array.length_toList] at len
  have upto := rows.upto
  have offset (i : Nat) (h : i < c.relocs.size) : c.relocs[i]!.offset = (relas[i]'(by omega)).r_offset.val := by
    have := all i c.relocs[i] (relas[i]'(by omega)) (by simp [h]) (List.getElem?_eq_getElem _)
    rw [getElem!_pos c.relocs i h]; exact this.1
  obtain ⟨next,run,low,high,mine,ends⟩ := FrameRelocs.inside_exact asks.rows row start stop (by simp; omega) (by omega)
  simp only [List.length_map] at high
  refine ⟨next,by rw [FrameParsed.inside_same]; exact run,?_⟩
  rcases Nat.lt_trichotomy next.val after with lt | eq | gt
  · have := rows.inside next.val (by omega) lt
    rw [offset _ (by omega)] at this
    exact absurd ⟨by omega,this.2⟩ (ends (relas[next.val]'(by omega)).r_offset (by simp [show next.val < relas.length by omega]))
  · exact eq
  · have a := rows.ends (by omega)
    rw [offset _ (by omega)] at a
    have := (mine after (relas[after]'(by omega)).r_offset (by omega) gt (by simp [show after < relas.length by omega])).2
    omega

/-- The bytes of a header say the same to both linkers. -/
theorem header_agrees (is : c.data = LinkBytes.bytes data.val) {pic : Bool} {o : Nat} {h : CachedCie} (read : Header data pic o h) {enc p size : Nat}
    (a : SystemLink.Frames.encoding c.data o = .ok enc) (b : SystemLink.Frames.extent c.data enc p = .ok size) :
    SystemLink.Frames.extent (LinkBytes.bytes data.val) h.encoding.val p = .ok size := by
  obtain ⟨bytes,raw,n,whole,parsed,conv⟩ := read
  obtain ⟨out,run,gives⟩ := CieRead.encoding_exact bytes 8#usize .All
  rw [parsed] at run
  simp only [ok.injEq] at run
  subst run
  rw [is] at a b
  cases got : CieRead.cie false (8#usize : Std.Usize).val (CieRead.first .All) bytes.val with
  | error f => rw [got] at gives; exact gives.elim
  | ok x =>
    obtain ⟨found,flag⟩ := x
    rw [got] at gives
    rw [whole] at got
    have same : found.fde.val = enc := CieAgrees.agree got a
    have raw_ : raw = found.fde := gives
    have := FrameSizes.same_size pic raw _ p size (by rw [raw_,same]; exact b)
    rwa [← conv] at this

/-- The usual encoding of code addresses. -/
theorem usual_encoding {data : Slice Std.U8} {pic : Bool} {o : Nat} {h : CachedCie} (read : Header data pic o h)
    (enc : SystemLink.Frames.encoding (LinkBytes.bytes data.val) o = .ok 0x1b) : h.encoding = 0x1b#u8 ∧ h.relative = false := by
  obtain ⟨b,raw,n,bytes,run,is⟩ := read
  obtain ⟨out,ran,gives⟩ := CieRead.encoding_exact b 8#usize .All
  rw [run] at ran
  simp only [ok.injEq] at ran
  subst ran
  cases got : CieRead.cie false (8#usize : Std.Usize).val (CieRead.first .All) b.val with
  | error f => rw [got] at gives; exact gives.elim
  | ok x =>
    obtain ⟨found,flag⟩ := x
    rw [got] at gives
    rw [bytes] at got
    have same : found.fde.val = 0x1b := CieAgrees.agree got enc
    have raw_ : raw = found.fde := gives
    obtain rfl : raw = 0x1b#u8 := UScalar.eq_of_val_eq (by rw [raw_]; exact same)
    have conv : FrameSizes.converted pic 0x1b#u8 = (0x1b#u8,false) := by cases pic <;> decide
    rw [conv] at is
    exact ⟨congrArg Prod.fst is,congrArg Prod.snd is⟩

/-- What the walk finds out about the frame description from `start` to `stop`. -/
theorem verdict (gnu : p.lld = false) (is : c.data = LinkBytes.bytes data.val) (small : data.val.length < 2^32-16)
    (asks : Asks inst input data c relas here there fixed glob code Is) {start stop row next : Std.Usize} {relocs : Array Reloc} {h : CachedCie} {o : Nat}
    (read : Header data p.pic o h) (order : start.val+8 ≤ stop.val) (inside : stop.val ≤ data.val.length)
    (rows : Rows c (start.val+8) stop.val row.val next.val relocs) {x : Reloc} (subject : relocs.find? (·.offset == start.val+8) = some x)
    (coded : code (start.val+8))
    {live : bald_eh_frame_collect.bald_eh_frame_runs.live.Last} (right : FrameLive.Right (FrameLive.stays here there fixed glob.val p.lld) live) :
    ∃ k live' s, FrameParse.Verdict (σ := Shipped) inst input data ⟨false,false,glob⟩ p h (FrameParsed.Shown relas) start row next live k live' ∧
      FrameLive.Right (FrameLive.stays here there fixed glob.val p.lld) live' ∧ s.val = x.symbol ∧
      (k = true → FrameLive.stays here there fixed glob.val p.lld s = true) ∧
      (FrameLive.stays here there fixed glob.val p.lld s = true → (∃ enc size, SystemLink.Frames.encoding c.data o = .ok enc ∧
        SystemLink.Frames.extent c.data enc (start.val+8) = .ok size ∧ size ≠ 0) → k = true) ∧
      (k = true → h.encoding = 0x1b#u8 → SystemLink.Frames.extent c.data 0x1b (start.val+8) = .ok 0 → start.val+16 ≤ data.val.length →
        ∃ z ∈ relocs, start.val+12 ≤ z.offset ∧ z.offset < start.val+16) := by
  have mx := data.property
  obtain ⟨len,_⟩ := forall_get asks.names
  simp only [Array.length_toList] at len
  have upto := rows.upto
  -- the relocation at the code address
  have cut := forall_cut row.val (next.val-row.val) asks.names
  have listed : relocs.toList = (c.relocs.toList.drop row.val).take (next.val-row.val) := by
    rw [rows.all,Array.toList_extract]
  obtain ⟨r,found,names,member⟩ := finds cut (start.val+8) (x := x) (by rw [← listed,Array.find?_toList]; exact subject)
  have member : r ∈ relas := List.mem_of_mem_drop (List.mem_of_mem_take member)
  have coded : code r.r_offset.val := by
    have := List.find?_some found
    simp only [beq_iff_eq] at this
    rw [this]; exact coded
  obtain ⟨field,_,_,fis⟩ := Straight.plusSize start 8#usize (by change _+8 ≤ _; omega)
  have fis : field.val = start.val+8 := fis
  have at_ : walk.at_offset inst input row next field = ok (some r) := by
    rw [FrameSizes.at_first asks.rela next field (by omega) asks.fits _ row rfl,fis]
    exact congrArg ok found
  obtain ⟨s,sym,sis⟩ := FrameParsed.sym_exact r
  obtain ⟨kd,kind,kis⟩ := FrameParsed.kind_exact r
  have typed : ¬kd = 0#u32 := fun h => names.2.2.1 (by rw [← kis,h]; rfl)
  -- the size of the code
  obtain ⟨v,extent_,zero⟩ := FrameSizes.ranged data start h.encoding (by scalar_tac)
  have extent : walk.extent (σ := Shipped) data start h.encoding ⟨false,false,glob⟩ p = ok v := by
    simp only [walk.extent,gnu,Bool.false_eq_true,ite_false]; exact extent_
  have empty : ∃ gone, walk.empty inst input v start h.encoding false row next = ok gone ∧ (gone = true → v = some 0#u64) := by
    unfold walk.empty
    by_cases none_ : v = some 0#u64
    · have : core.option.PartialEqOption.eq core.cmp.PartialEqU64 v (some 0#u64) = ok true := by subst none_; simp [core.option.PartialEqOption.eq]
      simp only [this,bind_ok,ite_true]
      obtain ⟨b,ends⟩ := FrameSizes.placeholder_ends asks.rela start row next h.encoding (by omega) (by scalar_tac)
      simp only [ends,bind_ok]
      exact ⟨_,rfl,fun _ => none_⟩
    · have : core.option.PartialEqOption.eq core.cmp.PartialEqU64 v (some 0#u64) = ok false := by
        cases v with
        | none => rfl
        | some v => simp [core.option.PartialEqOption.eq]; simpa using none_
      simp only [this,bind_ok,Bool.false_eq_true,ite_false]
      exact ⟨false,rfl,by simp⟩
  obtain ⟨gone,empty,because⟩ := empty
  cases gone with
  | true =>
    refine ⟨false,live,s,.empty extent empty,right,by rw [sis,names.2.1],by simp,fun _ => ?_,by simp⟩
    rintro ⟨enc,size,a,b,some_⟩; exact absurd (zero size (header_agrees is read a b) (because rfl)) some_
  | false =>
    obtain ⟨live',keeps,right'⟩ := FrameLive.last_exact (inst := targets inst.bald_eh_frame_runsliveTargetsInst) (t := input) glob p.lld live right s
      (asks.symbols r member coded s sis)
    have stays : walk.stays inst input live r ⟨false,false,glob⟩ p = ok (FrameLive.stays here there fixed glob.val p.lld s,live') := by
      simp only [walk.stays,kind,bind_ok,typed,ite_false,sym,FrameParsed.keeps_same,keeps]
    have code : ∃ b, walk.without_code (σ := Shipped) inst input data start h.encoding r ⟨false,false,glob⟩ = ok b := by
      have none_ : ∃ b, _root_.bald_eh_frame_pc_begin.empty_range data start h.encoding false = ok b := by
        simp only [_root_.bald_eh_frame_pc_begin.empty_range,extent_,bind_ok]
        cases v <;> simp [core.option.PartialEqOption.eq]
      obtain ⟨b,none_⟩ := none_
      simp only [walk.without_code,bald_eh_frame_collect.bald_eh_frame_pc_begin.empty_range,ForeignCalls.function11,none_,bind_ok,sym,lift]
      split
      · exact ⟨true,rfl⟩
      · split
        · rename_i low
          have cast : (UScalar.cast .Usize s : Std.Usize).val = s.val := by
            rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
          exact asks.empty r member coded s sis (by rw [← cast]; exact low)
        · exact ⟨false,rfl⟩
    refine ⟨_,live',s,.target extent empty fis at_ stays code ⟨by change field.val < _; omega,⟨by change row.val ≤ next.val; omega,by change next.val ≤ _; omega⟩,
      r,member,rfl⟩,right',by rw [sis,names.2.1],id,fun k _ => k,fun _ usual none_ fit => ?_⟩
    rw [usual] at extent_ empty
    rw [is] at none_
    obtain ⟨z,m,low_,high_⟩ := FrameSizes.empty_usual (inst := inst) (input := input) (relas := relas) (data := data) asks.rela start row next (by omega) (by scalar_tac) fit none_ extent_ empty
    obtain ⟨n,lt,rfl⟩ := List.mem_iff_getElem.mp m
    have lt' := cut.length_eq ▸ lt
    have same := ((List.forall₂_iff_get.mp cut).2 n lt' lt).1
    change (((c.relocs.toList.drop row.val).take (next.val-row.val))[n]'lt').offset = ((FrameSizes.between relas row.val next.val)[n]'lt).r_offset.val at same
    have mem : ((c.relocs.toList.drop row.val).take (next.val-row.val))[n] ∈ relocs.toList := by rw [listed]; exact List.getElem_mem lt'
    exact ⟨_,Array.mem_toList_iff.mp mem,by omega,by omega⟩

/-- The relocations behind the records are in order for both. -/
theorem same_order (names : List.Forall₂ Names c.relocs.toList relas) : ∀ (n low next : Nat), c.relocs.size-next = n → ordered c low next = true →
    FrameRelocs.Ordered low ((relas.map (·.r_offset)).drop next) := by
  obtain ⟨len,all⟩ := forall_get names
  simp only [Array.length_toList] at len
  intro n
  induction n with
  | zero =>
    intro low next left _
    rw [List.drop_eq_nil_of_le (by simp; omega)]; trivial
  | succ n ih =>
    intro low next left run
    have here : next < c.relocs.size := by omega
    have same := (all next c.relocs[next] (relas[next]'(by omega)) (by simp [here]) (List.getElem?_eq_getElem _)).1
    rw [ordered,dite_eq_left here,getElem!_pos c.relocs next here,Bool.and_eq_true,decide_eq_true_eq] at run
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp only [List.getElem_map]
    rw [same] at run
    exact ⟨run.1,ih _ (next+1) (by omega) run.2⟩

private theorem reads (b : ByteArray) (p n : Nat) : SystemLink.Machine.x86.read b p n = Relr.Elf.number b p n := rfl

private def whole (data : Slice Std.U8) : Relr.Elf.Objects.Section := ⟨0,1,2,0,data.val.length,0,0,0⟩

private theorem holds (data : Slice Std.U8) : EhFrame.Holds data.val (whole data) data := ⟨by simp [whole],by simp [whole]⟩

/-- Bald cannot read this header: it ends too early, for example. -/
def Refused (data : Slice Std.U8) (r : Record) : Prop :=
  r.cie = none ∧ ∃ (b : Slice Std.U8) (e : _root_.bald_eh_frame_read.augmentation.CieError), b.val = (data.val.drop r.start).take r.size ∧
    _root_.bald_eh_frame_read.augmentation.fde_encoding b 8#usize .All = ok (.Err e)

/-- **The walk gets the records that the Lean linker reads**, or refuses one of the headers. `met` has the headers before `pos`. -/
theorem derives (gnu : p.lld = false) (is : c.data = LinkBytes.bytes data.val) (small : data.val.length < 2^32-16)
    (asks : Asks inst input data c relas here there fixed glob code Is) : ∀ {pos next : Nat} {rs : List Record}, Split c .x86 pos next rs →
    ∀ (at_ row : Std.Usize) (live : bald_eh_frame_collect.bald_eh_frame_runs.live.Last) (met : List (Std.U32 × CachedCie)), at_.val = pos → row.val = next →
      FrameLive.Right (FrameLive.stays here there fixed glob.val p.lld) live → met.length ≤ pos →
      (∀ m ∈ met, m.1.val < pos ∧ Header data p.pic m.1.val m.2) →
      (∀ r ∈ rs, ∀ o, r.cie = some o → (∃ m ∈ met, m.1.val = o) ∨ ∃ x ∈ rs, x.start = o ∧ x.cie = none) →
      (∀ r ∈ rs, r.cie.isSome → (∃ x, r.subject = .ok x) ∧ code (r.start+8)) →
      ∃ ps res, Rest (σ := Shipped) inst input data ⟨false,false,glob⟩ p (FrameParsed.Shown relas) (⟨data,at_,false,false⟩ : _root_.bald_eh_frame_read.Records) at_ row live met ps res ∧
        ps.length ≤ rs.length ∧ match res with
          | none => ∃ r ∈ rs, Refused data r
          | some (last,rows) => (rows.val ≤ relas.length ∧ FrameRelocs.Ordered last.val ((relas.map (·.r_offset)).drop rows.val)) ∧ List.Forall₂ (Tells data c p.pic (FrameLive.stays here there fixed glob.val p.lld) Is) rs ps := by
  have mx := data.property
  obtain ⟨len,_⟩ := forall_get asks.names
  simp only [Array.length_toList] at len
  intro pos next rs s
  induction s with
  | @done pos next upto ends =>
    rintro at_ row live met rfl rfl _ _ _ _ _
    have stops : ∃ e', walk.step (σ := Shipped) (⟨data,at_,false,false⟩ : _root_.bald_eh_frame_read.Records) = ok (.Ok none,e') := by
      rcases ends with ⟨over,_⟩ | ⟨inside,zero,_⟩
      · rw [is] at over
        exact ⟨_,FrameParsed.step_end (EhFrame.ended _ (.inr (by simpa using over)))⟩
      · rw [is] at inside zero
        have inside : at_.val+4 ≤ data.val.length := by simpa using inside
        exact step_zero at_ (by omega) inside zero
    have order : FrameRelocs.Ordered at_.val ((relas.map (·.r_offset)).drop row.val) := by
      rcases ends with ⟨_,all⟩ | ⟨_,_,order⟩
      · rw [List.drop_eq_nil_of_le (by simp; omega)]; trivial
      · exact same_order asks.names _ _ _ rfl order
    obtain ⟨e',stops⟩ := stops
    exact ⟨[],some (at_,row),.done stops,Nat.le_refl _,⟨by omega,order⟩,.nil⟩
  | @more pos next after relocs rs n id length ident long short inside back rows rest ih =>
    rintro at_ row live met rfl rfl right few known names subjects
    have fits : at_.val+4+n ≤ data.val.length := by rw [is] at inside; simpa using inside
    rw [is,reads] at length ident
    obtain ⟨e,to_,run,to_is,holds_⟩ := EhFrame.one (holds data) at_ n id (by simpa [whole] using length) (by simpa [whole,Nat.add_assoc] using ident) long (by omega)
      (by simpa [whole] using fits)
    obtain ⟨x,stepped,xs,xe,xi⟩ := FrameParsed.step_record run holds_ (by omega) fits
    obtain ⟨start,stop,ident_⟩ := x
    simp only at xs xe xi
    obtain rfl : start = at_ := UScalar.eq_of_val_eq xs
    have upto := rows.upto
    have order : start.val ≤ stop.val := by omega
    obtain ⟨next',inside_,next_is⟩ := same_rows asks (start := start) (stop := stop) (row := row) (by omega) (by rw [xe]; exact rows)
    subst next_is
    have fetch := asks.prefetch next' (by omega)
    have cast_ := (FrameParse.thin (v := start) (by omega)).2
    obtain rfl : stop = to_ := UScalar.eq_of_val_eq (by omega)
    by_cases header : id = 0
    · -- a header
      subst header
      obtain ⟨b,cut,bytes⟩ : ∃ b : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨start,stop⟩ = ok b ∧
          b.val = (data.val.drop start.val).take (stop.val-start.val) := by
        obtain ⟨b,run,is,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨start,stop⟩ data (by simpa using order) (by simp; omega))
        exact ⟨b,run,by simpa [List.slice] using is⟩
      have just (b' : Slice Std.U8) (h : b'.val = (data.val.drop start.val).take (stop.val-start.val)) : b' = b := (Slice.eq_iff _ _).mpr (h.trans bytes.symm)
      obtain ⟨out,parsed,_⟩ := CieRead.encoding_exact b 8#usize .All
      cases out with
      | Err err =>
        refine ⟨[],none,.refused stepped xi order (by simp only; omega) (by simp only; omega) inside_ fetch fun b' h found => ?_,Nat.zero_le _,_,List.mem_cons_self,by simp,b,err,by rw [bytes]; congr 1; simp only; omega,parsed⟩
        rw [just b' h]
        exact FrameSizes.pointers_err b err parsed glob p gnu found
      | Ok raw =>
        have cut := forall_cut row.val (next'.val-row.val) asks.names
        have listed : relocs.toList = (c.relocs.toList.drop row.val).take (next'.val-row.val) := by rw [rows.all,Array.toList_extract]
        rw [← listed] at cut
        obtain ⟨key,keyed,keys⟩ := asks.key start stop row next' order (by omega) (by omega) (by omega) (fun r m => by
          obtain ⟨i,low,rfl⟩ := List.getElem_of_mem m
          obtain ⟨same,all⟩ := forall_get cut
          have low' : i < relocs.toList.length := by rw [same]; exact low
          have names := all i _ _ (List.getElem?_eq_getElem low') (List.getElem?_eq_getElem low)
          have at_ : relocs.toList[i] = c.relocs[row.val+i]! := by
            simp only [rows.all] at low' ⊢
            simp only [Array.length_toList,Array.size_extract] at low'
            rw [Array.getElem_toList,Array.getElem_extract,getElem!_pos]
          have here := rows.inside (row.val+i) (by omega) (by
            rw [rows.all] at low'; simp only [Array.length_toList,Array.size_extract] at low'; omega)
          rw [← at_,names.1] at here
          exact ⟨by omega,by omega⟩)
        let number : Std.U32 := UScalar.ofNatCore (ty := .U32) met.length (by change _ < 2^32; omega)
        let h : CachedCie := ⟨number,(converted p.pic raw).1,(converted p.pic raw).2⟩
        have read : Header data p.pic start.val h := ⟨b,raw,_,bytes,parsed,rfl⟩
        obtain ⟨ps,res,walk_,short_,all⟩ := ih stop next' live (met ++ [(UScalar.cast .U32 start,h)]) (by omega) rfl right (by simp; omega)
          (fun m there => by
            rcases List.mem_append.mp there with there | there
            · have := known m there; exact ⟨by omega,this.2⟩
            · obtain rfl := List.mem_singleton.mp there
              exact ⟨by simp only; omega,by simp only; rw [cast_]; exact read⟩)
          (fun r there o told => by
            rcases names r (List.mem_cons_of_mem _ there) o told with ⟨m,a,b⟩ | ⟨x,a,b,none_⟩
            · exact .inl ⟨m,List.mem_append_left _ a,b⟩
            · rcases List.mem_cons.mp a with rfl | a
              · exact .inl ⟨(UScalar.cast .U32 start,h),by simp,by simp only; rw [cast_]; exact b⟩
              · exact .inr ⟨x,a,b,none_⟩)
          (fun r there => subjects r (List.mem_cons_of_mem _ there))
        refine ⟨.cie start stop h key :: ps,res,.cie stepped xi order (by simp only; omega) (by simp only; omega) inside_ fetch ?_ ?_ ?_ keyed walk_,by simp; omega,?_⟩
        · exact UScalar.ofNatCore_val_eq ..
        · intro m there same
          have := (known m there).1
          rw [same,cast_] at this; omega
        · intro b' h' found
          rw [just b' h']
          exact FrameSizes.pointers_ok b raw parsed glob p gnu found
        · cases res with
          | none => obtain ⟨r,m,bad⟩ := all; exact ⟨r,List.mem_cons_of_mem _ m,bad⟩
          | some lr => exact ⟨all.1,.cons ⟨start,stop,h,key,rfl,rfl,by simp only; omega,read,_,cut,keys⟩ all.2⟩
    · -- a frame description
      have names_ : (if (id == 0) = true then none else some (start.val+4-id) : Option Nat) = some (start.val+4-id) := by simp [header]
      obtain ⟨⟨x,subject⟩,coded⟩ := subjects _ List.mem_cons_self (by simp [header])
      have found : relocs.find? (·.offset == start.val+8) = some x := by
        unfold SystemLink.Frames.Record.subject at subject
        simp only at subject
        split at subject
        · rename_i y there; cases subject; exact there
        · cases subject
      obtain ⟨m,there,at_is⟩ : ∃ m ∈ met, m.1.val = start.val+4-id := by
        rcases names _ List.mem_cons_self _ names_ with y | ⟨y,a,b,none_⟩
        · exact y
        · rcases List.mem_cons.mp a with rfl | a
          · simp [header] at none_
          · have := starts rest y a; omega
      obtain ⟨k,live',s,verdict_,right',s_is,yes,no,full⟩ := verdict (inst := inst) gnu is small asks (start := start) (stop := stop) (row := row) (next := next') (h := m.2) (o := m.1.val) (known m there).2 (by omega) (by omega)
        (by rw [xe]; exact rows) found coded right
      obtain ⟨ps,res,walk_,short_,all⟩ := ih stop next' live' met (by omega) rfl right' (by omega)
        (fun m there => by have := known m there; exact ⟨by omega,this.2⟩)
        (fun r there o told => by
          rcases names r (List.mem_cons_of_mem _ there) o told with y | ⟨x,a,b,none_⟩
          · exact .inl y
          · rcases List.mem_cons.mp a with rfl | a
            · simp [header] at none_
            · exact .inr ⟨x,a,b,none_⟩)
        (fun r there => subjects r (List.mem_cons_of_mem _ there))
      refine ⟨.fde start stop m.1 m.2 k :: ps,res,.fde stepped (by simp only; omega) (off := m.1) (by simp only; omega) there (by simp only; omega) (by simp only; omega)
        inside_ fetch verdict_ walk_,by simp; omega,?_⟩
      cases res with
      | none => obtain ⟨r,m,bad⟩ := all; exact ⟨r,List.mem_cons_of_mem _ m,bad⟩
      | some lr =>
        refine ⟨all.1,.cons ?_ all.2⟩
        unfold Tells
        simp only [names_]
        rw [← at_is]
        exact ⟨start,stop,m.1,m.2,k,rfl,rfl,by omega,rfl,(known m there).2,x,s,subject,s_is,yes,no,fun stays fit enc none_ => by
          have e := (usual_encoding (known m there).2 (by rw [← is]; exact enc)).1
          have size : c.data.size = data.val.length := by rw [is]; simp
          have := full stays e none_ (by omega)
          exact this⟩

theorem count {m : SystemLink.Machine} : ∀ {pos next : Nat} {rs : List Record}, Split c m pos next rs → rs = [] ∨ pos+8*rs.length ≤ c.data.size := by
  intro pos next rs s
  induction s with
  | done => exact .inl rfl
  | more _ _ _ _ _ _ _ _ _ _ ih =>
    refine .inr ?_
    rcases ih with rfl | h
    · simp only [List.length_cons,List.length_nil]; omega
    · simp only [List.length_cons]; omega

/-- **What the collector gets of an input section.** If the Lean linker reads the records `rs` there, and each frame description names its code,
then the walk succeeds, or it cannot read a header. It gives the records in order: `Tells` says which stay, and `Left` what goes when no frame
description needs it. -/
theorem collects (gnu : p.lld = false) (is : c.data = LinkBytes.bytes data.val) (small : data.val.length < 2^32-16)
    (asks : Asks inst input data c relas here there fixed glob code Is) {rs : Array Record} (read : SystemLink.Frames.records c = .ok rs)
    (subjects : ∀ r ∈ rs, r.cie.isSome → (∃ x, r.subject = .ok x) ∧ code (r.start+8)) {O C : Type} {watch : walk.Observer O C} {ctx : C} {Held : Nat → O → Prop}
    (seen : FrameParse.Takes watch ctx (FrameParsed.Shown relas) Held) (o : O) (held : Held 0 o) (found : Found) :
    ∃ res o' found', walk.records (σ := Shipped) inst watch input ctx o ⟨false,false,glob⟩ p found = ok (res,o',found') ∧
      ((∃ err, res = .Err err ∧ ∃ r ∈ rs, Refused data r) ∨ ∃ (w : walk.Walked K) (ps : List (FrameMixed.Part K)), res = .Ok (some w) ∧
        List.Forall₂ (Tells data c p.pic (FrameLive.stays here there fixed glob.val p.lld) Is) rs.toList ps ∧ FrameMixed.Owned [] ps ∧
        w.rows.val ≤ relas.length ∧ FrameMixed.Marks (ps.any FrameMixed.Part.relative) found found' ∧ Held (ps.map FrameMixed.Part.seen).sum o' ∧
        FrameMixed.Left (ps.any FrameMixed.Part.gone) (ps.flatMap FrameMixed.Part.out) (ps.flatMap FrameMixed.Part.keys) w.records.val w.keys.val) := by
  obtain ⟨split,named⟩ := SystemLink.Frames.split read
  have long : rs.toList.length < 2^32-16 := by
    have size : c.data.size = data.val.length := by rw [is]; simp
    rcases count split with h | h
    · rw [h]; decide
    · omega
  obtain ⟨ps,r,rest,short_,all⟩ := derives (inst := inst) (K := K) gnu is small asks split 0#usize 0#usize none [] rfl rfl trivial (Nat.le_refl _) (by simp)
    (fun r m o told => by
      obtain ⟨x,a,b⟩ := named r (Array.mem_toList_iff.mp m) o told
      exact .inr ⟨x,Array.mem_toList_iff.mpr a,b⟩)
    (fun r m => subjects r (Array.mem_toList_iff.mp m))
  have fresh : FrameMixed.Knows [] (alloc.vec.Vec.new Rec).val (alloc.vec.Vec.new K).val.length ⟨[]⟩ ⟨none,none⟩ :=
    ⟨⟨rfl,rfl⟩,by simp,by simp,by simp,by simp,fun o => ⟨none,by simp [std.collections.hash.map.search],by simp⟩⟩
  obtain ⟨a,div,third⟩ := UScalar.div_spec (Slice.len data) (y := 32#usize) (by simp)
  obtain ⟨b,add,wrap,_⟩ := Straight.plusSize a 1#usize (by simp at third; scalar_tac)
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro add wrap) @pure_
  obtain ⟨w,o',found',run,gives⟩ := FrameMixed.walked (watch := watch) (ctx := ctx) seen rest
    (fun last rows h => by
      subst h
      rw [FrameParsed.ordered_same,FrameRelocs.ordered_exact asks.rows]
      exact congrArg ok (decide_eq_true all.1.2))
    o { found with cfi := found.cfi || decide (Slice.len data > 8#usize) } (alloc.vec.Vec.new Rec) (alloc.vec.Vec.new K) ⟨[]⟩ ⟨none,none⟩ false fresh (by simp; omega) (by simp; omega) 0 (by simp) held
  have bytes := asks.bytes
  have table_ : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default Std.U32 RecordIndex
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩ := rfl
  have live_ : bald_eh_frame_collect.bald_eh_frame_runs.live.Last.Insts.CoreDefaultDefault.default = ok none := by
    simp [bald_eh_frame_collect.bald_eh_frame_runs.live.Last.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default]
  have made : bald_eh_frame_collect.bald_eh_frame_read.records (σ := Shipped) data .Little = ok (⟨data,0#usize,false,false⟩ : _root_.bald_eh_frame_read.Records) :=
    EhFrame.start data .Little
  refine ⟨w,o',found',?_,?_⟩
  · simp only [walk.records,bytes,bind_ok,gnu,div,both,made,table_,live_,Bool.false_eq_true,ite_false]
    rw [gnu] at run
    exact run
  · cases r with
    | none =>
      obtain ⟨err,is⟩ := gives
      obtain ⟨r,m,bad⟩ := all
      exact .inl ⟨err,is,r,Array.mem_toList_iff.mp m,bad⟩
    | some lr =>
      obtain ⟨w',ok_,rows,marks,held',left⟩ := gives
      exact .inr ⟨w',ps,ok_,all.2,FrameMixed.owned rest [] rfl (by simp),by rw [rows]; exact all.1.1,marks,by simpa using held',by simpa using left⟩

#print axioms derives
#print axioms collects
end FrameFile
