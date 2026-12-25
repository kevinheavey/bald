import FrameServed
import FrameTwins

/-! A record that Bald takes over from an input section, from the bytes and the relocations of that section to `Taken` and `Header`. Only the relocations of the record
itself have to lead somewhere: those of functions that the link dropped do not. -/
open Aeneas Aeneas.Std Result
open bald_output_eh_record
open SystemLink.Meaning (Case)
open SystemLink.Frames (Split)
open FrameBody (Frag)
open FrameCopied (Leads Means)
open FrameFields FrameWriter FrameWritten
open FrameTaken
namespace FrameOwn

/-- What the reader found out about a record. -/
structure Fact (c : SystemLink.Contribution) (r : SystemLink.Frames.Record) : Prop where
  long_ : 8 ≤ r.size ∧ r.start+r.size ≤ c.data.size
  length : Relr.Elf.number c.data r.start 4 = r.size-4
  zero : r.cie = none → Relr.Elf.number c.data (r.start+4) 4 = 0
  only_ : ∀ x ∈ r.relocs, ∃ n : Nat, c.relocs.toList[n]? = some x ∧ r.start+8 ≤ x.offset ∧ x.offset < r.start+r.size
  all : ∀ (n : Nat) x, c.relocs.toList[n]? = some x → r.start ≤ x.offset → x.offset < r.start+r.size → x ∈ r.relocs

theorem facts {c : SystemLink.Contribution} (sorted : c.relocs.toList.Pairwise fun x y => x.offset ≤ y.offset) : ∀ {pos next : Nat} {rs : List SystemLink.Frames.Record},
    Split c .x86 pos next rs → (∀ (n : Nat) x, n < next → c.relocs.toList[n]? = some x → x.offset < pos) → ∀ r ∈ rs, Fact c r := by
  intro pos next rs s
  induction s with
  | done => simp
  | @more p next after relocs rs len id lens ids long_ _ inside _ rows rest ih =>
    intro before r m
    have get {n : Nat} {x} (h : c.relocs.toList[n]? = some x) : n < c.relocs.size ∧ c.relocs[n]! = x := by
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
      have lt : n < c.relocs.size := by simpa using lt
      exact ⟨lt,by rw [getElem!_pos c.relocs n lt]; simpa using is⟩
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨⟨by simp only; omega,by simp only; omega⟩,?_,fun none_ => ?_,fun x mx => ?_,fun n x at_ low high => ?_⟩
      · change SystemLink.Machine.x86.read c.data p 4 = _
        rw [lens]; simp only; omega
      · change SystemLink.Machine.x86.read c.data (p+4) 4 = _
        rw [ids]
        by_contra ne
        simp [ne] at none_
      · simp only [rows.all] at mx
        obtain ⟨k,lt,is⟩ := Array.mem_iff_getElem.mp mx
        have small := rows.upto
        simp only [Array.size_extract] at lt
        rw [Array.getElem_extract] at is
        have lt' : next+k < c.relocs.size := by omega
        have span := rows.inside (next+k) (by omega) (by omega)
        rw [getElem!_pos c.relocs _ lt',is] at span
        exact ⟨next+k,by rw [List.getElem?_eq_getElem (by simpa using lt')]; simpa using is,by simp only; omega,by simp only; omega⟩
      · obtain ⟨lt,is⟩ := get at_
        simp only at low high
        have a : next ≤ n := by
          by_contra lt; have := before n x (by omega) at_; omega
        have b : n < after := by
          by_contra ge
          have e := rows.ends (by omega)
          have : c.relocs[after]!.offset ≤ x.offset := by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt ge) with lt' | rfl
            · have := List.pairwise_iff_getElem.mp sorted after n (by simp; omega) (by simpa using lt) lt'
              rw [getElem!_pos c.relocs _ (by omega),← is,getElem!_pos c.relocs _ lt]; simpa using this
            · rw [is]
          omega
        simp only [rows.all]
        refine Array.mem_iff_getElem.mpr ⟨n-next,by simp; omega,?_⟩
        rw [Array.getElem_extract,← is,getElem!_pos c.relocs _ lt]
        congr 1; omega
    · refine ih (fun n x lt at_ => ?_) r m
      by_cases old : n < next
      · have := before n x old at_; omega
      · have := rows.inside n (by omega) lt
        rw [(get at_).2] at this; exact this.2

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Both linkers have the same relocation. -/
def Same (x : SystemLink.Reloc) (y : bald_elf_abi.Rela) : Prop :=
  x.offset = y.r_offset.val ∧ x.symbol = y.r_info.val/2^32 ∧ x.code = y.r_info.val%2^32

/-- What Bald's writer finds for the relocation `y` of section `s`: the kind of field, and the address `value+addend`, which the claim wants for `x`, too. -/
structure Resolved (cs : Case) (c : FragContext (σ := σ)) (i : Nat) (s : InputFrames (σ := σ)) (x : SystemLink.Reloc) (y : bald_elf_abi.Rela)
    (kind : _root_.bald_output_eh_reloc.EhReloc) (value : Std.U64) (addend : Std.I64) (symbol : Nat) : Prop where
  leads : Leads cs i x kind value addend symbol
  relative : c.layout.pic = true → kind = .Pc32
  known : ∃ (n : Std.U32) (v : Std.U64) (flags : Std.U8) (file : bald_input_types.FileId), y.sym = ok n ∧ bald_input_types.InputSectionId.impl.file s.id = ok file ∧
    s.values.val[n.val]? = some v ∧ s.symbol_flags.val[n.val]? = some flags ∧ bald_input_types.SymbolValue.get v flags = ok (some v) ∧
    (v = 0#u64 → EhLayout.imported (σ := σ) c.layout s.obj ⟨file,n⟩ = ok false) ∧
    EhLayout.section_target (σ := σ) c.layout s.obj ⟨file,n⟩ v y.r_addend = ok (.Ok (value,addend))

/-- The writer has the claim's input `i` as `s`. -/
structure Read (cs : Case) (c : FragContext (σ := σ)) (i : Nat) (s : InputFrames (σ := σ)) : Prop where
  opened : Opened c s
  machine : s.obj.e_machine = 62#u16
  small : s.bytes.val.length < 2^32
  size : (cs.data i).data.size = s.bytes.val.length
  bytes : ∀ q (h : q < s.bytes.val.length), Relr.Elf.bytes (cs.data i).data q = s.bytes.val[q].val
  rows : List.Forall₂ Same (cs.data i).relocs.toList (FrameTake.held (relas s))
  /-- Fields of four bytes that share none. -/
  apart : (cs.data i).relocs.toList.Pairwise fun x y => x.offset+4 ≤ y.offset

/-- The relocations of the record `r` lead somewhere, and their fields end in it. -/
def Reaches (cs : Case) (c : FragContext (σ := σ)) (i : Nat) (s : InputFrames (σ := σ)) (r : SystemLink.Frames.Record) : Prop :=
  ∀ x ∈ r.relocs, x.offset+4 ≤ r.start+r.size ∧
    ∀ (n : Nat) y, (cs.data i).relocs.toList[n]? = some x → (FrameTake.held (relas s))[n]? = some y → ∃ kind value addend symbol, Resolved cs c i s x y kind value addend symbol

open Classical in
/-- The plan for the relocations of `f`. -/
noncomputable def plan (cs : Case) (c : FragContext (σ := σ)) (i : Nat) (s : InputFrames (σ := σ)) (f : Frag) : Plan := fun n =>
  match (cs.data i).relocs.toList[n]?, (FrameTake.held (relas s))[n]? with
  | some x, some y => if h : ∃ (kind : _root_.bald_output_eh_reloc.EhReloc) (value : Std.U64) (addend : Std.I64) (symbol : Nat), Resolved cs c i s x y kind value addend symbol then
      some (h.choose,⟨BitVec.ofNat _ (y.r_offset.val-f.in_off.val)⟩,h.choose_spec.choose,h.choose_spec.choose_spec.choose) else none
  | _, _ => none

theorem planned_at {cs : Case} {c : FragContext (σ := σ)} {i n : Nat} {s : InputFrames (σ := σ)} {f : Frag} {x : SystemLink.Reloc} {y : bald_elf_abi.Rela}
    (hx : (cs.data i).relocs.toList[n]? = some x) (hy : (FrameTake.held (relas s))[n]? = some y) (small : y.r_offset.val-f.in_off.val < 2^32)
    (h : ∃ kind value addend symbol, Resolved cs c i s x y kind value addend symbol) :
    ∃ kind at_ value addend symbol, plan cs c i s f n = some (kind,at_,value,addend) ∧ at_.val = y.r_offset.val-f.in_off.val ∧ Resolved cs c i s x y kind value addend symbol := by
  refine ⟨h.choose,_,h.choose_spec.choose,h.choose_spec.choose_spec.choose,h.choose_spec.choose_spec.choose_spec.choose,by simp only [plan,hx,hy]; rw [dite_eq_left h],?_,
    h.choose_spec.choose_spec.choose_spec.choose_spec⟩
  change (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by simp only [UScalarTy.numBits]; have := System.Platform.numBits_eq; omega)))

/-- **A record that Bald takes over from this section.** -/
theorem taken {cs : Case} {c : FragContext (σ := σ)} {base i : Nat} {s : InputFrames (σ := σ)} (read : Read cs c i s) {all : Array SystemLink.Frames.Record}
    (records : SystemLink.Frames.records (cs.data i) = .ok all) {r : SystemLink.Frames.Record} (mem : r ∈ all) (reaches : Reaches cs c i s r) {f : Frag} (id : s.id = f.section)
    (at_ : f.in_off.val = r.start) (len : f.len.val = r.size) (address : c.osec.addr.val+c.layout.eh.base.val = base) (room : base+f.out_off.val+r.size < 2^64)
    (fixed : cs.constant (base+f.out_off.val) f.len.val 4 = true) :
    ∃ d : Data σ, d.s = s ∧ Taken cs c base i f r d ∧ (r.cie = none → Stub.unsigned ((d.raw.val.drop 4).take 4) = 0) := by
  have fact := facts (read.apart.imp fun h => by omega) (SystemLink.Frames.split records).1 (by omega) r (by simpa using mem)
  have ends := fact.long_.2
  rw [read.size] at ends
  have small := read.small
  obtain ⟨place,isPlace⟩ : ∃ place : Std.U64, place.val = c.osec.addr.val+c.layout.eh.base.val+f.out_off.val :=
    ⟨UScalar.ofNatCore (c.osec.addr.val+c.layout.eh.base.val+f.out_off.val) (by simp only [UScalarTy.numBits]; omega),by simp⟩
  obtain ⟨raw,here,isRaw⟩ := FrameServed.here read.opened read.machine id (by omega) (by omega) isPlace
  have long_ : raw.val.length = r.size := by rw [isRaw,at_,len,List.length_take,List.length_drop]; omega
  have byte (q) (h : q < raw.val.length) : Relr.Elf.bytes (cs.data i).data (r.start+q) = raw.val[q].val := by
    rw [read.bytes (r.start+q) (by omega)]
    simp only [isRaw,at_,List.getElem_take,List.getElem_drop]
  have word (q) (h : q+4 ≤ raw.val.length) : Stub.unsigned ((raw.val.drop q).take 4) = Relr.Elf.number (cs.data i).data (r.start+q) 4 := by
    rw [FrameCopied.number_same (b' := LinkBytes.bytes raw.val) (p' := q) fun k lt => ?_,LinkFields.number_unsigned _ _ _ h]
    · rfl
    · rw [Nat.add_assoc,byte (q+k) (by omega),FrameCopied.byte_at]
  have same := read.rows
  -- A row of the record is one of its relocations, with a plan.
  have row {n : Nat} {y : bald_elf_abi.Rela} (h : Row s f n y) : ∃ x ∈ r.relocs, (cs.data i).relocs.toList[n]? = some x ∧ Same x y ∧ r.start+8 ≤ x.offset ∧ x.offset+4 ≤ r.start+r.size ∧
      ∃ kind at_ value addend symbol, plan cs c i s f n = some (kind,at_,value,addend) ∧ x.offset = r.start+at_.val ∧ Resolved cs c i s x y kind value addend symbol := by
    obtain ⟨there,low,high⟩ := h
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp there
    have lt' := same.length_eq ▸ lt
    have both := (List.forall₂_iff_get.mp same).2 n lt' lt
    simp only [List.get_eq_getElem,is] at both
    have hx := List.getElem?_eq_getElem lt'
    have offset := both.1
    have m := fact.all n _ hx (by omega) (by omega)
    obtain ⟨n',at',above,_⟩ := fact.only_ _ m
    obtain ⟨fits,leads⟩ := reaches _ m
    obtain ⟨kind,a,v,add,sym,plan_,isA,good⟩ := planned_at (f := f) hx there (by omega) (leads n y hx there)
    exact ⟨_,m,hx,both,above,fits,kind,a,v,add,sym,plan_,by omega,good⟩
  refine ⟨⟨s,raw,place,plan cs c i s f⟩,rfl,⟨here,?_,?_,?_,long_,fact.long_.1,?_,byte,address,room,?_,?_,fixed⟩,?_⟩
  · intro record n y h
    obtain ⟨x,m,hx,both,above,fits,kind,a,v,add,sym,plan_,isA,good⟩ := row h
    simp only [plan_]
    obtain ⟨t,isT,isK⟩ := FrameServed.kind_exact y
    have kinds_ : kinds t.val = some kind := by
      rw [isK,← both.2.2]
      rcases good.leads.means.known with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;> rw [e] <;> rfl
    have := both.1
    refine ⟨⟨t,isT,kinds_⟩,fun pic => .inl (good.relative pic),⟨by change _ = f.in_off.val+_; omega,?_⟩,?_⟩
    · change _ ≤ raw.len.val
      rw [good.leads.means.four,Slice.len_val]
      change _ ≤ raw.val.length
      omega
    · obtain ⟨num,v',flags,file,h1,h2,h3⟩ := good.known
      exact ⟨num,v',flags,file,h1,by change bald_input_types.InputSectionId.impl.file f.section = _; rw [← id]; exact h2,h3⟩
  · intro n m x y lt hn hm k a v add k' a' v' add' p p'
    obtain ⟨w,_,hw,_,_,_,kind,b,_,_,_,plan_,isB,good⟩ := row hn
    obtain ⟨w',_,hw',_,_,_,kind',b',_,_,_,plan',isB',good'⟩ := row hm
    simp only [plan_,Option.some.injEq,Prod.mk.injEq] at p
    simp only [plan',Option.some.injEq,Prod.mk.injEq] at p'
    obtain ⟨rfl,rfl,_⟩ := p
    obtain ⟨rfl,rfl,_⟩ := p'
    obtain ⟨l1,e1⟩ := List.getElem?_eq_some_iff.mp hw
    obtain ⟨l2,e2⟩ := List.getElem?_eq_some_iff.mp hw'
    have := List.pairwise_iff_getElem.mp read.apart n m l1 l2 lt
    rw [e1,e2] at this
    rw [good.leads.means.four]
    omega
  · intro n y h k a v add p
    obtain ⟨_,_,_,_,above,_,kind,b,_,_,_,plan_,isB,_⟩ := row h
    simp only [plan_,Option.some.injEq,Prod.mk.injEq] at p
    obtain ⟨_,rfl,_⟩ := p
    omega
  · have := word 0 (by have := fact.long_; omega)
    rw [List.drop_zero,Nat.add_zero,fact.length] at this
    exact this
  · intro x m
    obtain ⟨n,hx,above,below⟩ := fact.only_ x m
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp hx
    have lt' := same.length_eq ▸ lt
    have both := (List.forall₂_iff_get.mp same).2 n lt lt'
    simp only [List.get_eq_getElem,is] at both
    have offset := both.1
    have h : Row s f n _ := ⟨List.getElem?_eq_getElem lt',by omega,by omega⟩
    obtain ⟨x',_,hx',_,_,fits,kind,a,v,add,sym,plan_,isA,good⟩ := row h
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    exact ⟨by omega,fits,kind,n,_,a,v,add,sym,h,isA,plan_,good.leads⟩
  · intro n y h k a v add p
    obtain ⟨x,m,_,_,_,_,kind,b,_,_,_,plan_,isB,good⟩ := row h
    simp only [plan_,Option.some.injEq,Prod.mk.injEq] at p
    obtain ⟨rfl,rfl,_⟩ := p
    exact ⟨x,m,isB,good.leads.means⟩
  · intro none_
    rw [word 4 (by have := fact.long_; omega)]
    exact fact.zero none_

/-- **A header that Bald takes over from this section.** -/
theorem header {cs : Case} {c : FragContext (σ := σ)} {base i : Nat} {s : InputFrames (σ := σ)} (read : Read cs c i s) {all : Array SystemLink.Frames.Record}
    (records : SystemLink.Frames.records (cs.data i) = .ok all) {r : SystemLink.Frames.Record} (mem : r ∈ all) (reaches : Reaches cs c i s r) (cie : r.cie = none) {f : Frag}
    (id : s.id = f.section) (kind : f.kind = .Cie 0#u32) (at_ : f.in_off.val = r.start) (len : f.len.val = r.size)
    (address : c.osec.addr.val+c.layout.eh.base.val = base) (room : base+f.out_off.val+r.size < 2^64) (fixed : cs.constant (base+f.out_off.val) f.len.val 4 = true) :
    ∃ d : Data σ, d.s = s ∧ Header cs c base i f r d := by
  obtain ⟨d,is,own,zero⟩ := taken read records mem reaches id at_ len address room fixed
  exact ⟨d,is,own,kind,zero cie⟩

theorem Taken.word {cs : Case} {c : FragContext (σ := σ)} {base i : Nat} {f : Frag} {r : SystemLink.Frames.Record} {d : Data σ} (t : Taken cs c base i f r d) (q : Nat)
    (h : q+4 ≤ r.size) : Stub.unsigned ((d.raw.val.drop q).take 4) = Relr.Elf.number (cs.data i).data (r.start+q) 4 := by
  have sized := t.sized
  rw [FrameCopied.number_same (b' := LinkBytes.bytes d.raw.val) (p' := q) fun k lt => ?_,LinkFields.number_unsigned _ _ _ (by omega)]
  · rfl
  · rw [Nat.add_assoc,t.input (q+k) (by omega),FrameCopied.byte_at]

/-- The description `r` of a function has the form that the usual compilers write: `x` leads to the code, as a distance of 32 bits, and the size behind it has no relocation.
The relocations of its header `h` are for the personality routine. -/
structure Usual (cs : Case) (i : Nat) (r h : SystemLink.Frames.Record) (x : SystemLink.Reloc) : Prop where
  owner : r.cie = some h.start
  code : x ∈ r.relocs ∧ x.offset = r.start+8 ∧ x.code = 2
  still : ∀ s ∈ r.relocs, s.offset = r.start+8 ∨ r.start+16 ≤ s.offset
  encodes : SystemLink.Frames.encoding (cs.data i).data h.start = .ok 0x1b
  calm : ∀ s ∈ h.relocs, ∀ rule, SystemLink.X86.rule s.code = some rule → ∀ q, s.offset-h.start ≤ q → q < s.offset-h.start+rule.width →
    ∃ f ∈ SystemLink.Frames.personality (cs.data i).data h.start, f.1 ≤ h.start+q ∧ h.start+q < f.1+f.2
  long_ : 16 ≤ r.size

/-- **A description that Bald takes over from this section**, whose header in the output is the fragment `g`. That one can come from another input `j` with an equal
header `t`. -/
theorem entry {cs : Case} {c : FragContext (σ := σ)} {base i j : Nat} {s : InputFrames (σ := σ)} (read : Read cs c i s) {all : Array SystemLink.Frames.Record}
    (records : SystemLink.Frames.records (cs.data i) = .ok all) {r h t : SystemLink.Frames.Record} {x : SystemLink.Reloc} (mem : r ∈ all) (memH : h ∈ all) (none_ : h.cie = none)
    (usual : Usual cs i r h x) (reaches : Reaches cs c i s r) {f g : Frag} (id : s.id = f.section) {cie : bald_layout_script_types.EhFrameFragmentId} (kind : f.kind = .Fde cie 0x1b#u8)
    (named : c.layout.eh.frags.val[cie.val]? = some g) (order : g.out_off.val+g.len.val ≤ f.out_off.val) (near : f.out_off.val+4 < 2^32) (at_ : f.in_off.val = r.start) (len : f.len.val = r.size)
    (address : c.osec.addr.val+c.layout.eh.base.val = base) (room : base+f.out_off.val+r.size < 2^64) (fixed : cs.constant (base+f.out_off.val) f.len.val 4 = true)
    {e : Data σ} (own : Header cs c base j g t e) (twin : FrameTwins.Twin cs i h j t) :
    ∃ (d : Data σ) (back : Std.U32) (start : Std.U64) (size : Nat) (symbol : Nat), d.s = s ∧ Entry cs c base i f r d g h e back start size 0x1b 4 ∧
      SystemLink.Frames.extent (cs.data i).data 0x1b (r.start+8) = .ok size ∧ (start.val : Int) = ((symbol : Int)+x.addend) % 2^64 ∧
      cs.stands (cs.link.key cs.program.atoms[i]!.file x.symbol) symbol x.addend (cs.plan.kind (cs.link.key cs.program.atoms[i]!.file x.symbol) != 3) = true := by
  obtain ⟨d,is,d_,_⟩ := taken read records mem reaches id at_ len address room fixed
  obtain ⟨mx,offset,two⟩ := usual.code
  obtain ⟨_,_,k,n,y,a,value,addend,symbol,row,isA,plan_,leads⟩ := d_.references x mx
  have isK : k = .Pc32 := by rcases leads.means.known with ⟨_,h⟩ | ⟨h,_⟩; exact h; omega
  subst isK
  obtain rfl : a = 8#usize := UScalar.eq_of_val_eq (by change a.val = 8; omega)
  have long_ := usual.long_
  have sized := d_.sized
  have spot := d_.spot
  obtain ⟨start,isStart⟩ : ∃ start : Std.U64, (start.val : Int) = ((value.val : Int)+addend.val) % 2^64 :=
    ⟨UScalar.ofNatCore (((value.val : Int)+addend.val) % 2^64).toNat (by simp only [UScalarTy.numBits]; omega),by rw [UScalar.ofNatCore_val_eq]; omega⟩
  have untouched : ∀ i y, Row d.s f i y → ∀ k at_ s a, d.what i = some (k,at_,s,a) → at_.val+(width k).val ≤ 12 ∨ 16 ≤ at_.val := fun n y h k a v b p => by
    obtain ⟨z,m,o,means⟩ := d_.none_else n y h k a v b p
    rw [means.four]
    rcases usual.still z m with q | q <;> omega
  obtain ⟨cv,isC⟩ : ∃ cv : Std.U64, cv.val = base+g.out_off.val := ⟨UScalar.ofNatCore (base+g.out_off.val) (by simp only [UScalarTy.numBits]; omega),by simp⟩
  obtain ⟨bv,isB⟩ : ∃ bv : Std.U64, bv.val = base := ⟨UScalar.ofNatCore base (by simp only [UScalarTy.numBits]; omega),by simp⟩
  obtain ⟨back,points,distance⟩ := FrameField.points_back d.place cv bv f.out_off.val g.out_off.val (by omega) (by omega) (by omega) (by omega) (by omega)
  have size_ : SystemLink.Frames.extent (cs.data i).data 0x1b (r.start+8) = .ok (Stub.unsigned ((d.raw.val.drop 12).take 4)) := by
    rw [Taken.word d_ 12 (by omega)]; rfl
  have fact := SystemLink.Frames.sizes records h memH
  refine ⟨d,back,start,Stub.unsigned ((d.raw.val.drop 12).take 4),symbol,is,⟨d_,FrameTwins.twin_header twin own,⟨cie,_,kind,rfl,named⟩,by omega,fun z hz => ?_,distance,rfl,⟨by omega,long_⟩,?_,
    SystemLink.Frames.headers records h memH none_,fact.2,usual.calm,usual.encodes,?_,size_⟩,size_,?_,leads.stands⟩
  · obtain rfl : z = cv := UScalar.eq_of_val_eq (hz.trans isC.symm)
    exact points
  · exact reads_code row plan_ (by omega) (by omega) untouched isStart
  · intro z m rule known
    have w : rule.width = 4 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,l⟩ := d_.references z m
      obtain ⟨rule',is',w⟩ := l.means.rule
      rw [known] at is'; cases is'; exact w
    rcases usual.still z m with q | q <;> omega
  · rw [isStart,leads.value]

#print axioms facts
#print axioms taken
#print axioms header
#print axioms entry
end FrameOwn
