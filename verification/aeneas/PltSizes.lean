import GotSizes
/-! The sections for calls through the PLT on x86-64: the code of the entries, the words that the loader fills, and the loader's relocations for them. -/
open Aeneas Aeneas.Std Result bald_layout_dyn bald_layout_dyn.bald_layout_dyn_plt bald_layout_dyn.bald_layout_dyn_got bald_layout_dyn.bald_layout_dyn_copies AllPaths
set_option linter.unusedSimpArgs false
-- Sums and products are checked or wrap, depending on the overflow checks.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace PltSizes
open PayloadSections GotSizes
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [Foreign σ]

/-- One write of the size and the alignment. -/
private theorem written_ {before mid : OutSecs} {n f ty k} (h : Found before mid n f ty k) {a : Std.U64} {sec s new last : OutputSection} {back}
    (write : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut mid.secs k = ok (sec,back)) (made : s.set_generated_alignment a = ok new)
    (same : s.name = sec.name ∧ s.align = sec.align ∧ (s.flags = sec.flags ∨ s.flags = sec.flags ||| f) ∧ s.sh_type = sec.sh_type)
    (then_ : last.name = new.name ∧ last.size = new.size ∧ last.align = new.align ∧ last.flags = new.flags ∧ last.sh_type = new.sh_type) :
    Table before {mid with secs := back last} n f ty k s.size a := by
  obtain ⟨here,put⟩ := changed _ _ write
  obtain ⟨n1,s1,a1,f1,t1⟩ := generated made
  obtain ⟨n2,a2,f2,t2⟩ := same
  obtain ⟨n3,s3,a3,f3,t3⟩ := then_
  have size : last.size = s.size := s3.trans s1
  rw [← size]
  exact h.table here (n3.trans (n1.trans n2)) (by rw [a3,a1,a2]) (by rw [f3,f1]; exact f2) (fun e => by rw [t3,t1,t2,e]) (put last)

/-- 24 bytes for each relocation of `.rela.plt`. -/
private theorem relocations {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32) (count : Std.U64) (few : count.val < 2^40) :
    Every (relocation_table before .X86_64 count) fun r => ∃ (label : Slice Std.U8) (x : Std.U64), label.val = [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,112#u8,108#u8,116#u8] ∧
      x.val = count.val*24 ∧ Table before r.2 label 2#u64 bald_elf_types.SHT_RELA r.1 x 8#u64 := by
  obtain ⟨_,b,_,_,e,w,_,_⟩ := facts
  unfold relocation_table
  simp only [allocated,b,e,w,bytes_,bind_ok,uncurry,ite_true]
  refine Every.step fun ⟨k,mid⟩ get => Every.step fun ⟨sec,back⟩ write => Every.step fun x hx => Every.step fun new made => Every.value ?_
  exact ⟨_,x,rfl,times (b := 24#u64) _ rfl (by simp; omega) (by first | exact .inl hx | exact .inr hx),
    written_ (payload mode names room _ _ _ (flat _ (by simp) (by simp)) _ get) write made ⟨rfl,rfl,.inl rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

/-- The header and one entry of 16 bytes for each name in `.plt`, if the code calls `.plt.sec`. -/
private theorem lazy_ {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32) (count : Std.U64) (few : count.val < 2^40) :
    Every (lazy_entries before 6#u64 count) fun r => ∃ (label : Slice Std.U8) (x : Std.U64), label.val = [46#u8,112#u8,108#u8,116#u8] ∧
      x.val = 16 + count.val*16 ∧ Table before r.2 label 6#u64 bald_elf_types.SHT_PROGBITS r.1 x 16#u64 := by
  unfold lazy_entries
  simp only [bytes_,bind_ok,uncurry]
  refine Every.step fun ⟨k,mid⟩ get => Every.step fun ⟨sec,back⟩ write => Every.step fun y hy => Every.step fun x hx => Every.step fun new made => Every.value ?_
  have y_ : y.val = count.val*16 := times (b := 16#u64) (c := y) count.val rfl (by simp; omega) (by first | exact .inl hy | exact .inr hy)
  have x_ := plus (a := 16#u64) (b := y) (c := x) rfl (by rw [y_]; simp; omega) (by first | exact .inl hx | exact .inr hx)
  exact ⟨_,x,rfl,by rw [x_,y_]; rfl,written_ (payload mode names room _ _ _ (flat _ (by simp) (by simp)) _ get) write made ⟨rfl,rfl,.inl rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

/-- Three words for the loader itself, and one for each name. -/
private theorem slots {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32) (count : Std.U64) (few : count.val < 2^40) (gnu : Bool)
    (label : Slice Std.U8) (kind : Flat label bald_elf_types.SHT_PROGBITS) :
    Every (slot_table before label (.X86_64,false,gnu) count) fun r => ∃ x : Std.U64,
      x.val = (3 + count.val)*8 ∧ Table before r.2 label 3#u64 bald_elf_types.SHT_PROGBITS r.1 x 8#u64 := by
  obtain ⟨a,_,_,_,_,_,_,_⟩ := facts
  have own : bald_elf_types.Arch.got_plt_reserved .X86_64 = ok 3#u64 := by
    simp [bald_elf_types.Arch.got_plt_reserved,bald_elf_types.Arch.is_riscv,bald_elf_types.Arch.is_loongarch]
  unfold slot_table
  simp only [allocated,writable,own,a,either_,bind_ok,uncurry,Bool.false_eq_true,ite_false]
  refine Every.step fun ⟨k,mid⟩ get => Every.step fun ⟨sec,back⟩ write => Every.step fun hi _ => Every.step fun x hx => Every.step fun new made => ?_
  obtain ⟨y,hy,hx⟩ := ParseRun.bind_ok.1 hx
  have y_ := plus (a := 3#u64) (b := count) (c := y) rfl (by simp; omega) (by first | exact .inl hy | exact .inr hy)
  have x_ := times (b := 8#u64) (c := x) _ y_ (by simp; omega) (by first | exact .inl hx | exact .inr hx)
  have done_ {last : OutputSection} (h : last.name = new.name ∧ last.size = new.size ∧ last.align = new.align ∧ last.flags = new.flags ∧ last.sh_type = new.sh_type) :=
    written_ (payload mode names room _ _ _ kind _ get) write made ⟨rfl,rfl,.inr rfl,rfl⟩ h
  exact Every.either (fun _ => Every.value ⟨x,x_,done_ ⟨rfl,rfl,rfl,rfl,rfl⟩⟩) fun _ => Every.value ⟨x,x_,done_ ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

/-- The sizes of the header and of one entry in the section that the code calls. -/
def geometry (retpoline now ibt : Bool) : Nat × Nat :=
  if retpoline then if now then (32,16) else (48,32) else if ibt then (0,16) else (16,16)

/-- The tables for `count` names that the program calls and `records` relocations of the loader. With IBT, `.plt` has the lazy path of each entry and
the code calls `.plt.sec`. -/
def PltTables (before after : OutSecs) (count records : Nat) (entries retpoline now ibt : Bool) (l : PltLayout) : Prop :=
  ∃ (rela : Slice Std.U8) (k : OutputSectionId) (x : Std.U64) (one : OutSecs), rela.val = [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,112#u8,108#u8,116#u8] ∧ l.relocations = some k ∧
    x.val = records*24 ∧ Table before one rela 2#u64 bald_elf_types.SHT_RELA k x 8#u64 ∧
    if entries then ∃ (s : bald_layout_types.PltSections) (two three : OutSecs) (code table : Slice Std.U8) (y z : Std.U64),
      l.sections = some s ∧ s.relocations = k ∧ (s.header_size.val,s.entry_size.val) = geometry retpoline now ibt ∧ s.retpoline = retpoline ∧
      (if ibt && !retpoline then ∃ (label : Slice Std.U8) (j : OutputSectionId) (w : Std.U64), label.val = [46#u8,112#u8,108#u8,116#u8] ∧ s.lazy = some j ∧
          w.val = 16 + count*16 ∧ Table one two label 6#u64 bald_elf_types.SHT_PROGBITS j w 16#u64
        else s.lazy = none ∧ two = one) ∧
      code.val = (if ibt && !retpoline then [46#u8,112#u8,108#u8,116#u8,46#u8,115#u8,101#u8,99#u8] else [46#u8,112#u8,108#u8,116#u8]) ∧
      y.val = s.header_size.val + count*s.entry_size.val ∧ Table two three code 6#u64 bald_elf_types.SHT_PROGBITS s.code y 16#u64 ∧
      table.val = [46#u8,103#u8,111#u8,116#u8,46#u8,112#u8,108#u8,116#u8] ∧ z.val = (3 + count)*8 ∧ Table three after table 3#u64 bald_elf_types.SHT_PROGBITS s.got z 8#u64
    else l.sections = none ∧ after = one

/-- Each table for the PLT has a section of its own, and no other section changes. The caller combines `.got.plt` with `.got` only on ARM. -/
theorem plt_sections {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length + 3 < 2^32)
    (metadata : bald_layout_types.DynamicMetadata) (iplt : bald_iplt_table.IpltTable) (routing : bald_layout_dyn_got.IfuncRouting) (protection : PltProtection) (descriptors : Std.U64)
    (few : metadata.plt_syms.val.length < 2^32) (few2 : iplt.keys.val.length < 2^32) (few3 : descriptors.val < 2^32) (x86 : protection.arm_got = false) :
    let count := metadata.plt_syms.val.length
    let records := count + (if routing.in_jmprel then iplt.keys.val.length else 0) + descriptors.val
    Every (configure_plt_relocations metadata before iplt routing .X86_64 protection descriptors) fun out =>
      if records = 0 then out.1.relocations = none ∧ out.1.sections = none ∧ out.2 = before else
        PltTables before out.2 count records (count ≠ 0 || (descriptors.val ≠ 0 && !protection.bind_now)) protection.retpoline protection.bind_now protection.pads out.1 := by
  intro count records
  obtain ⟨a,b,c,d,e,f,g,h⟩ := facts
  have sp : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Sparc64 = ok false := by simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have pp : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Ppc32 = ok false := by simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have sh : bald_elf_types.Arch.is_sh4 .X86_64 = ok false := rfl
  have xx : bald_elf_types.Arch.is_x86_64 .X86_64 = ok true := by simp [bald_elf_types.Arch.is_x86_64,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have ar : bald_elf_types.Arch.is_arm .X86_64 = ok false := rfl
  have pure_ (l : Bool) : aarch64_purecode .X86_64 l = ok 0#u64 := by cases l <;> simp [aarch64_purecode,d]
  obtain ⟨pads,near,pac,long,thumb,power,retpoline,now,pic,combined⟩ := protection
  dsimp only at x86
  subst x86
  dsimp only
  have plain_ : Every (entry_sizes .X86_64 ⟨pads,near,pac,long,thumb,power,retpoline,now,pic,false⟩ (UScalar.cast .U64 metadata.plt_syms.len) false) fun s => s.stub = 0#u64 ∧ s.header = 16#u64 ∧ s.entry = 16#u64 := by
    unfold entry_sizes
    simp only [ar,bind_ok,uncurry,Bool.false_eq_true,ite_false,bald_elf_arch_dynamic.plt0_size,bald_elf_arch_dynamic.plt_entry_size,bald_elf_arch_dynamic.dynamic]
    refine Every.step fun ⟨_,i⟩ hi => Every.value ?_
    obtain ⟨j,hj,hi⟩ := ParseRun.bind_ok.1 hi
    obtain rfl : j = i := congrArg Prod.snd (ParseRun.same hi)
    have entry : bald_elf_arch_dynamic.X86_64.plt_entry_size = 16#u64 := by simp [bald_elf_arch_dynamic.X86_64,bald_elf_arch_dynamic.BASE]
    have header : bald_elf_arch_dynamic.X86_64.plt0_size = 16#u64 := by simp [bald_elf_arch_dynamic.X86_64]
    rw [header] at hj
    have := plus (a := 16#u64) (b := 0#u64) (c := j) rfl (by decide) (by first | exact .inl hj | exact .inr hj)
    exact ⟨rfl,UScalar.eq_of_val_eq this,entry⟩
  have permissions : (2#u64 ||| 4#u64 ||| 0#u64 ||| 0#u64 : Std.U64) = 6#u64 := rfl
  have count_ : (UScalar.cast .U64 metadata.plt_syms.len : Std.U64).val = count := by
    rw [UScalar.cast_val_eq]; simp; omega
  unfold configure_plt_relocations
  simp only [allocated,writable,executable,a,b,c,d,e,f,g,h,sp,pp,sh,xx,ar,pure_,either_,wide_,bytes_,permissions,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true,ite_self]
  generalize (UScalar.cast .U64 metadata.plt_syms.len : Std.U64) = m at *
  refine Every.step fun r hr => Every.step fun s hs => Every.step fun n hn => Every.step fun p hp => Every.step fun t ht => ?_
  obtain rfl : retpoline = r := by cases retpoline <;> exact ParseRun.same hr
  obtain rfl : (pads && !retpoline) = s := by cases pads <;> cases retpoline <;> exact ParseRun.same hs
  have n_ : n.val = if routing.in_jmprel then iplt.keys.val.length else 0 := by
    split at hn <;> rename_i y <;> cases ParseRun.same hn
    · rw [ite_eq_left y,UScalar.cast_val_eq]; simp; omega
    · rw [ite_eq_right y]; rfl
  have small : n.val < 2^32 := by rw [n_]; split <;> omega
  have p_ : p.val = count + n.val := plus (b := n) (c := p) count_ (by omega) (by first | exact .inl hp | exact .inr hp)
  have t_ : t.val = records := by
    rw [plus (b := descriptors) (c := t) p_ (by omega) (by first | exact .inl ht | exact .inr ht),n_]
  have total : records < 2^40 := by rw [← t_]; omega
  clear_value records
  refine Every.either (fun x => ?_) fun x => ?_
  · have none_ : records = 0 := by rw [← t_,x]; rfl
    simp only [none_,ite_true]
    refine Every.step fun l hl => Every.value ?_
    simp [PltLayout.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default] at hl
    subst hl; exact ⟨rfl,rfl,rfl⟩
  have some_ : ¬records = 0 := by rw [← t_]; exact fun h => x (UScalar.eq_of_val_eq h)
  simp only [some_,ite_false]
  refine Every.step fun ⟨k,one⟩ rel => Every.step fun ⟨one',e⟩ he => ?_
  obtain ⟨label,w,label_,w_,rela⟩ := relocations mode names (by omega) t (by omega) _ rel
  dsimp only at rela
  have entries : one' = one ∧ e = (count ≠ 0 || (descriptors.val ≠ 0 && !now)) := by
    split at he <;> rename_i y
    · cases ParseRun.same he
      have : count ≠ 0 := fun h => (bne_iff_ne.1 y) (UScalar.eq_of_val_eq (count_.trans h))
      simp [this]
    · have : count = 0 := by
        rw [← count_]; simpa using y
      obtain ⟨b,hb,he⟩ := ParseRun.bind_ok.1 he
      cases ParseRun.same he
      refine ⟨rfl,?_⟩
      split at hb <;> rename_i z <;> cases ParseRun.same hb
      · have : descriptors.val ≠ 0 := fun h => (bne_iff_ne.1 z) (UScalar.eq_of_val_eq h)
        cases now <;> simp [*]
      · have : descriptors.val = 0 := by simpa using z
        simp [*]
  obtain ⟨rfl,rfl⟩ := entries
  refine Every.either (fun y => ?_) fun y => Every.value ⟨label,k,w,one',label_,rfl,by rw [w_,t_],rela,by rw [ite_eq_right y]; exact ⟨rfl,rfl⟩⟩
  refine Every.step fun ⟨two,lazy⟩ hl => ?_
  have between : two.append_descriptions = false ∧ Names two ∧ two.secs.val.length ≤ one'.secs.val.length + 1 ∧ (if pads && !retpoline then
      ∃ (label : Slice Std.U8) (j : OutputSectionId) (w : Std.U64), label.val = [46#u8,112#u8,108#u8,116#u8] ∧ lazy = some j ∧
          w.val = 16 + count*16 ∧ Table one' two label 6#u64 bald_elf_types.SHT_PROGBITS j w 16#u64 else lazy = none ∧ two = one') := by
    split at hl <;> rename_i z
    · obtain ⟨⟨j,two'⟩,run,hl⟩ := ParseRun.bind_ok.1 hl
      cases ParseRun.same hl
      obtain ⟨label,w,l,w_,t⟩ := lazy_ (rela.mode.trans mode) rela.names (by have := rela.grows; omega) m (by omega) _ run
      exact ⟨t.mode.trans (rela.mode.trans mode),t.names,t.grows,by rw [ite_eq_left z]; exact ⟨label,j,w,l,rfl,by rw [w_,count_],t⟩⟩
    · cases ParseRun.same hl
      exact ⟨rela.mode.trans mode,rela.names,by omega,by rw [ite_eq_right z]; exact ⟨rfl,rfl⟩⟩
  obtain ⟨mode2,names2,room2,between⟩ := between
  refine Every.step fun pad _ => Every.step fun z hz => Every.step fun code hc => Every.step fun ⟨c,mid⟩ get => Every.step fun ⟨sec,back⟩ write =>
    Every.step fun i9 h9 => Every.step fun i10 h10 => Every.step fun i11 h11 => Every.step fun new made => Every.step fun ⟨g,after⟩ slot => Every.step fun ⟨after',_⟩ h12 => Every.step fun _ _ => Every.value ?_
  have sizes : z.stub = 0#u64 ∧ (z.header.val,z.entry.val) = geometry retpoline now pads := by
    split at hz <;> rename_i u
    · cases u
      cases now <;> simp [bald_x86_retpoline.plt_geometry] at hz <;> subst hz <;> exact ⟨rfl,rfl⟩
    · have u : retpoline = false := by simpa using u
      subst u
      split at hz <;> rename_i v
      · cases ParseRun.same hz
        have v : pads = true := by simpa using v
        subst v; exact ⟨rfl,rfl⟩
      · have v : pads = false := by simpa using v
        subst v
        obtain ⟨q,w,l⟩ := plain_ _ hz
        exact ⟨q,by rw [w,l]; rfl⟩
  have code_ : code.val = (if pads && !retpoline then [46#u8,112#u8,108#u8,116#u8,46#u8,115#u8,101#u8,99#u8] else [46#u8,112#u8,108#u8,116#u8]) := by
    split at hc <;> rename_i u <;> cases ParseRun.same hc
    · rw [ite_eq_left u]; rfl
    · rw [ite_eq_right u]; rfl
  obtain ⟨stub,sizes⟩ := sizes
  have small_ : z.header.val ≤ 48 ∧ z.entry.val ≤ 32 := by
    have h1 := congrArg Prod.fst sizes
    have h2 := congrArg Prod.snd sizes
    dsimp only at h1 h2
    rw [h1,h2]
    cases retpoline <;> cases now <;> cases pads <;> decide
  have i9_ : i9.val = z.header.val := by
    rw [stub] at h9
    first
      | (rw [← ParseRun.same h9]
         show (z.header.bv - 0#64).toNat = _
         rw [BitVec.sub_zero]; rfl)
      | (have := UScalar.sub_equiv z.header 0#u64
         rw [h9] at this
         simp at this; omega)
  have product : count * z.entry.val ≤ count * 32 := Nat.mul_le_mul_left _ small_.2
  have i10_ : i10.val = count*z.entry.val := times (b := z.entry) (c := i10) count count_ (by omega) (by first | exact .inl h10 | exact .inr h10)
  have i11_ : i11.val = z.header.val + count*z.entry.val := by
    rw [plus (b := i10) (c := i11) i9_ (by omega) (by first | exact .inl h11 | exact .inr h11),i10_]
  have kind : Flat code bald_elf_types.SHT_PROGBITS := flat _ (by rw [code_]; split <;> decide) (by rw [code_]; split <;> decide)
  have third := written_ (payload mode2 names2 (by have := rela.grows; omega) _ _ _ kind _ get) write made (last := {new with entsize := z.entry}) ⟨rfl,rfl,.inr rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨q,q_,last⟩ := slots (third.mode.trans mode2) third.names (by have := rela.grows; have := third.grows; omega) m (by omega) _ _ (flat _ (by simp) (by simp)) _ slot
  obtain rfl : after = after' := by split at h12 <;> cases ParseRun.same h12 <;> rfl
  refine ⟨label,k,w,one',label_,rfl,by rw [w_,t_],rela,?_⟩
  rw [ite_eq_left y]
  refine ⟨_,two,_,code,_,i11,q,rfl,rfl,sizes,rfl,?_,code_,i11_,third,?_,by rw [q_,count_],last⟩
  · exact between
  · rfl

#print axioms plt_sections
end PltSizes
