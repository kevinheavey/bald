import PayloadSections
/-! The section of the GOT is as large as its table, and the loader gets the records that the thread-local words need. -/
open Aeneas Aeneas.Std Result bald_layout_dyn bald_layout_dyn.bald_layout_dyn_plt bald_layout_dyn.bald_layout_dyn_got bald_layout_dyn.bald_layout_dyn_copies AllPaths
set_option linter.unusedSimpArgs false
-- The sum is checked or wraps, depending on the overflow checks.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace GotSizes
open PayloadSections
open bald_got_key (GotEntry GotTarget)
open bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [Foreign σ]

/-- The permissions of a section. -/
theorem allocated : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rfl
theorem writable : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rfl
theorem executable : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rfl

theorem changed (v : alloc.vec.Vec OutputSection) (k : OutputSectionId) {x put}
    (run : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut v k = ok (x,put)) :
    v.val[k.val]? = some x ∧ ∀ y, (put y).val = v.val.set k.val y := by
  have wide : (UScalar.cast .Usize k : Std.Usize).val = k.val := by simp
  unfold alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut at run
  simp only [OutputSectionId.index,bind_ok] at run
  have := written v _ run
  rwa [wide] at this

/-- The alignment for Bald's own data also keeps a larger one that the section has. -/
theorem generated {s t : OutputSection} {a : Std.U64} (run : s.set_generated_alignment a = ok t) :
    t.name = s.name ∧ t.size = s.size ∧ t.align = core.cmp.impls.OrdU64.max s.align a ∧ t.flags = s.flags ∧ t.sh_type = s.sh_type := by
  unfold OutputSection.set_generated_alignment at run
  obtain ⟨_,_,run⟩ := ParseRun.bind_ok.1 run
  obtain ⟨_,x,run⟩ := ParseRun.bind_ok.1 run
  cases ParseRun.same x
  cases ParseRun.same run
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The size and then the alignment of a section that was found. -/
theorem sized {before mid : bald_layout_script_types.OutSecs} {n f ty k} (h : Found before mid n f ty k) {size a : Std.U64} {r1 r2 : OutputSection × (OutputSection → alloc.vec.Vec OutputSection)} {last : OutputSection}
    (one : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut mid.secs k = ok r1)
    (two : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut (r1.2 {r1.1 with size}) k = ok r2)
    (three : r2.1.set_generated_alignment a = ok last) : Table before {mid with secs := r2.2 last} n f ty k size a := by
  obtain ⟨at_,put⟩ := changed _ _ one
  obtain ⟨at2,put2⟩ := changed _ _ two
  obtain ⟨x,y,z,v,w⟩ := generated three
  rw [put,List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1] at at2
  have same := Option.some.inj at2
  rw [← same] at x y z v w
  have size_ : last.size = size := y
  rw [← size_]
  exact h.table at_ x z (.inl v) (.inl w) (by rw [put2,put,List.set_set])

/-- The same after a change of the flags. -/
private theorem flagged {before mid : bald_layout_script_types.OutSecs} {n f ty k} (h : Found before mid n f ty k) {size a : Std.U64} {r0 r1 r2 : OutputSection × (OutputSection → alloc.vec.Vec OutputSection)} {last : OutputSection}
    (zero : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut mid.secs k = ok r0)
    (one : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut (r0.2 {r0.1 with flags := r0.1.flags ||| f}) k = ok r1)
    (two : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut (r1.2 {r1.1 with size}) k = ok r2)
    (three : r2.1.set_generated_alignment a = ok last) : Table before {mid with secs := r2.2 last} n f ty k size a := by
  obtain ⟨at_,put⟩ := changed _ _ zero
  obtain ⟨at1,put1⟩ := changed _ _ one
  obtain ⟨at2,put2⟩ := changed _ _ two
  obtain ⟨x,y,z,v,w⟩ := generated three
  have inside := (List.getElem?_eq_some_iff.1 at_).1
  rw [put,List.getElem?_set_self inside] at at1
  have same1 := Option.some.inj at1
  rw [put1,put,List.set_set,List.getElem?_set_self inside] at at2
  have same := Option.some.inj at2
  rw [← same,← same1] at x y z v w
  have size_ : last.size = size := y
  rw [← size_]
  exact h.table at_ x z (.inr v) (.inl w) (by rw [put2,put1,put,List.set_set,List.set_set])

theorem times {a b c : Std.U64} (n : Nat) (few : a.val = n) (small : n * b.val < 2^64) (run : a * b = ok c ∨ lift (core.num.U64.wrapping_mul a b) = ok c) : c.val = n * b.val := by
  rcases run with run | run
  · rw [ParseRun.times run,few]
  · rw [← ParseRun.same run]
    simp only [core.num.U64.wrapping_mul,UScalar.wrapping_mul_val_eq,UScalar.size_def,few]
    exact Nat.mod_eq_of_lt small

theorem plus {a b c : Std.U64} {n : Nat} (is : a.val = n) (small : n + b.val < 2^64) (run : a + b = ok c ∨ lift (core.num.U64.wrapping_add a b) = ok c) : c.val = n + b.val := by
  rcases run with run | run
  · rw [ParseRun.plus run,is]
  · rw [← ParseRun.same run]
    simp only [core.num.U64.wrapping_add,UScalar.wrapping_add_val_eq,UScalar.size_def,is]
    exact Nat.mod_eq_of_lt small

-- These steps return in both builds. A sum or product is a step of its own, which can wrap.
theorem either_ (a b : Std.U64) : lift (a ||| b) = ok (a ||| b) := rfl
theorem wide_ (a : Std.Usize) : lift (UScalar.cast .U64 a) = ok (UScalar.cast .U64 a) := rfl
theorem bytes_ {n : Std.Usize} (a : Array Std.U8 n) : lift a.to_slice = ok a.to_slice := rfl

theorem facts : bald_elf_types.Arch.got_entry_size .X86_64 = ok 8#u64 ∧ bald_elf_types.Arch.reloc_entry_size .X86_64 = ok 24#u64 ∧ bald_elf_types.Arch.is_ppc64 .X86_64 = ok false ∧
    bald_elf_types.Arch.is_aarch64 .X86_64 = ok false ∧ bald_elf_types.Arch.uses_rela .X86_64 = ok true ∧ bald_elf_types.Arch.word_size .X86_64 = ok 8#u64 ∧
    bald_elf_types.Arch.is_x86_family .X86_64 = ok true ∧ bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .X86 = ok false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [bald_elf_types.Arch.got_entry_size,bald_elf_types.Arch.reloc_entry_size,bald_elf_types.Arch.reloc_format,bald_elf_types.Arch.is_ppc64,bald_elf_types.Arch.is_aarch64,
      bald_elf_types.Arch.uses_rela,bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit,bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64,
      bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant,bald_elf_types.RelocFormat.read_discriminant]
  all_goals first | rfl | decide

/-- The sections for `n` IFUNCs on x86-64: `.iplt` with 16 bytes for each stub, and 32 more for a retpoline, `.igot` with 8 bytes for each word, and
in a program without a loader `.rela.iplt` with 24 bytes for each relocation. -/
def IfuncTables (before after : bald_layout_script_types.OutSecs) (n : Nat) (retpoline static : Bool) (s : bald_layout_types.IfuncSections) : Prop :=
  ∃ (stubs words : Slice Std.U8) (one two : bald_layout_script_types.OutSecs) (x y : Std.U64), stubs.val = [46#u8,105#u8,112#u8,108#u8,116#u8] ∧ words.val = [46#u8,105#u8,103#u8,111#u8,116#u8] ∧
    x.val = n*16 + (if retpoline then 32 else 0) ∧ y.val = n*8 ∧ Table before one stubs 6#u64 bald_elf_types.SHT_PROGBITS s.iplt x 16#u64 ∧ Table one two words 3#u64 bald_elf_types.SHT_PROGBITS s.igot y 8#u64 ∧
    if static then ∃ (relocations : Slice Std.U8) (k : OutputSectionId) (z : Std.U64), relocations.val = [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,105#u8,112#u8,108#u8,116#u8] ∧ s.rela_iplt = some k ∧
      z.val = n*24 ∧ Table two after relocations 2#u64 bald_elf_types.SHT_RELA k z 8#u64
    else s.rela_iplt = none ∧ after = two

/-- Each table for IFUNCs has a section of its own, and no other section changes. -/
theorem ifunc_sections {outsecs : bald_layout_script_types.OutSecs} (mode : outsecs.append_descriptions = false) (names : Names outsecs) (room : outsecs.secs.val.length + 2 < 2^32)
    (iplt : bald_iplt_table.IpltTable) (few : iplt.keys.val.length < 2^32) (routing : IfuncRouting) (lld pic retpoline ibt pac replacing : Bool) :
    Every (configure_ifunc_sections outsecs iplt routing .X86_64 (lld,pic) retpoline ibt pac replacing) fun out =>
      (out.1 = none → out.2 = outsecs ∧ iplt.keys.val = []) ∧
      ∀ s, out.1 = some s → IfuncTables outsecs out.2 iplt.keys.val.length retpoline (!routing.in_jmprel && !routing.in_rela_dyn) s := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := facts
  unfold configure_ifunc_sections
  simp only [allocated,writable,executable,a,b,c,d,e,f,g,h,either_,wide_,bytes_,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true,ite_self]
  have count : (UScalar.cast .U64 iplt.keys.len : Std.U64).val = iplt.keys.val.length := by
    rw [UScalar.cast_val_eq]
    simp
    omega
  refine Every.step fun none_ hn => Every.either (fun x => Every.value ⟨fun _ => ⟨rfl,?_⟩,by simp⟩) fun _ => ?_
  · subst x
    simpa [alloc.vec.Vec.is_empty] using hn
  refine Every.step fun tail ht => Every.step fun r1 get1 => Every.step fun w0 h0 => Every.step fun r2 h1 => Every.step fun w1 h2 => Every.step fun w2 h3 => Every.step fun t1 h4 => ?_
  have first : ∃ x : Std.U64, x.val = iplt.keys.val.length*16 + (if retpoline then 32 else 0) ∧ r2.2 = x ∧ r2.1 = w0.2 {w0.1 with flags := w0.1.flags ||| 6#u64} := by
    have entry : bald_layout_types.IPLT_ENTRY_SIZE = 16#u64 := by unfold bald_layout_types.IPLT_ENTRY_SIZE; rfl
    have thunk : bald_x86_retpoline.IPLT_THUNK_SIZE = 32#u64 := by unfold bald_x86_retpoline.IPLT_THUNK_SIZE; rfl
    rw [entry,thunk] at h1
    cases retpoline
    · cases ParseRun.same ht
      obtain ⟨q,test,h1⟩ := ParseRun.bind_ok.1 h1
      obtain rfl : q = false := by
        simpa [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_layout_types.IpltTail.Insts.CoreCmpPartialEqIpltTail.eq,Discriminant.read_discriminant,bald_layout_types.IpltTail.read_discriminant] using test.symm
      obtain ⟨z,product,h1⟩ := ParseRun.bind_ok.1 h1
      cases ParseRun.same h1
      exact ⟨z,by simpa using times (b := 16#u64) _ count (by simp; omega) (by first | exact .inl product | exact .inr product),rfl,rfl⟩
    · cases ParseRun.same ht
      obtain ⟨q,test,h1⟩ := ParseRun.bind_ok.1 h1
      obtain rfl : q = true := by
        simpa [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_layout_types.IpltTail.Insts.CoreCmpPartialEqIpltTail.eq,Discriminant.read_discriminant,bald_layout_types.IpltTail.read_discriminant] using test.symm
      obtain ⟨z,product,h1⟩ := ParseRun.bind_ok.1 h1
      obtain ⟨u,sum,h1⟩ := ParseRun.bind_ok.1 h1
      cases ParseRun.same h1
      have z_ := times (b := 16#u64) _ count (by simp; omega) (by first | exact .inl product | exact .inr product)
      refine ⟨u,?_,rfl,rfl⟩
      have := plus (b := 32#u64) z_ (by simp; omega) (by first | exact .inl sum | exact .inr sum)
      simpa using this
  obtain ⟨x,x_,rx,rv⟩ := first
  rw [rv] at h2
  rw [rx] at h3
  have one := flagged (payload mode names (by omega) _ _ _ (flat _ (by simp) (by simp)) _ get1) h0 h2 h3 h4
  refine Every.step fun r3 get2 => Every.step fun w3 h5 => ?_
  -- Only the order of the product differs between the two builds.
  first
    | refine Every.step fun (y : Std.U64) hy => Every.step fun w4 h6 => ?_
    | refine Every.step fun w4 h6 => Every.step fun (y : Std.U64) hy => ?_
  refine Every.step fun w5 h7 => Every.step fun t2 h8 => ?_
  have two := flagged (payload (one.mode.trans mode) one.names (by have := one.grows; omega) _ _ _ (flat _ (by simp) (by simp)) _ get2) h5 h6 h7 h8
  have y_ : y.val = iplt.keys.val.length*8 := times (b := 8#u64) _ count (by simp; omega) (by first | exact .inl hy | exact .inr hy)
  refine Every.step fun r9 last => ?_
  have third : ∃ rela, r9.2.2.2.2 = rela ∧ IfuncTables outsecs ⟨r9.1,r9.2.1,r9.2.2.1,r9.2.2.2.1⟩ iplt.keys.val.length retpoline (!routing.in_jmprel && !routing.in_rela_dyn)
      ⟨r1.1,r3.1,rela,routing.in_rela_dyn,tail,ibt,false⟩ := by
    refine ⟨_,rfl,_,_,_,_,x,y,?_,?_,x_,y_,one,two,?_⟩
    · rfl
    · rfl
    cases p : routing.in_jmprel
    · cases q : routing.in_rela_dyn
      · rw [p,q] at last
        simp only [Bool.false_eq_true,ite_false] at last
        obtain ⟨r4,get3,last⟩ := ParseRun.bind_ok.1 last
        first
          | (obtain ⟨(z : Std.U64),hz,last⟩ := ParseRun.bind_ok.1 last
             obtain ⟨w6,h9,last⟩ := ParseRun.bind_ok.1 last)
          | (obtain ⟨w6,h9,last⟩ := ParseRun.bind_ok.1 last
             obtain ⟨(z : Std.U64),hz,last⟩ := ParseRun.bind_ok.1 last)
        obtain ⟨w7,h10,last⟩ := ParseRun.bind_ok.1 last
        obtain ⟨t3,h11,last⟩ := ParseRun.bind_ok.1 last
        cases ParseRun.same last
        have three := sized (plain (two.mode.trans (one.mode.trans mode)) two.names (by have := one.grows; have := two.grows; omega) _ _ _ (flat _ (by simp) (by simp)) _ get3) h9 h10 h11
        exact ⟨_,_,z,rfl,rfl,times (b := 24#u64) _ count (by simp; omega) (by first | exact .inl hz | exact .inr hz),three⟩
      · rw [p,q] at last
        cases ParseRun.same last
        exact ⟨rfl,rfl⟩
    · rw [p] at last
      cases ParseRun.same last
      exact ⟨rfl,rfl⟩
  obtain ⟨rela,rela_,third⟩ := third
  subst rela_
  refine Every.step fun r5 _ => Every.either (fun _ => Every.step fun _ _ => Every.value ⟨by simp,?_⟩) fun _ => Every.value ⟨by simp,?_⟩ <;> rintro _ ⟨⟩ <;> exact third

section
variable [ForeignCalls σ]

/-- `.got` gets the size and the alignment that the table of the GOT asks for, and no other section changes. Without words there is a
section only if somebody asks for it. -/
theorem got_section {outsecs : bald_layout_script_types.OutSecs} (mode : outsecs.append_descriptions = false) (names : Names outsecs) (room : outsecs.secs.val.length < 2^32)
    (got : bald_got_types.GotTable) (r : bald_resolve_types.Resolution) (wants : Bool × Bool) (force : Bool) :
    Every (configure_got_section outsecs got r wants force) fun out =>
      (out.1 = none → out.2 = outsecs ∧ got.entries.val = []) ∧
      ∀ k, out.1 = some k → ∃ dot, dot.val = [46#u8,103#u8,111#u8,116#u8] ∧ Table outsecs out.2 dot 3#u64 bald_elf_types.SHT_PROGBITS k got.size got.word := by
  obtain ⟨base,x86⟩ := wants
  unfold configure_got_section
  simp only [allocated,writable,uncurry,bind_ok]
  refine Every.step fun toc _ => Every.step fun b hb => ?_
  have tail (dot : Slice Std.U8) (dot_ : dot.val = [46#u8,103#u8,111#u8,116#u8]) : Every (do
      let (index, outsecs1) ← bald_layout_script_types.OutSecs.get_payload_sec outsecs dot 3#u64 bald_elf_types.SHT_PROGBITS
      let (sec, back) ← alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut outsecs1.secs index
      let i2 ← lift (sec.flags ||| 3#u64)
      let i3 ← if sec.sh_type = bald_elf_types.SHT_NOBITS then ok bald_elf_types.SHT_PROGBITS else ok sec.sh_type
      let i4 ← if x86 = true then if (got.size != 0#u64) = true then ok got.word else ok sec.entsize else ok sec.entsize
      let new ← OutputSection.set_generated_alignment { sec with flags := i2, sh_type := i3, size := got.size, entsize := i4 } got.word
      ok (some index, { outsecs1 with secs := back new })) fun out => (out.1 = none → out.2 = outsecs ∧ got.entries.val = []) ∧
      ∀ k, out.1 = some k → ∃ dot, dot.val = [46#u8,103#u8,111#u8,116#u8] ∧ Table outsecs out.2 dot 3#u64 bald_elf_types.SHT_PROGBITS k got.size got.word := by
    refine Every.step fun ⟨k,o1⟩ get => Every.step fun ⟨sec,back⟩ write => Every.known rfl (Every.step fun i3 kind => Every.step fun i4 _ => Every.step fun new made => Every.value ⟨by simp,?_⟩)
    rintro _ ⟨⟩
    obtain ⟨here,put⟩ := changed _ _ write
    obtain ⟨n,s,a,v,w⟩ := generated made
    have s : new.size = got.size := s
    have stays : new.sh_type = sec.sh_type ∨ new.sh_type = bald_elf_types.SHT_PROGBITS ∧ bald_elf_types.SHT_PROGBITS = bald_elf_types.SHT_PROGBITS := by
      rw [w]
      split at kind <;> cases ParseRun.same kind
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl rfl
    exact ⟨dot,dot_,s ▸ (payload mode names room _ _ _ (flat _ (by simp [dot_]) (by simp [dot_])) _ get).table here n a (.inr v) stays (put new)⟩
  refine Every.either (fun x => ?_) fun _ => Every.known rfl (Every.known rfl (tail _ rfl))
  refine Every.step fun s _ => Every.step fun o _ => Every.either (fun _ => ?_) fun _ => Every.known rfl (Every.known rfl (tail _ rfl))
  refine Every.either (fun _ => Every.known rfl (Every.known rfl (tail _ rfl))) fun _ => Every.either (fun _ => Every.known rfl (Every.known rfl (tail _ rfl))) fun _ => Every.value ⟨fun _ => ⟨rfl,?_⟩,by simp⟩
  subst x
  simpa [alloc.vec.Vec.is_empty] using hb
end

/-- The name about which the count asks for this word. -/
def asked (far : GotEntry → GotTarget) : GotEntry → Option GotTarget
  | .TpOff t | .NegTpOff t | .TlsIndex t | .DtpOff t => some t
  | .TpOffAt a b => some (far (.TpOffAt a b))
  | .DtpOffAt a b => some (far (.DtpOffAt a b))
  | _ => none

/-- How many records of the loader a word of the GOT needs apart from those for addresses. `far` has the names of words with an addend. -/
def records (far : GotEntry → GotTarget) (shared loader : Bool) (named : GotTarget → Bool) : GotEntry → Nat
  | .Addr _ | .AddrAt .. | .AuthAddr _ => 0
  | .TpOff t | .NegTpOff t => (named t || shared).toNat
  | .TpOffAt a b => (named (far (.TpOffAt a b)) || shared).toNat
  | .TlsIndex t => if named t then 2 else loader.toNat
  | .TlsLdIndex => loader.toNat
  | .TlsDesc _ | .AuthTlsDesc _ => 1
  | .DtpOff t => (named t).toNat
  | .DtpOffAt a b => (named (far (.DtpOffAt a b))).toNat

theorem sumU64 {I : Type} {it : core.iter.traits.iterator.Iterator I Std.U64} {i : I} {xs : List Std.U64} (h : it.Yields i xs) (fits : (xs.map UScalar.val).sum < 2^64) :
    ∃ r : Std.U64, core.iter.traits.iterator.Iterator.sum.default it core.iter.traits.accum.checked.SumU64 i = ok r ∧
      core.iter.traits.iterator.Iterator.sum.default it core.iter.traits.accum.wrapping.SumU64 i = ok r ∧ r.val = (xs.map UScalar.val).sum := by
  obtain ⟨r,run,value⟩ := h.checkedSum 0#u64 (by rw [UScalar.max_U64_eq]; have : (0#u64 : Std.U64).val = 0 := rfl; omega)
  obtain ⟨w,wrapped,low⟩ := h.wrappingSum 0#u64
  have zero : (0#u64 : Std.U64).val = 0 := rfl
  rw [zero,Nat.zero_add] at value
  have same : w = r := UScalar.eq_of_val_eq (by rw [value,← Nat.mod_eq_of_lt fits]; rw [low,zero,Nat.zero_add,UScalar.size_def]; rfl)
  exact ⟨r,run,same ▸ wrapped,value⟩

private theorem indexed_ (got : bald_got_types.GotTable) : ∃ b, bald_got_types.GotTable.only_indexed_addresses got = ok b := by
  unfold bald_got_types.GotTable.only_indexed_addresses
  split
  · rcases got.global_addr with _|(_|_|_) <;> simp [core.option.Option.as_deref,core.ops.deref.DerefBoxInst,alloc.boxed.Box.deref,std.collections.hash.map.HashMap.is_empty]
  · exact ⟨_,rfl⟩

/-- `count_tls_relocations` counts them word by word. -/
theorem thread_records {F : Type} (inst : core.ops.function.Fn F GotTarget Bool) (got : bald_got_types.GotTable) (shared loader : Bool) (uses : F) (named : GotTarget → Bool)
    (far : GotEntry → GotTarget) (call : ∀ e ∈ got.entries.val, ∀ t, asked far e.1 = some t → inst.call uses t = ok (named t)) (few : got.entries.val.length < 2^62)
    (whole : ∀ e ∈ got.entries.val, ∀ a b, (e.1 = .TpOffAt a b → ∃ n, bald_got_types.GotTable.tpoff_entry got e.1 = ok (some (far e.1,n))) ∧
      (e.1 = .DtpOffAt a b → ∃ n, bald_got_types.GotTable.dtpoff_entry got e.1 = ok (some (far e.1,n))))
    (filed : bald_got_types.GotTable.only_indexed_addresses got = ok true → ∀ e ∈ got.entries.val, ∃ t, e.1 = .Addr t) :
    ∃ n, count_tls_relocations inst got shared loader uses = ok n ∧ n.val = (got.entries.val.map fun e => records far shared loader named e.1).sum := by
  obtain ⟨b,hb⟩ := indexed_ got
  unfold count_tls_relocations
  simp only [hb,bind_ok]
  cases b with
  | true =>
    refine ⟨_,rfl,?_⟩
    have all := filed hb
    rw [List.sum_eq_zero]
    · rfl
    · intro n mem
      obtain ⟨e,in_,rfl⟩ := List.mem_map.1 mem
      obtain ⟨t,is⟩ := all e in_
      rw [is]; rfl
  | false =>
    have one : ∀ e ∈ got.entries.val, ∃ n : Std.U64, (count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64 inst).call_mut (uses,shared,got,loader) e = ok (n,(uses,shared,got,loader)) ∧
        n.val = records far shared loader named e.1 := by
      rintro ⟨e,at_⟩ mem
      have far_ := whole _ mem
      have call := call _ mem
      cases e
      case TpOffAt a b =>
        have call := call _ rfl
        obtain ⟨n,is⟩ := (far_ a b).1 rfl
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records] at is ⊢
        cases shared <;> cases x : named (far (.TpOffAt a b)) <;> simp [is,core.option.Option.expect,call,x,core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      case DtpOffAt a b =>
        have call := call _ rfl
        obtain ⟨n,is⟩ := (far_ a b).2 rfl
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records] at is ⊢
        cases x : named (far (.DtpOffAt a b)) <;> simp [is,core.option.Option.is_some_and,count_tls_relocations.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairGotTargetI64Bool.call_once,call,x,core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      case DtpOff t =>
        have call := call _ rfl
        have is : bald_got_types.GotTable.dtpoff_entry got (.DtpOff t) = ok (some (t,0#i64)) := rfl
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records]
        cases x : named t <;> simp [is,core.option.Option.is_some_and,count_tls_relocations.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairGotTargetI64Bool.call_once,call,x,core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      case TpOff t | NegTpOff t | TlsIndex t =>
        have call := call _ rfl
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records]
        cases shared <;> cases loader <;> cases x : named t <;> simp [call,x,core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      case TlsLdIndex =>
        dsimp only [count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64,count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64.call_mut,records]
        cases loader <;> simp [core.convert.num.FromU64Bool.from,lift] <;> exact ⟨_,rfl,rfl⟩
      all_goals exact ⟨_,rfl,rfl⟩
    choose! g hg using one
    have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref got.entries) 0).map
      (count_tls_relocations.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairGotEntryU64U64 inst) (uses,shared,got,loader) g (fun e mem => (hg e (by simpa [alloc.vec.Vec.deref] using mem)).1)
    rw [List.drop_zero] at yields
    have small : ∀ e, records far shared loader named e ≤ 2 := by
      intro e
      cases e <;> simp only [records] <;> (try split) <;> first | omega | exact (Bool.toNat_le _).trans (by omega)
    have total : ((got.entries.val.map g).map UScalar.val).sum = (got.entries.val.map fun e => records far shared loader named e.1).sum := by
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left fun e mem => (hg e mem).2)
    have fits : (got.entries.val.map fun e => records far shared loader named e.1).sum ≤ got.entries.val.length * 2 := by
      generalize got.entries.val = l
      induction l with
      | nil => simp
      | cons e l ih =>
        have := small e.1
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        omega
    have same : (alloc.vec.Vec.deref got.entries).val = got.entries.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
    rw [same] at yields
    obtain ⟨n,checked,wrapping,value⟩ := sumU64 yields (by rw [total]; omega)
    refine ⟨n,?_,value.trans total⟩
    simp only [Bool.false_eq_true,ite_false]
    refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ?_)
    first | exact checked | exact wrapping

#print axioms got_section
#print axioms thread_records
#print axioms ifunc_sections
end GotSizes
