import ContentsRefuse

/-! The two early successful exits of the translated section walk. A probe
needs one of two prefixes. An alignment retry cannot itself need a retry. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace LinkReference.Equivalence.DriverProductionParse
open bald_input_parse bald_input_parse_tables
open bald_elf_abi (Shdr)
open Relr.Elf.Objects (FileInfo)

/-- Include null, empty and non-allocated sections. The check is on the
suffix at sh_name, exactly as for the section walk's starts_with. -/
def noIR (b : ByteArray) (f : FileInfo) : Bool :=
  f.sections.toList.all fun s =>
    !LinkFinish.hasPrefix (label b f s) ".gnu.lto_" &&
    !LinkFinish.hasPrefix (label b f s) ".gnu.offload_lto_.opts"

private def offload : List Std.U8 :=
  [46#u8,103#u8,110#u8,117#u8,46#u8,111#u8,102#u8,102#u8,108#u8,111#u8,97#u8,
   100#u8,95#u8,108#u8,116#u8,111#u8,95#u8,46#u8,111#u8,112#u8,116#u8,115#u8]

private def IR (l : List Std.U8) : Prop := gccPrefix <+: l ∨ offload <+: l

private theorem gnu_stop {s t : SectionScan} {x nm p}
    (h : SectionScan.note_gnu s x nm p = ok (true,t)) : IR nm.val := by
  unfold SectionScan.note_gnu at h
  peel h with a a_
  cases same a_
  peel h with ir starts
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · rcases tested h with ⟨yes,_⟩ | ⟨_,h⟩
    · exact .inl (starts_ok starts yes)
    peel h with c test
    rcases tested h with ⟨yes,_⟩ | ⟨_,h⟩
    · unfold bald_input_scan.gcc_offload_options at test
      peel test with a a_
      cases same a_
      exact .inr (starts_ok test yes)
    reject h
  · reject h

private theorem note_stop {s t : SectionScan} {i x nm p}
    (h : SectionScan.note s i x nm p = ok (true,t)) : IR nm.val := by
  obtain ⟨_,stop,_⟩ | h := note_path h
  · cases stop
  unfold SectionScan.note_special at h
  iterate 4 peel h with _a _b
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · peel h with r gnu
    obtain ⟨b,r⟩ := r
    rcases tested h with ⟨yes,_⟩ | ⟨_,h⟩
    · subst yes
      exact gnu_stop gnu
    reject h
  · reject h

/-- The low bit selected by normalize_section_alignments is alone.
Halving both operands discards a zero for even x. For odd x the two
high parts are complements in n bits. -/
private theorem lowest (n x : Nat) (lt : x < 2^n) :
    x &&& (2^n - x) = 0 ∨ ∃ k, x &&& (2^n - x) = 2^k := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this]
  | succ n ih =>
    rw [Nat.pow_succ] at lt ⊢
    have hi : (x &&& (2^n * 2 - x)) / 2 = x / 2 &&& ((2^n * 2 - x) / 2) := by
      rw [show 2 = 2^1 from rfl, Nat.and_div_two_pow]
    by_cases even : x % 2 = 0
    · rw [show (2^n * 2 - x) / 2 = 2^n - x / 2 by omega] at hi
      have lo : (x &&& (2^n * 2 - x)) % 2 = 0 := by
        rw [show 2 = 2^1 from rfl,Nat.and_mod_two_pow]
        simp [even]
      obtain z | ⟨k,e⟩ := ih (x / 2) (by omega)
      · rw [z] at hi
        exact .inl (by omega)
      · rw [e] at hi
        exact .inr ⟨k+1,by rw [Nat.pow_succ]; omega⟩
    · have z : x / 2 &&& ((2^n * 2 - x) / 2) = 0 := by
        rw [show (2^n * 2 - x) / 2 = 2^n - (x/2 + 1) by omega]
        refine Nat.eq_of_testBit_eq fun i => ?_
        rw [Nat.testBit_and,Nat.testBit_two_pow_sub_succ (by omega),Nat.zero_testBit]
        cases (x/2).testBit i <;> simp
      rw [z] at hi
      by_cases zero : x &&& (2^n * 2 - x) = 0
      · exact .inl zero
      · exact .inr ⟨0,by omega⟩

private def Aligned (x : Shdr) : Prop :=
  x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64 = 0#u64

private theorem fixed {x y : Shdr} (h : Repaired x y) : Aligned y := by
  have pow : y.sh_addralign.val = 0 ∨ ∃ k, y.sh_addralign.val = 2^k := by
    unfold Repaired at h
    rw [h]
    dsimp only
    rw [UScalar.val_and,UScalar.wrapping_sub_val_eq,UScalar.size_def]
    have lt : x.sh_addralign.val < 2^64 := x.sh_addralign.hBounds
    simp only [UScalarTy.numBits,show (0#u64 : Std.U64).val = 0 by simp,Nat.zero_add]
    by_cases z : x.sh_addralign.val = 0
    · simp [z]
    rw [Nat.mod_eq_of_lt (by omega : 2^64 - x.sh_addralign.val < 2^64)]
    exact lowest _ _ lt
  unfold Aligned
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  simp only [core.num.U64.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def,UScalarTy.numBits,
    show (1#u64 : Std.U64).val = 1 by simp,show (0#u64 : Std.U64).val = 0 by simp]
  rcases pow with z | ⟨k,e⟩
  · simp [z]
  have lt : y.sh_addralign.val < 2^64 := y.sh_addralign.hBounds
  have := Nat.two_pow_pos k
  rw [show (y.sh_addralign.val + (2^64 - 1)) % 2^64 = y.sh_addralign.val - 1 by omega,
    e,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]

private def Clear (names : Slice Std.U8) (l : List Shdr) : Prop :=
  ∀ x ∈ l, ¬ IR (names.val.drop x.sh_name.val)

private theorem clear_of {d : Slice Std.U8} {hs f l}
    (headers : HeadersOf d hs) (tables : LinkObjects.Tables (bytes d.val) f)
    (clean : noIR (bytes d.val) f = true)
    (repairs : List.Forall₂ (fun x y => y = x ∨ Repaired x y) hs.sections.val l) :
    Clear hs.shstrtab l := by
  intro x mem hit
  obtain ⟨s,there,offset⟩ := labels_of headers tables repairs x mem
  have no := List.all_eq_true.mp clean s (Array.mem_toList_iff.mpr there)
  rcases hit with gcc | opts
  · have found := label_prefix (text := ".gnu.lto_") (pre := gccPrefix) (by decide) (by decide)
      headers.names tables offset gcc
    simp [found] at no
  · have found := label_prefix (text := ".gnu.offload_lto_.opts") (pre := offload) (by decide) (by decide)
      headers.names tables offset opts
    simp [found] at no

private def Exit (l : List Shdr) (w : Walk) : Prop :=
  (∃ s, w = .Object s) ∨ (w = .Unaligned ∧ ∃ x ∈ l, ¬ Aligned x)

private theorem done_exit {nm : Str} {d : Slice Std.U8} {e l names policy it back s ns w k}
    (gnu : policy.lld = false) (at_ : Before l k it) (clean : Clear names l.val)
    (h : walk_sections_loop.body nm d e l names policy it back s ns = ok (.done (.Ok w))) :
    Exit l.val w := by
  unfold walk_sections_loop.body at h
  peel h with r step
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,x,rfl,_,here,_⟩ := next_ok at_ step
  · peel h with f _f
    peel h with g _g
    obtain ⟨r,_⟩ := g
    peel h with c go
    obtain ⟨m,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · cases same h
      exact .inl ⟨_,rfl⟩
    · peel h with r bad
      cases same h
      exact (residual bad).elim
  · have mem := List.mem_of_getElem? here
    peel h with ahead _a
    peel h with _u _p
    replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,h⟩ := h
    peel h with low sub
    peel h with bits mask
    obtain ⟨yes,h⟩ | ⟨_,h⟩ := tested h
    · cases same h
      rw [← same mask,← same sub] at yes
      exact .inr ⟨rfl,x,mem,by simpa only [Aligned,bne_iff_ne] using yes⟩
    peel h with off _c
    skip h with _far
    peel h with top _m
    skip h with _big
    peel h with low' _l
    peel h with bits' _b
    skip h with _bad
    peel h with nm' named
    peel h with r _measured
    obtain ⟨r,ns',back'⟩ := r
    peel h with c go
    obtain ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      peel h with r bad
      cases same h
      exact (residual bad).elim
    peel h with r noted
    obtain ⟨b,s'⟩ := r
    obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
    · subst yes
      exfalso
      apply clean x mem
      rcases note_stop noted with hit | hit
      · exact .inl (name_drop named hit)
      · exact .inr (prefix_drop (by decide) named hit)
    peel h with inside _in
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · cases same h
    · peel h with err _err
      cases same h

variable {σ : Type} [Foreign σ]

private theorem walk_exit {storage} {nm : Str} {headers policy w} (gnu : policy.lld = false)
    (clean : Clear headers.shstrtab headers.sections.val)
    (h : walk_sections (σ := σ) storage nm headers policy = ok (.Ok w)) : Exit headers.sections.val w := by
  unfold walk_sections at h
  iterate 4 peel h with _a _b
  peel h with r _r
  obtain ⟨r,_⟩ := r
  peel h with cf go
  obtain ⟨cf,_⟩ := cf
  cases cf with
  | Break e =>
    cases r with
    | Ok v => simp [core.result.Result.Insts.CoreOpsTry.branch_mut] at go
    | Err e' =>
      have := congrArg Prod.fst (same go)
      dsimp only at this h
      cases this
      exact (residual h).elim
  | Continue v =>
    peel h with it first
    cases same first
    peel h with it start
    cases same start
    unfold walk_sections_loop at h
    refine loop_ok (fun a => ∃ k, Before headers.sections k a.1)
      (fun a => headers.sections.val.length - a.1.iter.i)
      (fun r => r = .Ok w → Exit headers.sections.val w) ?_ ?_ _ _ ⟨0,rfl,rfl⟩ h rfl
    · rintro ⟨it,back,s,ns⟩ y ⟨k,at_⟩ run
      obtain ⟨it',back',s',ns',e,lt,at',_⟩ | ⟨_,e,_⟩ :=
        step_bit (bit := fun _ _ => false) (reason := Gcc)
          (fun _ _ yes => by cases yes) at_ (fun yes => by cases yes) run
      · cases e
        refine ⟨⟨k+1,at'⟩,?_⟩
        dsimp only at at_ ⊢
        rw [at_.1,at'.1]
        dsimp only
        omega
      · cases e
    · rintro ⟨it,back,s,ns⟩ _ ⟨k,at_⟩ run rfl
      exact done_exit gnu at_ clean run

/-- A successful scan of ordinary sections produces the scan record,
even with probing enabled and after any alignment repair. -/
theorem scan_object {storage} {nm : Str} {hs hs' policy w} {d : Slice Std.U8} {f}
    (gnu : policy.lld = false) (headers : HeadersOf d hs) (tables : LinkObjects.Tables (bytes d.val) f)
    (clean : noIR (bytes d.val) f = true)
    (h : scan_sections (σ := σ) storage nm hs policy = ok (.Ok w,hs')) :
    (∃ s, w = .Object s) ∧ hs'.data = d ∧ hs'.ehdr = hs.ehdr := by
  unfold scan_sections at h
  peel h with r walk
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · have first := walk_exit gnu (clear_of headers tables clean (List.forall₂_same.mpr fun _ _ => .inl rfl)) walk
    peel h with p e
    rcases first with ⟨s,rfl⟩ | ⟨rfl,_⟩
    all_goals cases same e
    · cases same h
      exact ⟨⟨_,rfl⟩,headers.data,rfl⟩
    · replace h := (tested h).resolve_right fun ⟨no,_⟩ => no rfl
      obtain ⟨_,h⟩ := h
      peel h with l norm
      peel h with r second
      cases same h
      have all := repaired_ok norm
      have clear := clear_of headers tables clean (all.imp fun _ _ => .inr)
      refine ⟨?_,headers.data,rfl⟩
      refine (walk_exit (headers := {hs with sections := l}) gnu clear second).resolve_right ?_
      rintro ⟨_,y,mem,bad⟩
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
      have lt' : i < hs.sections.val.length := by rw [all.length_eq]; exact lt
      exact bad (fixed ((List.forall₂_iff_get.mp all).2 i lt' lt))
  · peel h with r bad
    cases same h
    exact (residual bad).elim

#print axioms scan_object
end LinkReference.Equivalence.DriverProductionParse
