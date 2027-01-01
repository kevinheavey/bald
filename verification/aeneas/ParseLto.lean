import ParseHeadErrors

/-! The parser notes GCC's intermediate code only if a section is named for it. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_parse_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The start of the names of sections with GCC's intermediate code. -/
def gccPrefix : List Std.U8 := [46#u8,103#u8,110#u8,117#u8,46#u8,108#u8,116#u8,111#u8,95#u8]

/-- The name of the section starts so. -/
def Gcc (names : Slice Std.U8) (x : Shdr) : Prop := gccPrefix <+: names.val.drop x.sh_name.val

theorem gnu_lto {s t : SectionScan} {x nm p} (h : SectionScan.note_gnu s x nm p = ok (false,t)) (yes : t.has_lto = true) :
    s.has_lto = true ∨ gccPrefix <+: nm.val := by
  unfold SectionScan.note_gnu at h
  peel h with a a_
  cases same a_
  peel h with ir starts
  have found (e : ir = true) : gccPrefix <+: nm.val := by
    subst e
    unfold core.slice.Slice.starts_with at starts
    obtain ⟨_,starts⟩ | ⟨_,starts⟩ := tested starts
    · rw [core.slice.cmp.PartialEqSlice.eq_u8] at starts
      have := same starts
      rw [beq_iff_eq] at this
      have := List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) this
      rw [List.prefix_iff_eq_take]
      simpa [gccPrefix,Std.Array.to_slice,Std.Array.make] using this
    · cases same starts
  have done_ (e : (s.has_lto || ir) = true) : s.has_lto = true ∨ gccPrefix <+: nm.val := by
    rw [Bool.or_eq_true] at e
    exact e.imp id found
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · cases same h
    peel h with c _c
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · cases same h
    peel h with u1 _1
    peel h with u2 _2
    peel h with u3 _3
    peel h with u4 _4
    cases same h; exact done_ yes
  · peel h with u1 _1
    peel h with u2 _2
    peel h with u3 _3
    peel h with u4 _4
    cases same h; exact done_ yes

theorem kind_lto {s t : SectionScan} {i x nm} (h : SectionScan.note_kind s i x nm = ok t) : t.has_lto = s.has_lto := by
  unfold SectionScan.note_kind at h
  repeat' first
    | (cases same h; rfl)
    | (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    | split at h
    | dsimp only at h

theorem note_lto {s t : SectionScan} {i x nm p} (h : SectionScan.note s i x nm p = ok (false,t)) (yes : t.has_lto = true) :
    s.has_lto = true ∨ gccPrefix <+: nm.val := by
  obtain ⟨_,_,kind⟩ | h := note_path h
  · exact .inl ((kind_lto kind).symm.trans yes)
  unfold SectionScan.note_special at h
  peel h with a _a
  peel h with b _b
  peel h with c _c
  peel h with g _g
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · peel h with r gnu
    obtain ⟨b,r⟩ := r
    obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
    · cases same h
    obtain rfl : b = false := by simpa using no
    peel h with u1 _1
    peel h with u2 _2
    peel h with u3 _3
    peel h with r2 kind
    cases same h
    have := gnu_lto gnu ((kind_lto kind).symm.trans yes)
    exact this
  · peel h with u1 _1
    peel h with u2 _2
    peel h with u3 _3
    peel h with r2 kind
    cases same h
    exact .inl ((kind_lto kind).symm.trans yes)

theorem prefix_drop {pre : List Std.U8} (nonempty : pre ≠ []) {names nm : Slice Std.U8} {off} (h : name_at names off = ok nm) (some_ : pre <+: nm.val) :
    pre <+: names.val.drop off.val := by
  unfold name_at at h
  peel h with i cast
  peel h with o get
  peel h with s empty
  cases same empty
  have found := same h
  cases o with
  | some r =>
    have : r = nm := by simpa [core.option.Option.unwrap_or] using found
    subst this
    rw [← same cast] at get
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at get
    split at get
    · have := Option.some.inj (same get)
      rw [← this] at some_
      simpa [widened] using some_
    · cases same get
  | none =>
    have : nm.val = [] := by
      rw [← found]
      simp [core.option.Option.unwrap_or,Std.Array.to_slice,Std.Array.empty]
    rw [this] at some_
    exact (nonempty (by simpa using some_)).elim

theorem name_drop {names nm : Slice Std.U8} {off} (h : name_at names off = ok nm) (some_ : gccPrefix <+: nm.val) :
    gccPrefix <+: names.val.drop off.val := prefix_drop (by decide) h some_

/-- The parser notes intermediate code only for a section with such a name. -/
def Noted (names : Slice Std.U8) (l : List Shdr) (s : SectionScan) : Prop :=
  s.has_lto = true → ∃ x ∈ l, Gcc names x

/-- A set bit must be justified by a section in this walk, including after alignment repair. -/
def Tracks (bit : Bool → Bool → Bool) (reason : Slice Std.U8 → Shdr → Prop)
    (names : Slice Std.U8) (l : List Shdr) (s : SectionScan) : Prop :=
  bit s.has_lto s.has_rewrites = true → ∃ x ∈ l, reason names x

section
variable {bit : Bool → Bool → Bool} {reason : Slice Std.U8 → Shdr → Prop}
  (note : ∀ {s t : SectionScan} {i x nm p names}, SectionScan.note s i x nm p = ok (false,t) →
    name_at names x.sh_name = ok nm → bit t.has_lto t.has_rewrites = true → bit s.has_lto s.has_rewrites = true ∨ reason names x)
include note

theorem step_bit {nm : Str} {d : Slice Std.U8} {e l names policy it back s ns y} {k}
    (at_ : Before l k it) (seen : Tracks bit reason names l.val s)
    (h : walk_sections_loop.body nm d e l names policy it back s ns = ok y) :
    (∃ it' back' s' ns', y = .cont (it',back',s',ns') ∧ k < l.val.length ∧ Before l (k+1) it' ∧ Tracks bit reason names l.val s') ∨
      ∃ z, y = .done z ∧ ∀ t, z = .Ok (.Object t) → Tracks bit reason names l.val t := by
  unfold walk_sections_loop.body at h
  peel h with r step
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,x,rfl,_,here,at'⟩ := next_ok at_ step
  · peel h with f _f
    peel h with g fin
    obtain ⟨r,_⟩ := g
    peel h with c go
    obtain ⟨m,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · cases same h
      refine .inr ⟨_,rfl,fun t e => ?_⟩
      cases e
      exact seen
    · peel h with r bad
      cases same h
      exact .inr ⟨_,rfl,fun t e => by cases e; exact (residual bad).elim⟩
  · peel h with ahead _a
    peel h with _u _p
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    on_goal 2 =>
      peel h with low _l
      peel h with bits _b
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      · cases same h
        exact .inr ⟨_,rfl,fun _ e => by cases e⟩
    all_goals
      peel h with off _c
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      · peel h with err' _e
        cases same h
        exact .inr ⟨_,rfl,fun _ e => by cases e⟩
      peel h with top _m
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      · peel h with err' _e
        cases same h
        exact .inr ⟨_,rfl,fun _ e => by cases e⟩
      peel h with low' _l
      peel h with bits' _b
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      · peel h with err' _e
        cases same h
        exact .inr ⟨_,rfl,fun _ e => by cases e⟩
      peel h with nm' named
      peel h with r measured
      obtain ⟨r,ns',back'⟩ := r
      peel h with c go
      obtain ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      case inr =>
        peel h with r bad
        cases same h
        exact .inr ⟨_,rfl,fun t e => by cases e; exact (residual bad).elim⟩
      peel h with r noted
      obtain ⟨b,s'⟩ := r
      obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
      · cases same h
        exact .inr ⟨_,rfl,fun _ e => by cases e⟩
      obtain rfl : b = false := by simpa using no
      peel h with inside _in
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      · cases same h
        refine .inl ⟨_,_,_,_,rfl,(List.getElem?_eq_some_iff.mp here).1,at',fun yes => ?_⟩
        exact (note noted named yes).elim seen fun found => ⟨x,List.mem_of_getElem? here,found⟩
      · peel h with err' _e
        cases same h
        exact .inr ⟨_,rfl,fun _ e => by cases e⟩

variable (initial : bit false false = false)
include initial

omit [Calls σ] in
theorem walk_bit {storage} {nm : Str} {headers policy z}
    (h : walk_sections (σ := σ) storage nm headers policy = ok (.Ok (.Object z))) : Tracks bit reason headers.shstrtab headers.sections.val z := by
  unfold walk_sections at h
  peel h with a _a
  peel h with b _b
  peel h with c _c
  peel h with d _d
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
    refine loop_ok (fun a => (∃ k, Before headers.sections k a.1) ∧ Tracks bit reason headers.shstrtab headers.sections.val a.2.2.1)
      (fun a => headers.sections.val.length - a.1.iter.i)
      (fun r => ∀ t, r = .Ok (.Object t) → Tracks bit reason headers.shstrtab headers.sections.val t) ?_ ?_ _ _
      ⟨⟨0,⟨rfl,rfl⟩⟩,fun yes => (Bool.false_ne_true (initial.symm.trans yes)).elim⟩ h z rfl
    · rintro ⟨it,back,s,ns⟩ y ⟨⟨k,at_⟩,seen⟩ run
      obtain ⟨it',back',s',ns',e,lt,at',seen'⟩ | ⟨_,e,_⟩ := step_bit note at_ seen run
      · cases e
        refine ⟨⟨⟨k+1,at'⟩,seen'⟩,?_⟩
        dsimp only at at_ ⊢
        rw [at_.1,at'.1]
        dsimp only
        omega
      · cases e
    · rintro ⟨it,back,s,ns⟩ y ⟨⟨k,at_⟩,seen⟩ run
      obtain ⟨_,_,_,_,e,_⟩ | ⟨_,e,found⟩ := step_bit note at_ seen run
      · cases e
      · cases e
        exact found

omit [Calls σ] in
/-- The same for the whole scan, which may repair the alignments first. -/
theorem scan_bit {storage} {nm : Str} {headers headers' policy z}
    (h : scan_sections (σ := σ) storage nm headers policy = ok (.Ok (.Object z),headers')) :
    Tracks bit reason headers'.shstrtab headers'.sections.val z := by
  unfold scan_sections at h
  peel h with r walk
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · cases v with
    | Object s =>
      peel h with p e
      cases same e
      cases same h
      exact walk_bit note initial walk
    | Lto =>
      peel h with p e
      cases same e
      cases same h
    | Unaligned =>
      peel h with p e
      cases same e
      replace h := (tested h).resolve_right fun ⟨no,_⟩ => no rfl
      obtain ⟨_,h⟩ := h
      peel h with l norm
      peel h with r walk
      cases same h
      exact walk_bit note initial walk
  · peel h with r bad
    cases same h
    exact (residual bad).elim

end

omit [Calls σ] in
/-- The same for the whole scan, which may repair the alignments first. -/
theorem scan_lto {storage} {nm : Str} {headers headers' policy z}
    (h : scan_sections (σ := σ) storage nm headers policy = ok (.Ok (.Object z),headers')) :
    Noted headers'.shstrtab headers'.sections.val z := by
  refine scan_bit (bit := fun lto _ => lto) (reason := Gcc) ?_ ?_ h
  · intro s t i x nm p names noted named yes
    exact (note_lto noted yes).imp id (name_drop named)
  · rfl

end bald_input_parse
