import ReaderFlagsBits

/-! The actual section walk, including a second pass after alignment repair. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse.ReaderFlags
open bald_elf_abi (Shdr)
open bald_input_parse_tables
open SystemLink.ReaderFlags
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem name_tail {names nm : Slice Std.U8} {off} (h : name_at names off = ok nm) :
    nm.val = names.val.drop off.val := by
  unfold name_at at h
  peel h with i cast
  cases same cast
  peel h with o get
  peel h with s empty
  cases same empty
  have found := same h
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at get
  split at get
  · cases same get
    rw [← found]
    simp [core.option.Option.unwrap_or]
  · rename_i past
    cases same get
    rw [← found,List.drop_eq_nil_of_le (by have := widened off; scalar_tac)]
    rfl

def SeenBits (names : Slice Std.U8) (l : List Shdr) (s : SectionScan) : Prop :=
  bits s.section_features = pack ((l.map (project names)).foldl observe none)

theorem step {nm : Str} {d : Slice Std.U8} {e l names policy it back s ns y} {k}
    (gnu : policy.lld = false) (at_ : Before l k it) (seen : SeenBits names (l.val.take k) s)
    (h : walk_sections_loop.body nm d e l names policy it back s ns = ok y) :
    (∃ it' back' s' ns', y = .cont (it',back',s',ns') ∧ k < l.val.length ∧ Before l (k+1) it' ∧ SeenBits names (l.val.take (k+1)) s') ∨
      ∃ z, y = .done z ∧ ∀ t, z = .Ok (.Object t) → SeenBits names l.val t := by
  unfold walk_sections_loop.body at h
  peel h with r step
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,done⟩ | ⟨i,x,rfl,_,here,at'⟩ := next_ok at_ step
  · peel h with f _f
    peel h with g fin
    obtain ⟨r,_⟩ := g
    peel h with c go
    obtain ⟨m,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · cases same h
      refine .inr ⟨_,rfl,fun t e => ?_⟩
      cases e
      rw [List.take_of_length_le done] at seen
      exact (finished _f).trans seen
    · peel h with r bad
      cases same h
      exact .inr ⟨_,rfl,fun t e => by cases e; exact (residual bad).elim⟩
  · peel h with ahead _a
    peel h with _u _p
    replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,h⟩ := h
    peel h with low _l
    peel h with bits _b
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · cases same h
      exact .inr ⟨_,rfl,fun _ e => by cases e⟩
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
      refine .inl ⟨_,_,_,_,rfl,(List.getElem?_eq_some_iff.mp here).1,at',?_⟩
      have eq := ReaderFlags.noted seen noted
      rw [SeenBits,List.take_add_one,here,List.map_append,List.foldl_append]
      simpa only [Option.toList_some,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,project,
        entry,name_tail named] using eq
    · peel h with err' _e
      cases same h
      exact .inr ⟨_,rfl,fun _ e => by cases e⟩

omit [Calls σ] in
theorem walk {storage} {nm : Str} {headers policy z} (gnu : policy.lld = false)
    (h : walk_sections (σ := σ) storage nm headers policy = ok (.Ok (.Object z))) : SeenBits headers.shstrtab headers.sections.val z := by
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
    refine loop_ok (fun a => ∃ k, Before headers.sections k a.1 ∧ SeenBits headers.shstrtab (headers.sections.val.take k) a.2.2.1)
      (fun a => headers.sections.val.length - a.1.iter.i)
      (fun r => ∀ t, r = .Ok (.Object t) → SeenBits headers.shstrtab headers.sections.val t) ?_ ?_ _ _
      ⟨0,⟨rfl,rfl⟩,by cases same _a; rw [List.take_zero,SeenBits]; change bits core.default.DefaultU16.default = pack none; rfl⟩ h z rfl
    · rintro ⟨it,back,s,ns⟩ y ⟨k,at_,seen⟩ run
      obtain ⟨it',back',s',ns',e,lt,at',seen'⟩ | ⟨_,e,_⟩ := step gnu at_ seen run
      · cases e
        refine ⟨⟨k+1,at',seen'⟩,?_⟩
        dsimp only at at_ ⊢
        rw [at_.1,at'.1]
        dsimp only
        omega
      · cases e
    · rintro ⟨it,back,s,ns⟩ y ⟨k,at_,seen⟩ run
      obtain ⟨_,_,_,_,e,_⟩ | ⟨_,e,found⟩ := step gnu at_ seen run
      · cases e
      · cases e
        exact found

omit [Calls σ] in
/-- The same for the whole scan, which may repair the alignments first. -/
theorem scanned {storage} {nm : Str} {headers headers' policy z} (gnu : policy.lld = false)
    (h : scan_sections (σ := σ) storage nm headers policy = ok (.Ok (.Object z),headers')) :
    headers'.ehdr = headers.ehdr ∧ SeenBits headers.shstrtab headers.sections.val z := by
  unfold scan_sections at h
  peel h with r walk
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · cases v with
    | Object s =>
      peel h with p e
      cases same e
      cases same h
      exact ⟨rfl,ReaderFlags.walk gnu walk⟩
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
      have seen := ReaderFlags.walk gnu walk
      refine ⟨rfl,?_⟩
      have eq : headers.sections.val.map (project headers.shstrtab) = l.val.map (project headers.shstrtab) := by
        have rel := repaired_ok norm
        generalize headers.sections.val = xs at rel ⊢
        generalize l.val = ys at rel ⊢
        induction rel with
        | nil => rfl
        | cons rep _ ih =>
          unfold Repaired at rep
          subst rep
          rw [List.map_cons,List.map_cons,ih]
          rfl
      rw [SeenBits,eq]
      exact seen
  · peel h with r bad
    cases same h
    exact (residual bad).elim


end bald_input_parse.ReaderFlags
