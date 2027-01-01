import ReaderFlagsNote

/-! Track exactly bits 8 and 9 through changes to the other features. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_input_parse.ReaderFlags
open bald_section_class.features bald_input_parse_tables
open SystemLink.ReaderFlags
set_option maxHeartbeats 225000

def pack (r : Option Bool) := (r.isSome,r.getD false)

private theorem joined (x y : Std.U16) :
    bits (x ||| y) = ((bits x).1 || (bits y).1,(bits x).2 || (bits y).2) := by
  simp [bits]

private theorem keep (x y : Std.U16) (h : bits y = (false,false)) : bits (x ||| y) = bits x := by
  rw [joined,h]; simp

private theorem shifted (n : Std.I32) (ok_ : 0 ≤ n.val ∧ n.toNat < 16)
    (far : 9 < n.toNat) {x y : Std.U16}
    (h : x <<< n = ok y) : bits y = (false,false) := by
  rw [Straight.shl _ _ ok_] at h
  cases same h
  simp [bits,show 8 < n.toNat by omega,far]

private theorem wrapped (n : Std.I32) (ok_ : 0 ≤ n.val ∧ n.toNat < 16)
    (far : 9 < n.toNat) {x y : Std.U16}
    (h : lift (Std.U16.wrapping_shl x (IScalar.hcast .U32 n)) = ok y) : bits y = (false,false) := by
  rw [Straight.shlU16 _ _ ok_] at h
  exact shifted n ok_ far (x := x) (by rw [Straight.shl _ _ ok_]; exact h)

macro "high_bit " n:term " via " h:ident : tactic =>
  `(tactic| first | exact shifted $n (by decide) (by decide) $h | exact wrapped $n (by decide) (by decide) $h)

theorem ordered {x y b} (h : SectionFeatures.note_ordered_relocations x b = ok y) : bits y = bits x := by
  unfold SectionFeatures.note_ordered_relocations at h
  peel h with _v _a
  peel h with u shift
  simp only [lift,Aeneas.Std.bind_ok,Result.ok.injEq] at h
  subst y
  refine keep x u ?_
  high_bit 12#i32 via shift

theorem large {x y b} (h : SectionFeatures.with_large_common x b = ok y) : bits y = bits x := by
  unfold SectionFeatures.with_large_common at h
  peel h with _v _a
  peel h with u shift
  simp only [lift,Aeneas.Std.bind_ok,Result.ok.injEq] at h
  subst y
  refine keep x u ?_
  high_bit 13#i32 via shift

macro "shift_value " h:ident : tactic =>
  `(tactic| first | rw [Straight.shl _ _ (by decide)] at $h:ident | rw [Straight.shlU16 _ _ (by decide)] at $h:ident)

theorem finished {x y n} (h : SectionFeatures.finish_names x n = ok y) : bits y = bits x := by
  unfold SectionFeatures.finish_names at h
  peel h with facts value
  cases same value
  peel h with _v _a
  peel h with z first
  have first : bits z = bits x := by
    split at first
    · rw [show LIBC_ATEXIT = ok 2048#u16 by unfold LIBC_ATEXIT; rfl] at first
      simp only [Aeneas.Std.bind_ok,lift,Result.ok.injEq] at first
      subst z
      exact keep x 2048#u16 rfl
    · cases same first; rfl
  peel h with f fact
  have small : f.val < 16 := by
    split at fact <;> cases same fact
    · unfold HAS_ROOT_NAME; decide
    · rw [UScalar.val_and]; exact Nat.lt_succ_of_le (Nat.and_le_right)
  peel h with mask m
  cases same m
  peel h with lo l
  cases same l
  peel h with hi u
  cases same u
  peel h with add shift
  simp only [Aeneas.Std.bind_ok,lift,Result.ok.injEq] at h
  subst y
  rw [keep,← first]
  · change ((z.bv &&& ~~~(240#16)).getLsbD 8,(z.bv &&& ~~~(240#16)).getLsbD 9) = _
    simp [bits]
  · let k := core.convert.num.FromU16U8.from f
    have narrow : k.val < 16 := by simpa [k] using small
    have value : add.bv = k.bv <<< 4 := by
      shift_value shift
      cases same shift
      rfl
    have bound : add.bv.toNat < 256 := by
      rw [value,BitVec.toNat_shiftLeft]
      change (k.val <<< 4) % 65536 < 256
      rw [Nat.shiftLeft_eq]; omega
    exact Prod.ext (Nat.testBit_lt_two_pow (x := add.bv.toNat) (i := 8) bound)
      (Nat.testBit_lt_two_pow (x := add.bv.toNat) (i := 9) (by omega))

private theorem gnu_feature {x y a s w} (h : SectionFeatures.with_gnu_names x a s w = ok y) : bits y = bits x := by
  unfold SectionFeatures.with_gnu_names at h
  peel h with b _b
  unfold GNU at h
  peel h with a val
  cases same val
  peel h with c mode
  cases same mode
  peel h with u mul
  simp only [Aeneas.Std.bind_ok,lift,Result.ok.injEq] at h
  subst y
  refine keep x u ?_
  cases b
  · have e : u = 0#u16 := (same mul).symm
    rw [e]; rfl
  · have e : u = 1#u16 := (same mul).symm
    rw [e]; rfl

private theorem gnu {s t : SectionScan} {x nm p}
    (h : SectionScan.note_gnu s x nm p = ok (false,t)) : bits t.section_features = bits s.section_features := by
  unfold SectionScan.note_gnu at h
  repeat' first
    | (cases same h; first | done | exact gnu_feature (by assumption))
    | (replace h := ParseRun.bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    | split at h

private theorem profile {x y} (h : SectionFeatures.note_cg_profile x = ok y) : bits y = bits x := by
  unfold SectionFeatures.note_cg_profile at h
  rw [show CG_PROFILE = ok 1024#u16 by unfold CG_PROFILE; rfl] at h
  simp only [Aeneas.Std.bind_ok,lift,Result.ok.injEq] at h
  subst y
  exact keep x 1024#u16 rfl

private theorem kind {s t : SectionScan} {i x nm}
    (h : SectionScan.note_kind s i x nm = ok t) : bits t.section_features = bits s.section_features := by
  unfold SectionScan.note_kind at h
  repeat' first
    | (cases same h; first | rfl | exact profile (by assumption))
    | (replace h := ParseRun.bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    | split at h
    | dsimp only at h

theorem observed {x y a s r} (before : bits x = pack r)
    (h : SectionFeatures.observe x a s = ok y) : bits y = pack (observe r (entry a s)) := by
  unfold SectionFeatures.observe at h
  peel h with u modes
  have base : bits (x ||| u) = pack (observe r (entry a s)) := by
    rw [joined,excluded modes,before,request,observe]
    split <;> cases r <;> simp [pack]
  peel h with v val
  cases same val
  peel h with _v _a
  peel h with _v _b
  peel h with high shift
  peel h with mid join
  cases same join
  have mid := (keep (x ||| u) high (by high_bit 15#i32 via shift)).trans base
  peel h with _v _s
  peel h with _v _b
  peel h with w split_
  have w_ : bits w = pack (observe r (entry a s)) := by
    split at split_ <;> simp only [lift,Aeneas.Std.bind_ok,Result.ok.injEq] at split_ <;> subst w
    · unfold SPLIT_STACK; exact (keep ((x ||| u) ||| high) 4#u16 rfl).trans mid
    · exact mid
  peel h with _v _s
  peel h with _v _b
  split at h <;> simp only [lift,Aeneas.Std.bind_ok,Result.ok.injEq] at h <;> subst y
  · unfold LINKONCE; exact (keep w 8#u16 rfl).trans w_
  · exact w_

theorem noted {s t : SectionScan} {i x nm p r} (before : bits s.section_features = pack r)
    (h : SectionScan.note s i x nm p = ok (false,t)) :
    bits t.section_features = pack (observe r (entry x nm)) := by
  obtain ⟨ordinary,_,k⟩ | h := note_path h
  · rw [kind k,before,observe,ordinary_name ordinary]
    rfl
  unfold SectionScan.note_special at h
  peel h with a obs
  have initial := observed before obs
  iterate 3 peel h with _v _a
  split at h
  · peel h with v run
    obtain ⟨b,g⟩ := v
    obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
    · cases same h
    obtain rfl : b = false := by simpa using no
    iterate 3 peel h with _v _a
    peel h with out k
    cases same h
    exact (kind k).trans ((gnu run).trans initial)
  · iterate 3 peel h with _v _a
    peel h with out k
    cases same h
    exact (kind k).trans initial

end bald_input_parse.ReaderFlags
