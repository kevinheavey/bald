import FrameIndexed
import LinkReferenceCfi

/-! The records that the reference takes from the inputs are ones that its reader accepts in the output. -/
open LinkObjects LinkObjects.Unwind LinkReference LinkReference.Frames Relr.Elf Relr.Elf.Objects
open FrameImage FrameIndexed
namespace FrameInputs

/-- What the check of an input section says about each of its FDEs. -/
structure Sound (r : Record) : Prop where
  four : 4 ≤ r.instructions.length
  aligned : r.instructions.length%4 = 0
  plain : r.instructions.head? = some 0
  some_ : 0 < r.len
  small : r.len < 2^31

theorem aligned_member {b : ByteArray} {f : FileInfo} {s : Section} {off p : Nat} {ps : List Nat} (h : Frame.Chain b f s off ps)
    (start : off%4 = 0) (mem : p ∈ ps) : ∃ n, n%4 = 0 ∧ Cfi.record b f s n p = true := by
  induction h with
  | done => contradiction
  | @step n pos ps first _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨n,start,first⟩
    · refine ih ?_ tail
      simp only [Cfi.record,Bool.and_eq_true,beq_iff_eq] at first
      exact first.1.1.1.1.1.1.2

theorem from_mapM {α β : Type} {f : α → ResultOf β} : ∀ {l : List α} {ys : List β}, l.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ l, f x = .ok y
  | [], ys, h, y, hy => by simp only [List.mapM_nil,pure,Except.pure,Except.ok.injEq] at h; subst h; simp at hy
  | x :: l, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨z,first,h⟩ := FrameCells.ok_bind h
    obtain ⟨zs,rest,h⟩ := FrameCells.ok_bind h
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x,by simp,first⟩
    · obtain ⟨w,hw,e⟩ := from_mapM rest y hy
      exact ⟨w,by simp [hw],e⟩

theorem need_ok {c : Bool} {m : String} {u : Unit} (h : need c m = .ok u) : c = true := by
  cases c <;> simp_all [need]

theorem read_sound {files : List ByteArray} {p : LinkObjects.Part} {rs : List Record} (ok : Frames.read files p = .ok rs) :
    ∀ r ∈ rs, Sound r := by
  unfold Frames.read at ok
  obtain ⟨_,_,ok⟩ := FrameCells.ok_bind ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i b _
  obtain ⟨f,_,ok⟩ := FrameCells.ok_bind ok
  split at ok
  case h_2 => cases ok
  rename_i s _
  obtain ⟨_,valid,ok⟩ := FrameCells.ok_bind ok
  have valid := need_ok valid
  simp only [Cfi.valid,Bool.and_eq_true] at valid
  intro r hr
  obtain ⟨pos,mem,made⟩ := from_mapM ok r hr
  obtain ⟨n,n4,item⟩ := aligned_member (Frame.chain.mp valid.2) rfl mem
  simp only [Cfi.record,Cfi.codeRange,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Option.any_eq_true] at item
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨size,_⟩,stops⟩,_⟩,_⟩,plain⟩,position⟩,_⟩,sym,row,text,_,⟨⟨⟨_,some_⟩,small⟩,_⟩,_⟩ := item
  split at made
  case h_2 => cases made
  simp only [pure,Except.pure,Except.ok.injEq,position,Nat.add_sub_cancel] at made
  subst made
  have len : ∀ a k, (Relr.Store.read (bytes b) a k).length = k := by intro a k; simp [Relr.Store.read]
  refine ⟨by simp only [len]; omega,by simp only [len]; omega,?_,some_,small⟩
  simp only [Relr.Store.read]
  obtain ⟨k,hk⟩ : ∃ k, Cfi.stop b s n - (n+16) = k+1 := ⟨Cfi.stop b s n - (n+16)-1,by omega⟩
  rw [hk,List.range_succ_eq_map,List.map_cons,List.head?_cons,Nat.add_zero,← byte_number,plain]

/-- Every record that the reference links passed that check. -/
theorem prepared {r : Request} {x : Audit.Input} (ok : Audit.prepare r = .ok x) : ∀ a ∈ x.records, Sound a := by
  suffices raw : ∀ a ∈ x.raw, Sound a from fun a ha => raw a (List.mem_of_mem_filter ha)
  unfold Audit.prepare at ok
  obtain ⟨⟨j,files⟩,_,ok⟩ := FrameCells.ok_bind ok
  dsimp only at ok
  split at ok
  all_goals
    obtain ⟨reserved,_,ok⟩ := FrameCells.ok_bind ok
    obtain ⟨all,read,ok⟩ := FrameCells.ok_bind ok
    simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst ok
    intro a ha
    obtain ⟨rs,hrs,har⟩ := List.mem_flatten.mp ha
    obtain ⟨p,_,done⟩ := from_mapM read rs hrs
    exact read_sound done a har

theorem fdes_regular (l : LinkPlan.Layout) : ∀ (ps : List Piece), (∀ p ∈ ps, ∃ c o r, p = .fde c o (Audit.placed l r) ∧ Sound r ∧
    (Audit.placed l r).span.start < 2^64) → Regular false ps
  | [], _ => rfl
  | p :: ps, h => by
    obtain ⟨c,o,r,rfl,ok,low⟩ := h p List.mem_cons_self
    exact ⟨ok.four,ok.aligned,ok.plain,ok.some_,ok.small,low,fdes_regular l ps fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- **One shared CIE before all FDEs is what the reader accepts.** All CIEs that the reference takes from the inputs have the same
bytes and no relocations, so Bald keeps the first and drops the others. -/
theorem regular (l : LinkPlan.Layout) (ps : List Piece) (some_ : ps ≠ []) (all : ∀ p ∈ ps, ∃ c o r, p = .fde c o (Audit.placed l r) ∧ Sound r ∧
    (Audit.placed l r).span.start < 2^64) : Regular false (.cie Cfi.cie :: ps) := by
  refine ⟨rfl,rfl,?_⟩
  cases ps with
  | nil => exact absurd rfl some_
  | cons p ps =>
    have := fdes_regular l (p :: ps) all
    obtain ⟨c,o,r,rfl,_⟩ := all p List.mem_cons_self
    exact this

#print axioms prepared
#print axioms regular
end FrameInputs
