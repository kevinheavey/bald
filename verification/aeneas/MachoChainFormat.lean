import MachoChainImports

/-! The format of an import table is the narrowest that holds every record. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_macho_chain_encoding bald_macho_chain_encoding.imports
open MachoLink.Tables (fits_cons fits_nil signedFits)
open MachoLink.Tables.Chain (Import importFields ordinal)
namespace MachoChainImports
set_option linter.unusedSimpArgs false

/-- The reference can write `i` in format `k`, with its name at `place`. -/
def Holds (k place : Nat) (i : Import) : Prop := ∃ l, importFields k place i = .ok l

instance : DecidableEq ImportFormat := fun a b => by cases a <;> cases b <;> first
  | exact isTrue rfl
  | exact isFalse nofun

def Compact (row : ImportRow) : Prop :=
  -15 ≤ row.ordinal.val ∧ row.ordinal.val ≤ 240 ∧ row.name_offset.val < 2 ^ 23 ∧
    -2 ^ 31 ≤ row.addend.val ∧ row.addend.val < 2 ^ 31

instance (row : ImportRow) : Decidable (Compact row) := by unfold Compact; infer_instance

/-- The narrowest format for one record. -/
def need (row : ImportRow) : ImportFormat :=
  if Compact row then if row.addend.val = 0 then .Plain else .Addend else .Wide

private theorem eight (o : MachoLink.Origin) : (∃ v, ordinal 8 o = .ok v) ↔ dylib o ≤ 240 := by
  cases o <;> simp only [ordinal,dylib,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq]
  case library =>
    constructor
    · rintro ⟨_,_,h,_⟩; omega
    · intro h; exact ⟨_,(),by omega,rfl⟩
  all_goals exact ⟨fun _ => by decide,fun _ => ⟨_,rfl⟩⟩

private theorem least (o : MachoLink.Origin) : -15 ≤ dylib o := by cases o <;> simp only [dylib] <;> omega

private theorem small {o : MachoLink.Origin} {v : Nat} (h : ordinal 8 o = .ok v) : v < 2 ^ 8 := by
  cases o <;> simp only [ordinal,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq,
    Except.ok.injEq] at h <;> first | (subst h; decide) | (obtain ⟨_,_,rfl⟩ := h; omega)

/-- A format holds a record exactly when it is no narrower than the one that the record needs. -/
theorem holds_iff {row : ImportRow} {i : Import} (same : Says row i) (wide : Holds 3 row.name_offset.val i)
    (f : ImportFormat) : Holds (kind f) row.name_offset.val i ↔ kind (need row) ≤ kind f := by
  obtain ⟨origin,_,addend⟩ := same
  have low := least i.origin
  have eight := eight i.origin
  have one : i.optional.toNat < 2 := by cases i.optional <;> decide
  rw [← origin] at low eight
  cases f with
  | Wide => exact ⟨fun _ => by unfold need; split_ifs <;> decide,fun _ => wide⟩
  | Plain =>
    trans Compact row ∧ row.addend.val = 0
    · simp only [Holds,kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
        decide_eq_true_eq,fits_cons,fits_nil,and_true,← addend]
      constructor
      · rintro ⟨_,o,ho,_,⟨⟨_,_,sn⟩,z⟩,_⟩
        exact ⟨⟨low,eight.mp ⟨o,ho⟩,sn,by omega,by omega⟩,z⟩
      · rintro ⟨⟨_,h,sn,_,_⟩,z⟩
        obtain ⟨o,ho⟩ := eight.mpr h
        exact ⟨_,o,ho,(),⟨⟨small ho,one,sn⟩,z⟩,rfl⟩
    · unfold need; split_ifs <;> simp_all [kind]
  | Addend =>
    trans Compact row
    · simp only [Holds,kind,importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,
        decide_eq_true_eq,fits_cons,fits_nil,and_true,← addend,signedFits]
      constructor
      · rintro ⟨_,o,ho,_,⟨⟨_,_,sn⟩,a,b⟩,_⟩
        exact ⟨low,eight.mp ⟨o,ho⟩,sn,a,b⟩
      · rintro ⟨_,h,sn,a,b⟩
        obtain ⟨o,ho⟩ := eight.mpr h
        exact ⟨_,o,ho,(),⟨⟨small ho,one,sn⟩,a,b⟩,rfl⟩
    · unfold need; split_ifs <;> simp_all [kind]

def wider (f g : ImportFormat) : ImportFormat := if kind f ≤ kind g then g else f

private theorem step (s : Slice ImportRow) (n : Nat) (h : n < s.val.length) (f : ImportFormat) :
    ImportFormat.widen_loop.body ⟨s,n⟩ f = ok (if wider f (need s.val[n]) = .Wide then .done .Wide
      else .cont (⟨s,n+1⟩,wider f (need s.val[n]))) := by
  have a : (1#64 <<< 31 : BitVec 64) = 2147483648#64 := by decide
  have b : (⟨2147483648#64⟩ : Std.I64) = 2147483648#i64 := rfl
  have c : Std.I64.wrapping_neg 2147483648#i64 = (-2147483648)#i64 := rfl
  have d : (-. 2147483648#i64 : Result Std.I64) = ok (-2147483648)#i64 := rfl
  have e : (1#i64 : Std.I64).bv = 1#64 := rfl
  have next : core.slice.iter.IteratorSliceIter.next ⟨s,n⟩ = ok (some s.val[n],⟨s,n+1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next,h]
    rfl
  rw [ImportFormat.widen_loop.body]
  refine (Straight.pass next _).trans ?_
  generalize s.val[n] = row
  have o1 : (row.ordinal < (-15)#i64) ↔ row.ordinal.val < -15 := by scalar_tac
  have o2 : (row.ordinal > 240#i64) ↔ 240 < row.ordinal.val := by scalar_tac
  have o3 : (row.name_offset > 8388607#u32) ↔ 8388607 < row.name_offset.val := by scalar_tac
  have o4 : (row.addend < (-2147483648)#i64) ↔ row.addend.val < -2147483648 := by scalar_tac
  have o5 : (row.addend ≥ 2147483648#i64) ↔ 2147483648 ≤ row.addend.val := by scalar_tac
  have o6 : (row.addend = 0#i64) ↔ row.addend.val = 0 := by scalar_tac
  have shift : (⟨(1#i64 : Std.I64).bv <<< (31#i32 : Std.I32).toNat⟩ : Std.I64) = 2147483648#i64 := rfl
  cases f
  all_goals straight [shift,c,d]
  all_goals simp only [uncurry_apply_pair]
  all_goals try simp only [o1,o2,o3,o4,o5,o6]
  all_goals simp only [need,Compact,wider,kind,Int.reducePow,Int.reduceNeg,Nat.reducePow]
  all_goals split_ifs <;>
    first | rfl | (exfalso; omega) | simp_all

private theorem walk (s : Slice ImportRow) : ∀ (rest : List ImportRow) (n : Nat) (f : ImportFormat), s.val.drop n = rest →
    ImportFormat.widen_loop ⟨s,n⟩ f = ok (rest.foldl (fun f row => wider f (need row)) f)
  | [], n, f, h => by
    have last := List.drop_eq_nil_iff.mp h
    have next : core.slice.iter.IteratorSliceIter.next ⟨s,n⟩ = ok (none,⟨s,n⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr last]
    have body : ImportFormat.widen_loop.body ⟨s,n⟩ f = ok (done f) := by
      rw [ImportFormat.widen_loop.body]; exact Straight.pass next _
    rw [ImportFormat.widen_loop,loop.eq_def]
    simp only [body,bind_ok,List.foldl_nil]
  | row :: rest, n, f, h => by
    have less : n < s.val.length := by
      have := congrArg List.length h
      simp at this; omega
    rw [List.drop_eq_getElem_cons less,List.cons.injEq] at h
    rw [ImportFormat.widen_loop,loop.eq_def]
    simp only [step s n less f,h.1,List.foldl_cons]
    split_ifs with stop
    · rw [stop]
      have stay : ∀ l : List ImportRow, l.foldl (fun f row => wider f (need row)) .Wide = .Wide := by
        intro l; induction l with
        | nil => rfl
        | cons x l ih =>
          have : wider .Wide (need x) = .Wide := by unfold wider need; split_ifs <;> simp_all [kind]
          rw [List.foldl_cons,this,ih]
      simp only [bind_ok,stay]
    · simp only [bind_ok]
      exact walk s rest (n+1) _ h.2

theorem widen_run (f : ImportFormat) (rows : Slice ImportRow) :
    f.widen rows = ok (rows.val.foldl (fun f row => wider f (need row)) f) := by
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter rows = ok ⟨rows,0⟩ := rfl
  rw [ImportFormat.widen,start]
  exact (Straight.pass rfl _).trans (walk rows rows.val 0 f rfl)

private theorem best (rows : List ImportRow) (f : ImportFormat) :
    kind f ≤ kind (rows.foldl (fun f row => wider f (need row)) f) ∧
    (∀ row ∈ rows, kind (need row) ≤ kind (rows.foldl (fun f row => wider f (need row)) f)) ∧
    ∀ g, kind f ≤ kind g → (∀ row ∈ rows, kind (need row) ≤ kind g) →
      kind (rows.foldl (fun f row => wider f (need row)) f) ≤ kind g := by
  induction rows generalizing f with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨a,b,c⟩ := ih (wider f (need row))
    have up : kind f ≤ kind (wider f (need row)) ∧ kind (need row) ≤ kind (wider f (need row)) := by
      unfold wider; split_ifs <;> omega
    simp only [List.foldl_cons,List.mem_cons,forall_eq_or_imp]
    refine ⟨by omega,⟨by omega,b⟩,fun g hf ⟨hr,rest⟩ => c g ?_ rest⟩
    unfold wider; split_ifs <;> assumption

/-- `widen` gives the narrowest format, no narrower than the first one, in
which the reference can write every record. -/
theorem widen (f : ImportFormat) (rows : Slice ImportRow) (named : List Import)
    (same : List.Forall₂ (fun row i => Says row i ∧ Holds 3 row.name_offset.val i) rows.val named) :
    ∃ g, f.widen rows = ok g ∧ kind f ≤ kind g ∧
      List.Forall₂ (fun row i => Holds (kind g) row.name_offset.val i) rows.val named ∧
      ∀ h, kind f ≤ kind h → List.Forall₂ (fun row i => Holds (kind h) row.name_offset.val i) rows.val named →
        kind g ≤ kind h := by
  have each (h : ImportFormat) : List.Forall₂ (fun row i => Holds (kind h) row.name_offset.val i) rows.val named ↔
      ∀ row ∈ rows.val, kind (need row) ≤ kind h := by
    generalize rows.val = l at same
    induction same with
    | nil => simp
    | cons a _ ih => simp only [List.forall₂_cons,List.mem_cons,forall_eq_or_imp,ih,holds_iff a.1 a.2 h]
  obtain ⟨a,b,c⟩ := best rows.val f
  exact ⟨_,widen_run f rows,a,(each _).mpr b,fun h low all => c h low ((each h).mp all)⟩

#print axioms widen

end MachoChainImports
