import DynArchiveMir

/-! Archive demand, map sweeps and group passes. Global symbol keys are
byte strings. An input occurrence has its own ordinal, including when
the command names the same archive twice. -/
namespace Relr.Dynamic.Archive

inductive Kind where
  | strongRef | weakRef | strongData | strongCode | weakDef | common
  deriving Repr, DecidableEq

abbrev Bytes := List Nat
abbrev Sym := Bytes × Kind

def act (flags : Nat) : Kind → Nat × Bool
  | .strongRef => Mir.note flags .strong
  | .weakRef => Mir.note flags .weak
  | .common => Mir.note flags .common
  | .weakDef => Mir.define flags true
  | .strongData | .strongCode => Mir.define flags false

def seen (f : Nat) := f.testBit 0
def defined (f : Nat) := f.testBit 1
def weakOnly (f : Nat) := f.testBit 2
def common (f : Nat) := f.testBit 3
def weakDef (f : Nat) := f.testBit 4

/-- GNU grows its undefined list only on new strong demands, promotions
from weak-only references, and previously unseen COMMON. -/
def grows (f : Nat) (k : Kind) : Bool :=
  !defined f && !weakDef f &&
    ((k == .strongRef && (!seen f || weakOnly f)) || (k == .common && !seen f))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem transition (i : Fin 32) (k : Kind) :
    (act i k).1 < 32 ∧ (act i k).2 = grows i k := by
  revert i
  cases k <;> decide

structure Policy where
  lld : Bool
  upgrade : Bool
  deriving Repr, DecidableEq

def provider (p : Policy) (f : Nat) (k : Kind) : Bool :=
  if defined f then false
  else if common f then p.upgrade && (k == .strongData || (k == .strongCode && p.lld))
  else seen f && !weakOnly f && !weakDef f &&
    (k == .strongData || k == .strongCode || k == .common || k == .weakDef)

theorem unreferenced (p : Policy) (k : Kind) :
    provider p 0 k = false ∧ provider p (act 0 .weakRef).1 k = false := by
  exact ⟨rfl,rfl⟩

theorem forced (p : Policy) (k : Kind) : provider p 1 k ↔
    k = .strongData ∨ k = .strongCode ∨ k = .common ∨ k = .weakDef := by
  change (k == .strongData || k == .strongCode || k == .common || k == .weakDef) = true ↔ _
  cases k <;> decide

theorem promotion (p : Policy) (k : Kind) :
    provider p (act (act 0 .weakRef).1 .strongRef).1 k = provider p 1 k ∧
    (act (act 0 .weakRef).1 .strongRef).2 = true ∧
    (act (act 0 .weakRef).1 .common).2 = false := by
  exact ⟨rfl,rfl,rfl⟩

theorem common_upgrade (p : Policy) (k : Kind) :
    provider p (act 0 .common).1 k ↔
      p.upgrade ∧ (k = .strongData ∨ (k = .strongCode ∧ p.lld)) := by
  change (p.upgrade && (k == .strongData || (k == .strongCode && p.lld))) = true ↔ _
  simp

structure File where
  id : Nat
  rank : Nat
  start : Nat
  eager : Bool
  syms : List Sym
  deriving Repr, DecidableEq

structure State where
  flags : Bytes → Nat
  atVisit : Mir.Visit
  sweep : Nat
  last : Nat
  changed : Bool
  commonAt : Bytes → Nat

def initial (roots : List Bytes) : State :=
  ⟨fun k => if roots.contains k then 1 else 0,⟨0,0,0⟩,0,0,false,fun _ => 0⟩

def update (acc : (Bytes → Nat) × Bool) (row : Sym) : (Bytes → Nat) × Bool :=
  let pair := act (acc.1 row.1) row.2
  (fun k => if k == row.1 then pair.1 else acc.1 k, acc.2 || pair.2)

def position (p : Policy) (s : State) (x : File) : Mir.Visit × Nat :=
  if p.lld then Mir.sweep 0 0 x.id s.last s.atVisit s.sweep
  else Mir.sweep x.rank x.start x.id s.last s.atVisit s.sweep

def load (p : Policy) (s : State) (x : File) : State :=
  let (visit,n) := position p s x
  let keep := visit.rank == s.atVisit.rank && visit.pass == s.atVisit.pass && s.changed
  let (flags,changed) := x.syms.foldl update (s.flags,keep)
  let since := fun k => if !common (s.flags k) && common (flags k) then x.id else s.commonAt k
  ⟨flags,visit,n,x.id,changed,since⟩

theorem all_states (s : State) (x : File) (p : Policy)
    (safe : ∀ k, s.flags k < 32) : ∀ k, (load p s x).flags k < 32 := by
  suffices aux : ∀ (xs : List Sym) (acc : (Bytes → Nat) × Bool), (∀ k, acc.1 k < 32) →
      ∀ k, (xs.foldl update acc).1 k < 32 from aux _ _ safe
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons y _ ih =>
    intro acc h
    refine ih _ ?_
    intro k
    simp only [update]
    split
    · exact (transition ⟨_,h _⟩ y.2).1
    · exact h k

theorem unchanged (s : State) (x : File) (p : Policy) (k : Bytes)
    (h : ∀ row ∈ x.syms, row.1 ≠ k) : (load p s x).flags k = s.flags k := by
  suffices aux : ∀ (xs : List Sym) (acc : (Bytes → Nat) × Bool),
      (∀ row ∈ xs, row.1 ≠ k) → (xs.foldl update acc).1 k = acc.1 k from aux _ _ h
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons y ys ih =>
    intro acc no
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp no
    rw [List.foldl_cons,ih _ rest]
    simp [update,Ne.symm ne]

/-- If this was the first demand in a pass, later rows cannot cancel
the need to rescan that group. -/
theorem monotone_change (xs : List Sym) (f : Bytes → Nat) :
    (xs.foldl update (f,true)).2 = true := by
  induction xs generalizing f with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons]
    simp only [update,Bool.true_or]
    apply ih

def openAt (p : Policy) (s : State) (x : File) : Bool :=
  let v := (position p s x).1
  let cls := Mir.classOf p.lld x.rank s.atVisit.rank x.id s.last x.start s.atVisit.start
  cls != 3 && (p.lld || v.rank != s.atVisit.rank || v.pass == s.atVisit.pass ||
    Mir.allows v.pass s.changed)

theorem passed (s : State) (x : File) (upgrade : Bool) (h : x.rank < s.atVisit.rank) :
    openAt ⟨false,upgrade⟩ s x = false := by
  simp [openAt,Mir.classOf,Nat.ne_of_lt h,Nat.not_lt_of_ge (Nat.le_of_lt h)]

theorem group_rescan (s : State) (x : File) (upgrade : Bool)
    (r : x.rank = s.atVisit.rank) (a : x.start < s.atVisit.start) :
    openAt ⟨false,upgrade⟩ s x = s.changed ∧
    position ⟨false,upgrade⟩ s x = (⟨x.rank,s.atVisit.pass+1,x.start⟩,0) := by
  have ne : (Mir.Visit.mk s.atVisit.rank (s.atVisit.pass+1) x.start == s.atVisit) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    have h := congrArg Mir.Visit.pass (eq_of_beq eq)
    simp at h
  simp [openAt,position,Mir.classOf,Mir.sweep,Mir.visit,Mir.allows,r,a,ne]
  split <;> simp [Nat.ne_of_lt a]

theorem same_archive (s : State) (x : File) (upgrade : Bool)
    (r : x.rank = s.atVisit.rank) (a : x.start = s.atVisit.start) :
    openAt ⟨false,upgrade⟩ s x = true ∧
    position ⟨false,upgrade⟩ s x = (s.atVisit,s.sweep + (if x.id < s.last then 1 else 0)) := by
  simp [openAt,position,Mir.classOf,Mir.sweep,Mir.visit,r,a]

theorem lld_backward (s : State) (x : File) (upgrade : Bool) :
    openAt ⟨true,upgrade⟩ s x = true := by simp [openAt,Mir.classOf]

theorem serial (up upgrades prior isCommon settled member live lld admits : Bool) :
    Mir.commit up upgrades prior isCommon settled member live lld admits ↔
    member ∧ ¬live ∧ (lld ∨ admits) ∧
      (if up then upgrades ∧ ¬prior ∧ isCommon else ¬settled) := by
  cases up <;> cases upgrades <;> cases prior <;> simp [Mir.commit,and_assoc,and_left_comm,and_comm]

/-- Discharge the queue gate when visiting a non-live member. A late LLD
COMMON may only upgrade to an occurrence at or after its declaration. -/
def offers (p : Policy) (s : State) (x : File) (row : Sym) :=
  let f := s.flags row.1
  let data := row.2 == .strongData || (row.2 == .strongCode && p.lld)
  let source := if common f then data && (!p.lld || s.commonAt row.1 ≤ x.id)
                else row.2 == .strongData || row.2 == .strongCode || row.2 == .common || row.2 == .weakDef
  let settled := defined f || !seen f || weakOnly f || weakDef f
  Mir.commit (common f) p.upgrade (defined f) (common f) settled source false p.lld true

theorem offer (p : Policy) (s : State) (x : File) (row : Sym) :
    offers p s x row ↔ provider p (s.flags row.1) row.2 ∧
      (p.lld → common (s.flags row.1) → s.commonAt row.1 ≤ x.id) := by
  simp only [offers,serial]
  cases h : common (s.flags row.1) <;> cases e : defined (s.flags row.1) <;>
    cases l : p.lld <;> simp [provider,e,h,l,and_assoc,and_left_comm,and_comm]

def trigger (p : Policy) (s : State) (x : File) : Bool :=
  x.eager || x.syms.any (offers p s x)

def eligible (p : Policy) (s : State) (x : File) : Bool := openAt p s x && trigger p s x

theorem cause (p : Policy) (s : State) (x : File) : eligible p s x ↔
    openAt p s x ∧ (x.eager ∨ ∃ row ∈ x.syms, offers p s x row) := by
  simp [eligible,trigger,List.any_eq_true]

/-- Compare as (group rank, group pass, archive position, map sweep, member)
on the production u32 domain. Nat keeps the ordering total on arbitrary inputs. -/
def key (p : Policy) (s : State) (x : File) :=
  let pos := position p s x
  let v := pos.1
  (((v.rank * 2^32 + v.pass) * 2^32 + v.start) * 2^32 + pos.2) * 2^32 + x.id

def best (p : Policy) (s : State) : List File → Option File
  | [] => none
  | x::xs =>
    let later := best p s xs
    if !eligible p s x then later else
    match later with
    | some y => if key p s x ≤ key p s y then some x else some y
    | none => some x

def Winner (p : Policy) (s : State) (xs : List File) (x : File) : Prop :=
  x ∈ xs ∧ eligible p s x ∧ ∀ y ∈ xs, eligible p s y → key p s x ≤ key p s y

theorem exhausted (p : Policy) (s : State) (xs : List File) :
    best p s xs = none ↔ ∀ x ∈ xs, ¬eligible p s x := by
  induction xs with
  | nil => simp [best]
  | cons a xs ih =>
    cases e : eligible p s a
    · simp [best,e,ih]
    · cases h : best p s xs with
      | none => simp [best,e,h]
      | some y => simp [best,e,h]; split <;> simp

theorem priority (p : Policy) (s : State) (xs : List File) (x : File)
    (h : best p s xs = some x) : Winner p s xs x := by
  induction xs generalizing x with
  | nil => contradiction
  | cons a xs ih =>
    cases e : eligible p s a
    · simp only [best,e,Bool.not_false,ite_true] at h
      obtain ⟨hm,he,hl⟩ := ih x h
      refine ⟨by simp [hm],he,?_⟩
      simpa [e] using hl
    · cases k : best p s xs with
      | none =>
        simp [best,e,k] at h
        subst x
        exact ⟨by simp,e,by
          intro y hy ey
          rcases List.mem_cons.mp hy with rfl | f
          · exact Nat.le_refl _
          · exact False.elim ((exhausted p s xs).mp k y f ey)⟩
      | some z =>
        obtain ⟨hm,he,hl⟩ := ih z k
        simp only [best,e,Bool.not_true,Bool.false_eq_true,ite_false,k] at h
        split at h
        · rename_i smaller
          cases h
          exact ⟨by simp,e,by
            intro y hy ey
            rcases List.mem_cons.mp hy with rfl | f
            · exact Nat.le_refl _
            · exact Nat.le_trans smaller (hl y f ey)⟩
        · rename_i larger
          cases h
          exact ⟨by simp [hm],he,by
            intro y hy ey
            rcases List.mem_cons.mp hy with rfl | f
            · exact Nat.le_of_not_le larger
            · exact hl y f ey⟩

/-- The rank/sweep encoding never ties for distinct occurrence numbers. -/
theorem tie {p : Policy} {s : State} {x y : File}
    (a : x.id < 2^32) (b : y.id < 2^32)
    (eq : key p s x = key p s y) : x.id = y.id := by
  have h := congrArg (fun n => n % 2^32) eq
  simpa [key,Nat.add_mod,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using h

def Ordered (xs : List File) : Prop :=
  (∀ x ∈ xs, x.id < 2^32) ∧ (∀ x ∈ xs, ∀ y ∈ xs, x.id = y.id → x = y)

theorem first {p : Policy} {s : State} {xs : List File} {x : File}
    (ord : Ordered xs) : best p s xs = some x ↔ Winner p s xs x := by
  refine ⟨priority p s xs x,?_⟩
  rintro ⟨xm,xe,xleast⟩
  cases eq : best p s xs with
  | none => exact False.elim ((exhausted p s xs).mp eq x xm xe)
  | some y =>
    obtain ⟨ym,ye,yleast⟩ := priority _ _ _ _ eq
    have e := tie (ord.1 y ym) (ord.1 x xm) (Nat.le_antisymm (yleast x xm xe) (xleast y ym ye))
    rw [ord.2 y ym x xm e]

/-- A pull trace is a partition of the original occurrences. Every step
has a current demand or an eager input and wins the scan order. -/
inductive Trace (p : Policy) : State → List File → List File → List File → State → Prop where
  | done {s xs} : (∀ x ∈ xs, ¬eligible p s x) → Trace p s xs [] xs s
  | pull {s xs x live rest final} : Winner p s xs x →
    Trace p (load p s x) (xs.erase x) live rest final →
    Trace p s xs (x::live) rest final

structure Result where
  chosen : List File
  rest : List File
  state : State

def run (p : Policy) : Nat → State → List File → Result
  | 0,s,xs => ⟨[],xs,s⟩
  | n+1,s,xs =>
    match best p s xs with
    | none => ⟨[],xs,s⟩
    | some x =>
      let r := run p n (load p s x) (xs.erase x)
      ⟨x::r.chosen,r.rest,r.state⟩

theorem sound (p : Policy) (n : Nat) (s : State) (xs : List File) (size : xs.length ≤ n) :
    let r := run p n s xs
    Trace p s xs r.chosen r.rest r.state := by
  induction n generalizing s xs with
  | zero =>
    have nil : xs = [] := by simpa using size
    subst xs
    exact .done (by simp)
  | succ n ih =>
    cases eq : best p s xs with
    | none =>
      simp only [run,eq]
      exact .done ((exhausted _ _ _).mp eq)
    | some x =>
      simp only [run,eq]
      have w := priority _ _ _ _ eq
      exact .pull w (ih _ _ (by rw [List.length_erase_of_mem w.1]; omega))

theorem unique {p : Policy} {s last : State} {xs chosen rest : List File}
    (tr : Trace p s xs chosen rest last) (ord : Ordered xs) :
    run p xs.length s xs = ⟨chosen,rest,last⟩ := by
  induction tr with
  | @done s ys stop =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.length_cons,run,(exhausted _ _ _).mpr stop]
  | @pull s ys x live rest final step _ ih =>
    have next : Ordered (ys.erase x) :=
      ⟨fun y h => ord.1 y (List.mem_of_mem_erase h),fun y h z k =>
        ord.2 y (List.mem_of_mem_erase h) z (List.mem_of_mem_erase k)⟩
    have eq := (first ord).mpr step
    have ind := ih next
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.length_erase_of_mem step.1,List.length_cons,Nat.add_sub_cancel] at ind
      simp only [List.length_cons,run,eq,ind]

theorem exact_trace (p : Policy) (s : State) (xs : List File) (r : Result) (ord : Ordered xs) :
    run p xs.length s xs = r ↔ Trace p s xs r.chosen r.rest r.state := by
  constructor
  · rintro rfl; exact sound _ _ _ _ (Nat.le_refl _)
  · intro tr; exact unique tr ord

theorem partition {p : Policy} {s last : State} {xs chosen rest : List File}
    (tr : Trace p s xs chosen rest last) :
    xs.Perm (chosen ++ rest) ∧ ∀ x ∈ rest, ¬eligible p last x := by
  induction tr with
  | done no => exact ⟨List.Perm.refl _,no⟩
  | pull w _ ih => exact ⟨(List.perm_cons_erase w.1).trans (ih.1.cons _),ih.2⟩

theorem no_repeat {p : Policy} {s last : State} {xs chosen rest : List File}
    (tr : Trace p s xs chosen rest last) (ids : (xs.map File.id).Nodup) :
    ((chosen ++ rest).map File.id).Nodup :=
  ((partition tr).1.map File.id).nodup_iff.mp ids

theorem stable {p : Policy} {s last : State} {xs chosen rest : List File}
    (tr : Trace p s xs chosen rest last) (safe : ∀ k, s.flags k < 32) :
    ∀ k, last.flags k < 32 := by
  induction tr with
  | done => exact safe
  | pull _ _ ih => exact ih (all_states _ _ _ safe)

theorem lld_closed {upgrade : Bool} {s last : State} {xs chosen rest : List File}
    (tr : Trace ⟨true,upgrade⟩ s xs chosen rest last) (x : File) (mem : x ∈ rest) :
    ¬x.eager ∧ ∀ row ∈ x.syms, ¬offers ⟨true,upgrade⟩ last x row := by
  have h := (partition tr).2 x mem
  simpa [cause,lld_backward] using h

end Relr.Dynamic.Archive
