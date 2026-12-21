import DynResolve

/-!
A site identifies one resolved reference within one DSO. Two references
to the same name need not denote the same address. In particular they
can request different versions. Use site keys in the byte writer rather
than coalescing names before lookup.
-/
namespace Relr.Dynamic

open Elf Store

inductive Expr where
  | relr (a : Nat)
  | relative (a : Nat)
  | absolute (ref : Symbol) (a : Nat)
  | glob (ref : Symbol)
  | jump (ref : Symbol)
  deriving DecidableEq, Repr

structure Request where
  site : Nat
  expr : Expr
  deriving DecidableEq, Repr

def Expr.ref : Expr → Option Symbol
  | .relr _ | .relative _ => none
  | .absolute s _ | .glob s | .jump s => some s

def Request.lower (r : Request) : Op :=
  ⟨r.site, match r.expr with
    | .relr a => .relr a
    | .relative a => .relative a
    | .absolute _ a => .absolute [r.site] a
    | .glob _ => .glob [r.site]
    | .jump _ => .jump [r.site]⟩

def bindings (symbols : List Symbol) (rs : List Request) (dw : Bool := false) : Scope :=
  rs.filterMap fun r =>
    (r.expr.ref.bind (resolveWith dw symbols)).map fun v => ([r.site],v)

def planned (rs : List Request) :=
  (rs.map Request.lower).mergeSort (fun x y => decide (x.site ≤ y.site))

def applies (symbols : List Symbol) (m : File) (rs : List Request) (dw : Bool := false) : Bool :=
  check (bindings symbols rs dw) m (planned rs) (rs.map Request.lower)

/-- A resolved symbol can only have come from the row at this site.
The site uniqueness proof also excludes a failed lookup borrowing another
row's result. -/
private theorem entry (dw : Bool) {symbols : List Symbol} {rs : List Request}
    (unique : (rs.map Request.site).Nodup) {r : Request} (hr : r ∈ rs) :
    (bindings symbols rs dw).lookup [r.site] = r.expr.ref.bind (resolveWith dw symbols) := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp unique
    have notIn : (bindings symbols xs dw).lookup [x.site] = none := by
      cases h : (bindings symbols xs dw).lookup [x.site] with
      | none => rfl
      | some v =>
        obtain ⟨pre,post,eq,_⟩ := (winner _ _ _).mp h
        have mem : ([x.site],v) ∈ bindings symbols xs dw := by rw [eq]; simp
        obtain ⟨z,hz,found⟩ := List.mem_filterMap.mp mem
        cases e : z.expr.ref.bind (resolveWith dw symbols) with
        | none => simp [e] at found
        | some w =>
          simp [e] at found
          exact False.elim (miss (List.mem_map.mpr ⟨z,hz,found.1⟩))
    rcases List.mem_cons.mp hr with rfl | inside
    · unfold bindings at *
      cases e : r.expr.ref.bind (resolveWith dw symbols) with
      | none =>
        simp only [List.filterMap_cons, e, Option.map_none]
        exact notIn
      | some v => simp only [List.filterMap_cons, e, Option.map_some, List.lookup, BEq.rfl]
    · have ne : ([r.site] == [x.site]) = false := beq_eq_false_iff_ne.mpr (by
        intro eq
        exact miss (List.mem_map.mpr ⟨r,inside,(List.cons.inj eq).1⟩))
      have recEq := ih tail inside
      unfold bindings at *
      cases e : x.expr.ref.bind (resolveWith dw symbols) <;>
        simp only [List.filterMap_cons, e, Option.map_none, Option.map_some, List.lookup, ne] <;>
        exact recEq

def Value (symbols : List Symbol) (bias : Nat) (e : Expr) (word : Nat) (dw : Bool := false) : Prop :=
  match e with
  | .relr a | .relative a => word = (bias+a) % 2^64
  | .absolute s a => ∃ v, ResolvedWith dw symbols s v ∧ word = (v+a) % 2^64
  | .glob s | .jump s => ∃ v, ResolvedWith dw symbols s v ∧ word = v % 2^64

def relocate (symbols : List Symbol) (m : File) (rs : List Request) (bias : Nat)
    (schedule : List Op) (dw : Bool := false) : File :=
  schedule.foldl (step (bindings symbols rs dw) bias) m

/-- In compiled code a partially applied step can recalculate its
write for every byte read from the resulting file. With consecutive
RELR rows that recursively rereads every preceding implicit addend.
Construct the write before returning the new memory function. -/
structure RelocatedFile where
  mem : File

def RelocatedFile.apply (scope : Scope) (bias : Nat) (st : RelocatedFile) (op : Op) : RelocatedFile :=
  let v := compute scope bias st.mem op
  let w := FileHistory.word 8 false op.site v
  ⟨applyWrite st.mem w⟩

def prepareWrites (symbols : List Symbol) (m : File) (rs : List Request) (bias : Nat)
    (schedule : List Op) (dw : Bool) : RelocatedFile :=
  schedule.foldl (RelocatedFile.apply (bindings symbols rs dw) bias) ⟨m⟩

theorem prepareWrites_eq (symbols : List Symbol) (m : File) (rs : List Request) (bias : Nat)
    (schedule : List Op) (dw : Bool) :
    (prepareWrites symbols m rs bias schedule dw).mem = relocate symbols m rs bias schedule dw := by
  unfold prepareWrites relocate
  induction schedule generalizing m with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons,List.foldl_cons]
    exact ih (step (bindings symbols rs dw) bias m op)

def relocatedBytes (symbols : List Symbol) (m : File) (rs : List Request) (bias : Nat)
    (schedule : List Op) (dw : Bool) :=
  (prepareWrites symbols m rs bias schedule dw).mem

@[csimp] theorem relocate_compiled : @relocate = @relocatedBytes := by
  funext symbols m rs bias schedule dw
  exact (prepareWrites_eq symbols m rs bias schedule dw).symm

theorem apply_sound {dw : Bool} {symbols : List Symbol} {m : File} {rs : List Request}
    (ok : applies symbols m rs dw) (bias : Nat) {schedule : List Op}
    (pm : schedule.Perm (rs.map Request.lower)) :
    (∀ r ∈ rs, (schedule.map Op.site).count r.site = 1 ∧
      Value symbols bias r.expr (peek 8 (relocate symbols m rs bias schedule dw) r.site) dw) ∧
    (∀ p, (∀ r ∈ rs, p < r.site ∨ r.site + 8 ≤ p) →
      relocate symbols m rs bias schedule dw p = m p) := by
  have sorted : (planned rs).Perm (rs.map Request.lower) := List.mergeSort_perm _ _
  have unique : (rs.map Request.site).Nodup := by
    have nodup := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).2
    have h := (sorted.map Op.site).nodup_iff.mp (of_decide_eq_true nodup)
    simpa [List.map_map, Function.comp_def, Request.lower] using h
  obtain ⟨values,frame⟩ := sound ok pm bias
  constructor
  · intro r hr
    have mem := sorted.mem_iff.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
    obtain ⟨count,value⟩ := values r.lower mem
    refine ⟨count,?_⟩
    have key := entry dw (symbols := symbols) unique hr
    cases h : r.expr <;>
      simp only [Correct, Request.lower, h, Value, Expr.ref, Option.bind_some, ← winner,
        key, ← resolveWith_iff, relocate] at key value ⊢ <;> exact value
  · intro p hp
    apply frame
    intro op ho
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (sorted.mem_iff.mp ho)
    exact hp r hr

end Relr.Dynamic
