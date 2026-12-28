import ShardWalk

/-! Forward execution of the two translated range loops. Access
conditions are requested at a file or symbol only after the preceding
iterations. No successful file, shard, report of a particular kind or
returned vector is supplied. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_resolve_walk.bald_input_types (ObjectFile)
namespace LinkReference.Equivalence.DriverClashDispatch
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ω T R : Type} [bald_resolve_walk.Foreign ω]
  (tab : Table (σ := ω) T) (sink : Report (σ := ω) R) (i : Inputs (σ := ω))

abbrev State (T R : Type) := T × Slice Std.U32 × ShardNotes × R

/-- Prefix witnesses use the implementation calls. The step premises
only describe the previous iteration. -/
inductive Files (start : State T R) : Nat → State T R → Prop
  | first : Files start 0 start
  | next {f : Std.Usize} {t s n r out} :
      Files start f.val (t,s,n,r) → f.val < i.files.val.length →
      walk_file tab sink i f t s n r = ok out → Files start (f.val+1) out

inductive Symbols (f : Std.Usize) (file : ObjectFile (σ := ω)) (skip : Bool)
    (lo hi : Std.Usize) (start : State T R) : Nat → State T R → Prop
  | first : Symbols f file skip lo hi start lo.val start
  | next {a : Std.Usize} {t s n r out} :
      Symbols f file skip lo hi start a.val (t,s,n,r) → a.val < hi.val →
      visit tab sink i (f,file) a (maskOf i f.val,skip) t s n r = ok out →
      Symbols f file skip lo hi start (a.val+1) out

/-- Per-symbol reads, updates and the conditional report. In particular
a report need only return if resolve_symbol actually produces a collision.
Neither the collision nor any specific output value is required. -/
def Access (f : Std.Usize) (file : ObjectFile (σ := ω)) (skip : Bool)
    (a : Std.Usize) (t : T) (s : Slice Std.U32) (n : ShardNotes) (r : R) : Prop :=
  (∃ pair, tab.number t f a = ok pair) ∧
  ∀ o t', tab.number t f a = ok (o,t') →
    (∃ pair, tab.global t' f a o.id = ok pair) ∧
    ∀ g back, tab.global t' f a o.id = ok (g,back) →
      (∃ result, resolve_symbol i.files i.policy (f,file) o.symbol (maskOf i f.val) skip
        o.wrapped g o.id s n = ok result) ∧
      ∀ c g' s' n', resolve_symbol i.files i.policy (f,file) o.symbol (maskOf i f.val) skip
        o.wrapped g o.id s n = ok (some c,g',s',n') →
        ∃ r', sink.report r g' f o.symbol c = ok r'

structure Available (start : State T R) : Prop where
  enter : ∀ (f : Std.Usize) t s n r, Files tab sink i start f.val (t,s,n,r) →
    f.val < i.files.val.length → ∃ pair, tab.enter t f = ok pair
  active : ∀ (f : Std.Usize) t s n r, Files tab sink i start f.val (t,s,n,r) →
    f.val < i.files.val.length → ∀ lo hi t', tab.enter t f = ok ((lo,hi),t') → lo ≠ hi →
    f.val < i.discarded.val.length ∧ (∃ skip, tab.excludes t' f = ok skip) ∧
    ∀ file, i.files.val[f.val]? = some file → ∀ skip, tab.excludes t' f = ok skip →
    ∀ (a : Std.Usize) u v m h, Symbols tab sink i f file skip lo hi (t',s,n,r) a.val (u,v,m,h) →
    a.val < hi.val → Access tab sink i f file skip a u v m h

variable {tab sink i} {start : State T R} {f lo hi a : Std.Usize}
  {file : ObjectFile (σ := ω)} {skip : Bool} {t : T} {s : Slice Std.U32} {n : ShardNotes} {r : R}

theorem Access.visit_ok (h : Access tab sink i f file skip a t s n r) :
    ∃ out, visit tab sink i (f,file) a (maskOf i f.val,skip) t s n r = ok out := by
  obtain ⟨⟨⟨o,u⟩,num⟩,more⟩ := h
  obtain ⟨⟨⟨g,back⟩,glob⟩,step⟩ := more _ _ num
  obtain ⟨⟨⟨hit,g',s',n'⟩,ran⟩,push⟩ := step _ _ glob
  cases hit with
  | none => exact ⟨(back g',s',n',r),by simp only [visit,uncurry,num,bind_ok,glob,ran]⟩
  | some c =>
    obtain ⟨r',rep⟩ := push _ _ _ _ ran
    exact ⟨(back g',s',n',r'),by simp only [visit,uncurry,num,bind_ok,glob,ran,rep]⟩

end LinkReference.Equivalence.DriverClashDispatch
