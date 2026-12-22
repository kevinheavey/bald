import LinkReferenceDynamicProgramInputs
import LinkReferenceDynamicCompareUnwind

/-! Joint publication for ordinary code and data. Each layout checks
all its public rows and input uses against the same job. Relocation
order, slot coalescing and the placement of providers are independent. -/
namespace LinkReference.Dynamic.Publication.Program
open Relr.Dynamic Relr.Elf Compare

def sealedSlot (j : Job) : Expr → Bool
  | .glob _ => true
  | .jump _ => j.now
  | _ => false

def Protection (j : Job) (o : Dso) (a n : Nat) :=
  let inside := fun p size => a ≤ p ∧ p+size ≤ a+n
  inside o.dir.dyn.vaddr o.dir.dyn.memsz ∧
  (∀ r ∈ o.rs, sealedSlot j r.expr → inside r.site 8) ∧
  (∀ r ∈ j.fixups.fixed, ∀ p ∈ (fieldAddress j o (fetch o o.mem) (.fixed r)).toOption.toList,
    inside p 8) ∧
  ∀ p ∈ pieces j, ∀ t ∈ (start j o (fetch o o.mem) p.label).toList,
    (p.label = ".data.rel.ro" → inside t.1 t.2) ∧
    (p.label = ".data" ∨ p.label = ".bss" → t.1+t.2 ≤ a ∨ a+n ≤ t.1)

def Protects (j : Job) (o : Dso) :=
  if j.output.relro then
    ∃ s ∈ o.dir.ss, s.kind = 0x6474e552 ∧ o.dir.ss.filter (·.kind == 0x6474e552) = [s] ∧
      let (a,n) := Lazy.protectedPages o.src.bias s
      Protection j o a n
  else ∀ s ∈ o.dir.ss, s.kind ≠ 0x6474e552

instance (j o a n) : Decidable (Protection j o a n) := by
  unfold Protection
  infer_instance

instance (j o) : Decidable (Protects j o) := by
  unfold Protects
  infer_instance

def Options (j : Job) (o : Dso) :=
  let ts := o.dir.ts
  Lazy.eager policy ts = j.now ∧ j.output.loader.Matches o.dir j.startup.isSome ∧
  (ts.lookup 4).isSome = (j.output.hashStyle != .gnu) ∧
  (ts.lookup 0x6ffffef5).isSome = (j.output.hashStyle != .sysv) ∧
  ∀ k ∈ [12,13,25,26,32], ts.lookup k = none

instance (j o) : Decidable (Options j o) := by
  unfold Options
  infer_instance

structure Publication (j : Job) (o : Dso) where
  options : Options j o
  table : Table j o
  mapped : Mapped j o
  pages : Protects j o
  rows : List Relr.Dynamic.Request
  decoded : routes j o = .ok rows
  covered : rows.eraseDups.Perm o.rs

def inspect (j : Job) (o : Dso) : Except String (Publication j o) := do
  if opts : Options j o then
    if syms : Table j o then
      if data : Mapped j o then
        match h : routes j o with
        | .error e => throw e
        | .ok rows =>
          if all : rows.eraseDups.Perm o.rs then
            if pages : Protects j o then return ⟨opts,syms,data,pages,rows,h,all⟩
            throw "GNU_RELRO coverage differs"
          throw "relocation without an input occurrence"
      throw "different contribution, instruction or literal"
    throw "dynamic symbols or versions differ from inputs"
  throw "different hash style, startup hooks or binding time or loader flags"

variable {j k : Job} {b d : ByteArray} {libs : List InputFile}

def observation (g : Group k d) (r : Relr.Dynamic.Request) :=
  r.expr.ref.map (Scope.outcome (scopeOf g.objects) g.main r)

def observations (g : Group k d) (a : Publication j g.main) :=
  a.rows.map (observation g)

inductive FramesMatch (a : Scope.Agreement j b libs) : Type where
  | empty (none : j.ranges = []) : FramesMatch a
  | present (p q : Nat) (fs : List Frames.Live)
    (l : text j a.left.main (fetch a.left.main a.left.main.mem) = .ok p)
    (r : text j a.right.main (fetch a.right.main a.right.main.mem) = .ok q)
    (source : Unwind.describe j a.reference p = .ok fs)
    (valid : Unwind.Inputs j p fs)
    (left : Unwind.Scan a.left fs p) (right : Unwind.Scan a.right fs q) : FramesMatch a

def frames (a : Scope.Agreement j b libs) : Except String (FramesMatch a) := do
  if h : j.ranges = [] then return .empty h
  match l : text j a.left.main (fetch a.left.main a.left.main.mem),
      r : text j a.right.main (fetch a.right.main a.right.main.mem) with
  | .error e,_ | _,.error e => throw e
  | .ok p,.ok q =>
    match src : Unwind.describe j a.reference p with
    | .error e => throw e
    | .ok fs =>
      if valid : Unwind.Inputs j p fs then
        return .present p q fs l r src valid (← Unwind.inspect a.left fs p) (← Unwind.inspect a.right fs q)
      throw "uninterpretable input frames"

structure Certificate (j : Job) (b : ByteArray) (libs : List InputFile)
    extends Scope.Agreement j b libs where
  lean : Publication j left.main
  native : Publication j right.main
  calls : observations left lean = observations right native
  unwind : FramesMatch toAgreement

def check (j : Job) (b : ByteArray) (libs : List InputFile) :
    Except String (Certificate j b libs) := do
  let pair ← Scope.compare j b libs
  let first ← inspect j pair.left.main
  let other ← inspect j pair.right.main
  if same : observations pair.left first = observations pair.right other then
    return ⟨pair,first,other,same,← frames pair⟩
  throw "different input bindings"

end LinkReference.Dynamic.Publication.Program
