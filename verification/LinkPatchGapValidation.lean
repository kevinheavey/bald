import LinkPatchValidate

/-! The Gaps arm of validate for a placed section with no extra slack.
Source and destination offsets are independent. Reserve the full
output, but form each input subslice from the original file. -/
namespace LinkPatch.Validation.Gaps
open Relr.Store

structure Piece where
  first : Nat
  last : Nat
  dest : Nat

def Piece.len (x : Piece) := x.last - x.first
def Piece.stop (x : Piece) := x.dest + x.len

def Piece.emit (x : Piece) (p : Proposal) : Write :=
  ⟨p.base+x.dest,(p.data.drop (p.src+x.first)).take x.len⟩

def one (p : Proposal) (host src dst : Nat) (x : Piece) : Option (Write × Nat × Nat) := do
  guard (x.first ≤ x.last)
  let stop ← checkedEnd host x.dest x.len p.size
  guard (src ≤ x.first)
  guard (dst ≤ x.dest)
  guard (p.src + x.first ≤ host)
  let start := p.src+x.first
  let last ← checkedEnd host start x.len p.data.length
  return (⟨p.base+x.dest,(p.data.drop start).take (last-start)⟩,x.last,stop)

def copies (p : Proposal) (host : Nat) : Nat → Nat → List Piece → Option (List Write)
  | _,_,[] => some []
  | src,dst,x::xs => do
    let (w,s,d) ← one p host src dst x
    return w :: (← copies p host s d xs)

def check (p : Proposal) (host limit : Nat) (xs : List Piece) : Option (List Write) := do
  guard (p.base ≤ host)
  guard (p.size ≤ host)
  let stop ← checkedEnd host p.base p.size limit
  let slot ← checkedEnd host p.base ((stop-p.base).max 0) limit
  guard (slot ≤ stop)
  copies p host 0 0 xs

def Fits (p : Proposal) (src dst : Nat) (x : Piece) :=
  src ≤ x.first ∧ dst ≤ x.dest ∧ x.first ≤ x.last ∧ x.stop ≤ p.size ∧ p.src+x.last ≤ p.data.length

def Ordered (p : Proposal) : Nat → Nat → List Piece → Prop
  | _,_,[] => True
  | src,dst,x::xs => Fits p src dst x ∧ Ordered p x.last x.stop xs

variable {p : Proposal} {host limit src dst : Nat}

theorem checked (file : p.data.length ≤ host) (output : p.size ≤ host)
    (x : Piece) (v : Write × Nat × Nat) :
    one p host src dst x = some v ↔ Fits p src dst x ∧ v = (x.emit p,x.last,x.stop) := by
  simp only [one,guard,end_eq output,end_eq file]
  by_cases fit : Fits p src dst x
  · obtain ⟨s,d,inOrder,bound,input⟩ := fit
    have small : p.src+x.first ≤ host := by omega
    have sum : p.src+x.first+x.len ≤ p.data.length := by unfold Piece.len; omega
    unfold Piece.stop at bound
    simp [s,d,inOrder,small,bound,sum,input,Fits,Piece.stop,Piece.emit,eq_comm]
  · simp only [fit,false_and,iff_false]
    unfold Fits Piece.stop Piece.len at fit
    have size : x.len = x.last - x.first := rfl
    intro h
    repeat' first | contradiction | omega | split at h

theorem issued (file : p.data.length ≤ host) (output : p.size ≤ host)
    (xs : List Piece) (ws : List Write) :
    copies p host src dst xs = some ws ↔
      Ordered p src dst xs ∧ ws = xs.map (·.emit p) := by
  induction xs generalizing src dst ws with
  | nil => simp [copies,Ordered,eq_comm]
  | cons x xs ih =>
    rw [copies,Ordered]
    cases h : one p host src dst x with
    | none =>
      have deny : ¬Fits p src dst x := by
        intro ok
        have accept := (checked file output x _).mpr ⟨ok,rfl⟩
        rw [h] at accept
        contradiction
      simp [deny]
    | some v =>
      obtain ⟨fit,rfl⟩ := (checked file output x v).mp h
      simp [fit,Option.bind_eq_some_iff,ih]
      constructor
      · rintro ⟨_,⟨ok,rfl⟩,rfl⟩
        exact ⟨ok,rfl⟩
      · rintro ⟨ok,rfl⟩
        exact ⟨_,⟨ok,rfl⟩,rfl⟩

theorem verified (file : p.data.length ≤ host) (output : limit ≤ host)
    (xs : List Piece) (ws : List Write) :
    check p host limit xs = some ws ↔ p.base+p.size ≤ limit ∧
      Ordered p 0 0 xs ∧ ws = xs.map (·.emit p) := by
  by_cases fits : p.base+p.size ≤ limit
  · have size : p.size ≤ host := by omega
    have start : p.base ≤ host := by omega
    simp [check,guard,size,start,end_eq output,fits,issued file size]
  · simp only [check,guard,end_eq output,fits,↓reduceIte,false_and,iff_false]
    intro h
    repeat' first | contradiction | split at h

/-- Ordinary, unrelaxed comparisons preserve relative offsets. -/
def same (r : Window) : Piece := ⟨r.start,r.stop,r.start⟩

theorem accepted (file : p.data.length ≤ host) (output : limit ≤ host)
    (input : p.src+p.size ≤ p.data.length) (out : p.base+p.size ≤ limit)
    {rs : List Window} (ok : valid p.size 0 rs) :
    check p host limit (rs.map same) =
      some (rs.map (fun r : Window =>
        Write.mk (p.copy.base+r.start) ((p.copy.input.drop r.start).take (r.stop-r.start)))) := by
  apply (verified file output _ _).mpr
  refine ⟨out,?_⟩
  generalize h : 0 = pos at ok ⊢
  clear h
  induction rs generalizing pos with
  | nil => simp [Ordered]
  | cons r rs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨ordered,eq⟩ := ih r.stop ok.2
    have stop : r.start+(r.stop-r.start) = r.stop := by omega
    have enough : min (r.stop-r.start) (p.size-r.start) = r.stop-r.start := by omega
    rw [List.map_cons,List.map_cons,List.map_cons,Ordered,eq]
    constructor
    · simp only [Fits,same,Piece.stop,Piece.len,stop,ordered,and_true]
      omega
    · simp only [Piece.emit,same,Piece.len,Proposal.copy,List.drop_take,List.take_take,enough,
        List.drop_drop]

end LinkPatch.Validation.Gaps
