import RelrDynamic
import DynResolve

/-! Ordinary dynamic words for Bald ELF targets. Values are addresses,
not function descriptors, instruction patches or TLS offsets. -/
namespace Relr.Dynamic.Abi

structure Target where
  width : Nat
  be : Bool
  rel : Bool
  relative : Nat
  absolute : Nat
  glob : Nat
  jump : Nat
  wordJump : Bool := true
  deriving DecidableEq, Repr

/-- The last flag rules out treating a descriptor or executable PLT
entry as a single data word. The numbers also serve as an independent
oracle for bald-elf-arch-dynamic. -/
def target (machine width : Nat) (be : Bool) (flags : Nat) : Option Target :=
  match machine, width, be with
  | 62, 8, false => some ⟨8,false,false,8,1,6,7,true⟩
  | 3, 4, false => some ⟨4,false,true,8,1,6,7,true⟩
  | 183, 8, _ => some ⟨8,be,false,1027,257,1025,1026,true⟩
  | 40, 4, _ => some ⟨4,be,true,23,2,21,22,true⟩
  | 243, 8, _ => some ⟨8,be,false,3,2,2,5,true⟩
  | 243, 4, _ => some ⟨4,be,false,3,1,1,5,true⟩
  | 258, 8, false => some ⟨8,false,false,3,2,2,5,true⟩
  | 258, 4, false => some ⟨4,false,false,3,1,1,5,true⟩
  | 42, 4, _ => some ⟨4,be,false,165,1,163,164,true⟩
  | 22, 8, true => some ⟨8,true,false,12,22,10,11,true⟩
  | 21, 8, _ => some ⟨8,be,false,22,38,20,21,!be || flags % 4 == 2⟩
  | 20, 4, true => some ⟨4,true,false,22,1,20,21,true⟩
  | 43, 8, true => some ⟨8,true,false,22,32,20,21,false⟩
  | 4, 4, true => some ⟨4,true,false,22,1,20,21,true⟩
  | _, _, _ => none

inductive Kind where
  | relative
  | absolute
  | glob
  | jump
  deriving DecidableEq, Repr

/-- RISC-V and LoongArch use an ordinary absolute relocation for a
symbolic GOT entry. Preserve its addend even when the codes coincide. -/
def classify (t : Target) (kind : Nat) : Option Kind :=
  if kind == t.relative then some .relative
  else if kind == t.absolute then some .absolute
  else if kind == t.glob then some .glob
  else if kind == t.jump && t.wordJump then some .jump
  else none

def Code (t : Target) (raw : Nat) : Kind → Prop
  | .relative => raw = t.relative
  | .absolute => raw ≠ t.relative ∧ raw = t.absolute
  | .glob => raw ≠ t.relative ∧ raw ≠ t.absolute ∧ raw = t.glob
  | .jump => raw ≠ t.relative ∧ raw ≠ t.absolute ∧ raw ≠ t.glob ∧ raw = t.jump ∧ t.wordJump

theorem classify_iff (t : Target) (raw : Nat) (k : Kind) :
    classify t raw = some k ↔ Code t raw k := by
  cases k <;> simp only [classify, Code, beq_iff_eq, Bool.and_eq_true] <;>
    (repeat' first | split | simp_all | contradiction)

open Store

structure Row where
  site : Nat
  raw : Nat
  ref : Option Symbol
  explicitAddend : Nat

def word (t : Target) (m : File) (p : Nat) :=
  value (order t.be (read m p t.width))

def limit (t : Target) := 256 ^ t.width

/-- SH-4's runtime RELATIVE convention also accepts a zero r_addend
as a request to use the mapped word. Its DIR32 is still explicit. -/
def input (t : Target) (m : File) (r : Row) :=
  if t.rel || (t.relative == 165 && r.raw == t.relative && r.explicitAddend == 0)
  then word t m r.site else r.explicitAddend

/-- REL GLOB_DAT and JUMP_SLOT overwrite a slot, even if it contains
a nonzero stub address. Only the ordinary zero-addend RELA forms are
admitted here. The caller supplies pre-resolved symbol types. -/
def calculate (t : Target) (dw : Bool) (scope : List Symbol) (bias : Nat)
    (m : File) (r : Row) : Kind → Option Nat
  | .relative => if r.ref.isNone then some (input t m r + bias) else none
  | .absolute => (r.ref.bind (resolveWith dw scope)).map (· + input t m r)
  | .glob | .jump =>
    if t.rel || r.explicitAddend == 0 then r.ref.bind (resolveWith dw scope) else none

def applyRow (t : Target) (dw : Bool) (scope : List Symbol) (bias : Nat)
    (m : File) (r : Row) : Option File := do
  let k ← classify t r.raw
  let v ← calculate t dw scope bias m r k
  return applyWrite m ⟨r.site, order t.be (octets t.width (v % limit t))⟩

def Equation (t : Target) (dw : Bool) (scope : List Symbol) (bias : Nat) (m : File)
    (r : Row) (out : Nat) : Kind → Prop
  | .relative => r.ref = none ∧ out = (bias + input t m r) % limit t
  | .absolute => ∃ s v, r.ref = some s ∧ ResolvedWith dw scope s v ∧
      out = (v + input t m r) % limit t
  | .glob | .jump => (t.rel = true ∨ r.explicitAddend = 0) ∧
      ∃ s v, r.ref = some s ∧ ResolvedWith dw scope s v ∧ out = v % limit t

private theorem calculated (t : Target) (dw : Bool) (scope : List Symbol) (bias : Nat)
    (m : File) (r : Row) (k : Kind) (v : Nat) (ok : calculate t dw scope bias m r k = some v) :
    Equation t dw scope bias m r (v % limit t) k := by
  cases k <;> simp only [calculate, Equation, ← resolveWith_iff] at ok ⊢
  · split at ok
    · simp_all [Nat.add_comm]
    · contradiction
  · obtain ⟨x,h,rfl⟩ := Option.map_eq_some'.mp ok
    obtain ⟨s,ref,hit⟩ := Option.bind_eq_some.mp h
    exact ⟨s,x,ref,hit,rfl⟩
  all_goals
    split at ok
    · rename_i admitted
      obtain ⟨s,ref,hit⟩ := Option.bind_eq_some.mp ok
      exact ⟨by simpa using admitted,s,v,ref,hit,rfl⟩
    · contradiction

/-- Every successful target-order byte update has a unique ABI class,
satisfies its equation under the selected symbol policy and preserves
the complete memory outside the target word. -/
theorem word_exact {t : Target} {dw : Bool} {scope : List Symbol} {bias : Nat}
    {m out : File} {r : Row} (ok : applyRow t dw scope bias m r = some out) :
    (∃ k, Code t r.raw k ∧ (∀ k', Code t r.raw k' → k' = k) ∧
      Equation t dw scope bias m r (word t out r.site) k) ∧
    (∀ p, p < r.site ∨ r.site + t.width ≤ p → out p = m p) := by
  unfold applyRow at ok
  obtain ⟨k,found,h⟩ := Option.bind_eq_some.mp ok
  obtain ⟨v,hc,hv⟩ := Option.bind_eq_some.mp h
  cases hv
  constructor
  · refine ⟨k,(classify_iff _ _ _).mp found,?_,?_⟩
    · intro k' code
      exact Option.some.inj (((classify_iff _ _ _).mpr code).symm.trans found)
    · unfold word
      rw [read_word m r.site t.width (v % limit t) t.be (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
      exact calculated t dw scope bias m r k v hc
  · intro p hp
    apply unchanged
    simpa using hp

private theorem word_eq (t : Target) (p : Nat) (a b : File)
    (eq : ∀ j < t.width, a (p+j) = b (p+j)) : word t a p = word t b p := by
  apply congrArg value
  apply congrArg (order t.be)
  exact List.map_congr_left (fun j hj => eq j (List.mem_range.mp hj))

def apart (t : Target) (a b : Row) := a.site+t.width ≤ b.site ∨ b.site+t.width ≤ a.site

/-- In any successful disjoint execution, even the implicit addends
still refer to the initial mapped words. Later stores preserve all bytes
of earlier results and every byte outside the entire schedule. -/
theorem table_exact {t : Target} {dw : Bool} {scope : List Symbol} {bias : Nat}
    {m out : File} {rows : List Row} (disjoint : rows.Pairwise (apart t))
    (ok : rows.foldlM (applyRow t dw scope bias) m = some out) :
    (∀ r ∈ rows, ∃ k, Code t r.raw k ∧ Equation t dw scope bias m r (word t out r.site) k) ∧
    (∀ p, (∀ r ∈ rows, p < r.site ∨ r.site + t.width ≤ p) → out p = m p) := by
  induction rows generalizing m with
  | nil =>
    cases ok
    simp
  | cons r rows ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,head,rest⟩ := Option.bind_eq_some.mp ok
    obtain ⟨away,tail⟩ := List.pairwise_cons.mp disjoint
    obtain ⟨⟨k,code,_,eq⟩,frame⟩ := word_exact head
    obtain ⟨later,keep⟩ := ih tail rest
    constructor
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · have same := word_eq t s.site out mid (by
          intro j hj
          apply keep
          intro x hx
          have gap := away x hx
          unfold apart at gap
          omega)
        exact ⟨k,code,same.symm ▸ eq⟩
      · have same := word_eq t s.site mid m (by
          intro j hj
          apply frame
          have gap := away s hs
          unfold apart at gap
          omega)
        obtain ⟨l,kind,value⟩ := later s hs
        refine ⟨l,kind,?_⟩
        cases l <;> simpa only [Equation,input,same] using value
    · intro p hp
      exact (keep p (fun x hx => hp x (by simp [hx]))).trans (frame p (hp r (by simp)))

private def sh : Target := ⟨4,true,false,165,1,163,164,true⟩
#guard input sh (fun p => p) ⟨1,165,none,0⟩ == 0x01020304
#guard input sh (fun p => p) ⟨1,165,none,7⟩ == 7
#guard input sh (fun p => p) ⟨1,1,none,0⟩ == 0
#guard (target 21 8 true 1).bind (classify · 21) == none
#guard (target 21 8 true 2).bind (classify · 21) == some .jump
#guard (target 43 8 true 0).bind (classify · 21) == none
#guard (target 243 4 true 0).bind (classify · 1) == some .absolute
#guard (target 183 8 false 0).bind (classify · 1025) == some .glob

end Relr.Dynamic.Abi
