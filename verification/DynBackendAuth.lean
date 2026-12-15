import DynBackendAuthMir

/-! AArch64 authenticated dynamic relocation decisions and relayout. -/
namespace Relr.Dynamic.Backend.Auth

inductive Def where
  | section | common | linker | absolute | weak | deferred | dynamic | discarded
  deriving Repr, DecidableEq

structure Binding where
  defn : Def
  zero : Bool := false
  global : Bool := false
  preempt : Bool := false
  bound : Bool := false
  undef : Bool := false
  ifunc : Bool := false
  absolute : Bool := false
  assigned : Bool := false

def classify (b : Binding) : Kind :=
  let origin := Mir.defSite b.undef b.ifunc b.absolute
  let other := match b.defn with
    | .section => origin
    | .common => .relative
    | .linker => Mir.linker b.assigned b.ifunc
    | .absolute | .discarded => .absolute
    | .weak => Mir.weak b.bound
    | .deferred => .null
    | .dynamic => .symbolic
  Mir.priority b.zero b.global (b.defn == .dynamic) b.preempt origin other

theorem precedence (b : Binding) :
    (b.zero → classify b = .absolute) ∧
    (!b.zero → b.global → b.defn = .dynamic ∨ b.preempt → classify b = .symbolic) ∧
    (!b.zero → b.global → !b.preempt → b.defn = .weak →
      classify b = if b.bound then .symbolic else .null) := by
  simp only [classify,Mir.priority]
  refine ⟨fun h => by rw [if_pos h],?_,?_⟩
  · rintro hz hg (hd|hp)
    · simp_all
    · simp_all
  · intro hz hg hp hw
    simp_all [Mir.weak]

/-- Canonical resolver aliases are usable only with one distinct pointer. -/
def pointer (pairs : List (Nat × Nat)) (raw : Nat) :=
  let values := (pairs.filter (fun x => x.1 == raw)).map Prod.snd
  values.head?.bind fun p => if values.all (· == p) then some p else none

theorem unique (pairs : List (Nat × Nat)) (raw p : Nat) :
    pointer pairs raw = some p ↔
      (raw,p) ∈ pairs ∧ ∀ q, (raw,q) ∈ pairs → q = p := by
  let vs := (pairs.filter (fun x => x.1 == raw)).map Prod.snd
  have mem (x : Nat) : (raw,x) ∈ pairs ↔ x ∈ vs := by
    simp [vs,List.mem_map]
  simp only [pointer,mem]
  change (vs.head?.bind fun v => if vs.all (· == v) then some v else none) = some p ↔ _
  generalize vs = xs
  cases xs with
  | nil => simp
  | cons v xs =>
    by_cases h : v = p
    · simp [h,List.all_eq_true]
    · simp [h,Ne.symm h,List.all_eq_true]

structure Candidate where
  kind : Kind
  addr : Nat
  index : Nat
  add : Int
  schema : Nat
  alignment : Nat
  got : Bool := false
  deriving Repr, DecidableEq

def fromData (b : Binding) (s : Site) (schema : Nat) (file : Bool)
    (pairs : List (Nat × Nat)) : Candidate :=
  let raw := s.sym.resolver.getD s.sym.value
  let option := if s.sym.canonical then some s.sym.value else pointer pairs raw
  let k := classify b
  let kind := if k == .ifunc && option.isSome then Kind.relative else k
  let value := match k with
  | .symbolic | .null | .glob => s.addend
  | .ifunc => option.getD raw + s.addend
  | .relative | .absolute => movingValue .Aarch64 s
  ⟨kind,s.address,s.sym.index,value,schema,if file then s.subalign.getD s.align else 0,false⟩

def fromGot (b : Binding) (s : Site) (file : Bool) (fnPtr : Bool)
    (pairs : List (Nat × Nat)) : Candidate :=
  let raw := s.sym.resolver.getD s.sym.value
  let localIfunc := b.ifunc && !b.bound
  let ptr := if !localIfunc then none else if s.sym.canonical then some s.sym.value else pointer pairs raw
  let keep := Mir.keep b.undef b.bound
  let kind := if keep then Mir.gotKind b.bound ptr.isSome localIfunc b.absolute else .null
  let value := if b.bound then 0 else ptr.getD (if localIfunc then raw else s.sym.value)
  let schema := if !keep then 0 else if fnPtr || b.ifunc then 2^63 else 2^63 + 2^61
  ⟨kind,s.address,s.sym.index,value,schema,if file then 8 else 0,true⟩

theorem got_policy (b : Binding) (s : Site) (file fnPtr : Bool) (pairs : List (Nat × Nat)) :
    let r := fromGot b s file fnPtr pairs
    (b.bound → r.kind = .glob ∧ r.add = 0) ∧
    (!b.bound → b.undef → r.kind = .null ∧ r.schema = 0) ∧
    (!b.bound → !b.undef → b.ifunc → s.sym.canonical →
      r.kind = .relative ∧ r.add = s.sym.value) := by
  cases hb : b.bound <;> cases hu : b.undef <;> simp [fromGot,hb,hu,Mir.keep,Mir.gotKind]
  all_goals intro hi hc; simp [hi,hc]

def fits (x : Int) := decide (-(2^31) ≤ signed x ∧ signed x < 2^31)

def compress (active : Bool) (r : Candidate) :=
  let fit := fits r.add
  if r.got then Mir.packGot (active && r.alignment != 0) (Mir.code r.kind) r.addr fit
  else Mir.compress active (Mir.packData (r.kind == .relative) r.alignment r.addr fit)

def remaining (active : Bool) (r : Candidate) : Option Wire.Record :=
  if compress active r || r.kind == .null then none else
    let idx := if r.kind == .symbolic || r.kind == .glob then r.index else 0
    some (Request.record ⟨.symbolic,r.addr,idx,Mir.code r.kind,r.add⟩)

def word (active : Bool) (r : Candidate) :=
  if compress active r then Mir.patch r.schema (r.add % 2^64).toNat else r.schema

theorem packable (active : Bool) (r : Candidate) :
    compress active r ↔ active ∧ r.kind = .relative ∧
      (if r.got then r.alignment ≠ 0 else 2 ≤ r.alignment) ∧
      r.addr % 2 = 0 ∧ -(2^31) ≤ signed r.add ∧ signed r.add < 2^31 := by
  have code : Mir.code r.kind = 1041 ↔ r.kind = .relative := by cases r.kind <;> decide
  cases hg : r.got <;> simp [compress,hg,Mir.compress,Mir.packData,Mir.packGot,fits,code,and_assoc]
  intro _; exact and_left_comm

theorem exclusive (active : Bool) (r : Candidate) :
    ((remaining active r).isSome ↔ r.kind ≠ .null ∧ ¬ compress active r) ∧
    (r.kind = .null → !compress active r ∧ remaining active r = none) := by
  constructor
  · unfold remaining
    split <;> simp_all
    intro h; exact (by assumption : compress active r = true ∨ r.kind = Kind.null).resolve_right h
  · intro h
    have nope : ¬compress active r := by simp [packable,h]
    simp [remaining,h,nope]

theorem late (active : Bool) (r : Candidate) (k : r.kind = .ifunc) :
    ∃ x, remaining active r = some x ∧ x.info = 1044 ∧ x.addend = signed r.add := by
  have no : ¬compress active r := by simp [packable,k]
  simp [remaining,no,k,Mir.code,Request.record]

private theorem mask (s : Nat) (h : s < 2^64) :
    s &&& 18446744069414584320 = 2^32 * (s / 2^32) := by
  rw [show 18446744069414584320 = (2^32-1) <<< 32 by decide,
    Nat.mul_comm,← Nat.shiftLeft_eq,← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases lo : i < 32
  · simp [Nat.testBit_shiftLeft,show ¬32 ≤ i by omega]
  · have e : 32+(i-32) = i := by omega
    by_cases hi : i < 64
    · simp [show 32 ≤ i by omega,show i-32 < 32 by omega,e]
    · have lt : s < 2^i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
      simp [show 32 ≤ i by omega,e,Nat.testBit_lt_two_pow lt]

theorem schema (active : Bool) (r : Candidate) (range : r.schema < 2^64)
    (chosen : compress active r) :
    word active r / 2^32 = r.schema / 2^32 ∧
    word active r % 2^32 = (r.add % 2^32).toNat ∧
    word active r < 2^64 := by
  rw [word,if_pos chosen,Mir.patch,mask _ range,
    ← Nat.mul_add_lt_is_or (Nat.mod_lt _ (by decide : 0 < 2^32))]
  have a := Int.toNat_of_nonneg (Int.emod_nonneg r.add (by decide : (2:Int)^32 ≠ 0))
  have b := Int.toNat_of_nonneg (Int.emod_nonneg r.add (by decide : (2:Int)^64 ≠ 0))
  omega

structure Hints where
  bytes : Nat
  count : Nat
  fallback : Bool
  deriving Repr, DecidableEq

def retry (h : Hints) (bytes count : Nat) : Hints × Bool :=
  let f := Mir.shrink h.fallback h.count count
  let next : Hints := ⟨if f then 0 else max h.bytes bytes,if f then 0 else count,f⟩
  (next,Mir.fits (next.count == h.count) (f == h.fallback) h.bytes bytes)

theorem stable (h : Hints) (bytes count : Nat) (ok : (retry h bytes count).2) :
    (retry h bytes count).1.count = h.count ∧ (retry h bytes count).1.fallback = h.fallback ∧
      bytes ≤ h.bytes := by simpa [retry,Mir.fits] using ok

theorem fallback (h : Hints) (bytes count : Nat) (drop : count < h.count ∨ h.fallback) :
    (retry h bytes count).1 = ⟨0,0,true⟩ := by
  have e : Mir.shrink h.fallback h.count count := by simpa [Mir.shrink] using drop.symm
  simp [retry,e]

theorem permanent (changes : List (Nat × Nat)) :
    changes.foldl (fun h x => (retry h x.1 x.2).1) ⟨0,0,true⟩ = ⟨0,0,true⟩ := by
  induction changes with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,fallback _ _ _ (.inr rfl),ih]

end Relr.Dynamic.Backend.Auth
