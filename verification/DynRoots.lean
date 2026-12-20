import IndexedList
import DynGcComdat

/-! Ordered GNU and LLD linkonce election in the selected input order. -/
namespace Relr.Dynamic.Gc.Roots
open Elf Flow.Input

abbrev Descriptor := NameBytes × Nat × Nat

def descriptors (o : UnitFile) (idx : Nat) : List Descriptor :=
  match o.headers.find? (fun s => s.kind == 2) with
  | none => []
  | some table => o.symbols.indexed.filterMap fun (i,s) =>
    let p := table.off + i*24
    let info := number o.b (p+4) 1
    if s.shndx == idx && info%16 != 3 then some (s.name,info,number o.b (p+5) 1)
    else none

def linkonce := string ".gnu.linkonce."

def suffixKey (name : NameBytes) :=
  ((name.drop linkonce.length).dropWhile (· != 46)).tail?

def legacyName (lld : Bool) (n : NameBytes) :=
  linkonce.isPrefixOf n && (!lld || n == string ".gnu.linkonce.t.__x86.get_pc_thunk.bx" ||
    n == string ".gnu.linkonce.t.__i686.get_pc_thunk.bx")

structure Candidate where
  id : Nat
  full : Option NameBytes
  key : Option NameBytes
  kind : Nat
  symbols : List Descriptor

def legacy (lld : Bool) (o : UnitFile) (s : Section) : Option Candidate :=
  if legacyName lld s.name && (lld || !(flags o s).testBit 9) then
    some ⟨node o.id s.idx,some s.name,if lld then none else suffixKey s.name,
          s.kind,descriptors o s.idx⟩
  else none

def modern (keys : List NameBytes) (o : UnitFile) (s : Section) : Option Candidate := do
  let c ← Comdat.claim o s
  guard (keys.contains c.key)
  let [idx] := members o s | none
  let member ← o.headers[idx]?
  return ⟨node o.id idx,none,some c.key,member.kind,descriptors o idx⟩

def candidates (os : List UnitFile) (lld : Bool) :=
  let keys := if lld then [] else os.flatMap fun o => o.headers.filterMap fun s =>
    if legacyName false s.name then suffixKey s.name else none
  os.flatMap fun o => o.headers.filterMap (modern keys o) ++ o.headers.filterMap (legacy lld o)

structure State where
  seen : List NameBytes
  owners : List Candidate
  losses : List Nat

def cross (a b : Candidate) :=
  a.full.isSome != b.full.isSome && a.key.isSome && a.key == b.key && a.kind == b.kind &&
    !a.symbols.isEmpty && decide (a.symbols.Perm b.symbols)

theorem cross_iff (a b : Candidate) : cross a b ↔
    a.full.isSome ≠ b.full.isSome ∧ a.key ≠ none ∧ a.key = b.key ∧ a.kind = b.kind ∧
    a.symbols ≠ [] ∧ a.symbols.Perm b.symbols := by
  simp [cross, Option.isSome_iff_ne_none, and_assoc]

def conflict (s : State) (c : Candidate) :=
  c.full.any s.seen.contains || s.owners.any (cross · c)

def elect (s : State) (c : Candidate) : State :=
  if s.losses.contains c.id then s else
  let duplicate := conflict s c
  ⟨c.full.toList ++ s.seen,
    if !duplicate && c.key.isSome then c::s.owners else s.owners,
    if duplicate then c.id::s.losses else s.losses⟩

theorem conflicts (s : State) (c : Candidate) : conflict s c ↔
    (∃ n, c.full = some n ∧ n ∈ s.seen) ∨ ∃ a ∈ s.owners, cross a c := by
  cases h : c.full <;> simp [conflict,h]

theorem step (s : State) (c : Candidate) (x : Nat) :
    x ∈ (elect s c).losses ↔ x ∈ s.losses ∨
      x = c.id ∧ ((∃ n, c.full = some n ∧ n ∈ s.seen) ∨ ∃ a ∈ s.owners, cross a c) := by
  by_cases hx : x ∈ s.losses
  · unfold elect
    split <;> simp [hx]
    split <;> simp [hx]
  by_cases h : c.id ∈ s.losses
  · have ne : x ≠ c.id := fun e => hx (e ▸ h)
    simp [elect,h,ne,hx]
  rw [← conflicts]
  by_cases hc : conflict s c <;> simp [elect,h,hx,hc]

theorem loses (s : State) (cs : List Candidate) (x : Nat) :
    x ∈ (cs.foldl elect s).losses ↔ x ∈ s.losses ∨
      ∃ pre c post, cs = pre ++ c::post ∧ x = c.id ∧ conflict (pre.foldl elect s) c := by
  induction cs generalizing s with
  | nil => simp
  | cons a cs ih =>
    rw [List.foldl_cons,ih,step]
    constructor
    · rintro ((hx | ⟨eq,h⟩) | ⟨pre,c,post,e,eq,hit⟩)
      · exact .inl hx
      · exact .inr ⟨[],a,cs,rfl,eq,(conflicts ..).mpr h⟩
      · exact .inr ⟨a::pre,c,post,by simp [e],eq,hit⟩
    · rintro (hx|⟨pre,c,post,e,eq,hit⟩)
      · exact .inl (.inl hx)
      cases pre with
      | nil =>
        simp at e
        obtain ⟨rfl,rfl⟩ := e
        exact .inl (.inr ⟨eq,(conflicts ..).mp hit⟩)
      | cons y pre =>
        simp at e
        obtain ⟨rfl,e⟩ := e
        exact .inr ⟨pre,c,post,e,eq,hit⟩

theorem seenPersists {s : State} {n : NameBytes} (h : n ∈ s.seen) (cs : List Candidate) :
    n ∈ (cs.foldl elect s).seen := by
  induction cs generalizing s with
  | nil => exact h
  | cons a _ ih =>
    apply ih
    unfold elect
    split <;> simp [h]

/-- Even a legacy section that loses to a modern group blocks a later duplicate. -/
theorem laterDuplicate {s : State} {a b : Candidate} {n : NameBytes}
    (ha : a.full = some n) (hb : b.full = some n) (active : a.id ∉ s.losses)
    (mid post : List Candidate) : b.id ∈ ((a::(mid ++ b::post)).foldl elect s).losses := by
  apply (loses ..).mpr
  refine .inr ⟨a::mid,b,post,rfl,rfl,?_⟩
  have e : n ∈ (elect s a).seen := by simp [elect,active,ha]
  simp [conflict,hb,seenPersists e mid]

def election (os : List UnitFile) (lld : Bool) :=
  (candidates os lld).foldl elect ⟨[],[],Comdat.lost [] (Comdat.claims os)⟩

def orphaned (bad : List Nat) (o : UnitFile) (r : Section) :=
  let ro := string ".gnu.linkonce.r."
  ro.isPrefixOf r.name && o.headers.any fun t =>
    t.name == string ".gnu.linkonce.t." ++ r.name.drop ro.length && bad.contains (node o.id t.idx)

def prior (os : List UnitFile) (lld : Bool) :=
  let bad := (election os lld).losses
  (os.flatMap links).foldl Comdat.inheritLoss
    (bad ++ if lld then [] else entries os (orphaned bad))

theorem masked {os : List UnitFile} {lld : Bool} {x : Nat}
    (loss : x ∈ Comdat.lost [] (Comdat.claims os)) : x ∈ prior os lld :=
  Comdat.preserved _ _ (List.mem_append_left _ ((loses ..).mpr (.inl loss)))

theorem orphanLoss {os : List UnitFile} {o : UnitFile} {r t : Section}
    (ho : o ∈ os) (hr : r ∈ o.headers) (ht : t ∈ o.headers)
    (ro : (string ".gnu.linkonce.r.").isPrefixOf r.name)
    (key : t.name = string ".gnu.linkonce.t." ++ r.name.drop (string ".gnu.linkonce.r.").length)
    (gone : node o.id t.idx ∈ (election os false).losses) :
    node o.id r.idx ∈ prior os false := by
  apply Comdat.preserved
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨o,ho,List.mem_filterMap.mpr ⟨r,hr,?_⟩⟩
  have e : orphaned (election os false).losses o r := by
    simp [orphaned,ro]
    exact ⟨t,ht,key,gone⟩
  simp [e]

end Relr.Dynamic.Gc.Roots
