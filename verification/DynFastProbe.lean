import DynProbe

/-! Cost-free production lookup and an independent, exact check of its
chosen owner. Tags are arbitrary deterministic functions of the bytes.
They need not be injective, either separately or as a pair. -/
namespace Relr.Dynamic.Shard
open Pool Probe

-- The branch order here is recovered from the fast build's MIR.
namespace Mir
def fastHit (primary secondary length strict : Bool) (off a : Nat) : Bool :=
  (if primary then (if secondary then (if length then (if strict then (if off &&& (a-1) == 0 then true else false) else true) else false) else false) else false)
end Mir

end Relr.Dynamic.Shard
namespace Relr.Dynamic.Shard.Fast
open Pool Probe

def fast (h g : Tag) (x : Fragment) (strict : Bool) (r : Entry) :=
  Mir.fastHit (keep h (h x.bytes) r) (g r.fragment.bytes == g x.bytes)
    (r.fragment.bytes.length == x.bytes.length) strict r.pos x.align

def precise (h : Tag) (x : Fragment) (strict : Bool) (r : Entry) :=
  Mir.hit (keep h (h x.bytes) r) strict r.pos x.align r.fragment.bytes x.bytes

theorem hit (h g : Tag) (x : Fragment) (strict : Bool) (r : Entry) :
    precise h x strict r = (fast h g x strict r && r.fragment.bytes == x.bytes) := by
  by_cases eq : r.fragment.bytes = x.bytes
  · cases strict <;> simp [precise,fast,Mir.hit,Mir.fastHit,eq]
  · simp [precise,Mir.hit,eq]

def sameBytes (x : Fragment) (result : Option Entry) :=
  match result with
  | none => true
  | some r => r.fragment.bytes == x.bytes

/-- Checking only the returned owner suffices, including across a
cluster containing unrelated keys and incompatible alignments. -/
theorem choose (h g : Tag) (x : Fragment) (strict : Bool) (rs : List Entry) :
    sameBytes x (rs.find? (fast h g x strict)) ↔
      rs.find? (fast h g x strict) = rs.find? (precise h x strict) := by
  induction rs with
  | nil => simp [sameBytes]
  | cons r rs ih =>
    rw [List.find?_cons,List.find?_cons,hit h g]
    cases fast h g x strict r with
    | false => simpa using ih
    | true =>
      by_cases eq : r.fragment.bytes = x.bytes
      · simp [eq,sameBytes]
      · have absent : some r ≠ rs.find? (precise h x strict) := by
          intro wrong
          have ok := List.find?_some wrong.symm
          simp [hit h g,eq] at ok
        have ne : (r.fragment.bytes == x.bytes) = false := by simp [eq]
        simp [ne,sameBytes,absent]

def inspect (h g : Tag) (t : Table) (x : Fragment) :=
  (cluster (home (h x.bytes) t)).find? (fast h g x (x.align != 1))

def validHit (h g : Tag) (t : Table) (x : Fragment) := sameBytes x (inspect h g t x)

theorem exact_iff (h g : Tag) (t : Table) (x : Fragment) :
    validHit h g t x ↔ inspect h g t x = lookup h t x (x.align != 1) :=
  choose h g x _ _

theorem agreement {cap : Nat} (initial : 16 ≤ cap) (h g : Tag)
    (xs : List Fragment) (x : Fragment) :
    validHit h g (run cap h xs).1 x ↔
      inspect h g (run cap h xs).1 x = (pool xs).entries.find? (accept x) := by
  rw [exact_iff,history initial]

theorem bytes {cap : Nat} (initial : 16 ≤ cap) (h g : Tag)
    (xs : List Fragment) (x : Fragment) {r : Entry}
    (ok : validHit h g (run cap h xs).1 x) (selected : inspect h g (run cap h xs).1 x = some r) :
    r.owned ∧ r.pos % x.align = 0 ∧ ∃ a b, a.length = r.pos ∧
      (pool xs).data = a ++ x.bytes ++ b :=
  recovery initial h xs x (((exact_iff h g _ x).mp ok).symm.trans selected)

def resolve (h g : Tag) (t : Table) (x : Fragment) :=
  if validHit h g t x then inspect h g t x else lookup h t x (x.align != 1)

theorem repair (h g : Tag) (t : Table) (x : Fragment) :
    resolve h g t x = lookup h t x (x.align != 1) := by
  unfold resolve
  split
  · exact (exact_iff h g t x).mp ‹_›
  · rfl

/-- Two unequal one-byte fragments with matching hashes. The check
rejects the alias and exact resolution allocates the second fragment. -/
theorem doubleCollision :
    let h : Tag := fun _ => 0
    let a : Fragment := ⟨[65],0,0,0⟩
    let b : Fragment := ⟨[66],0,0,0⟩
    let t := (run 16 h [a]).1
    inspect h h t b = some ⟨a,0,true⟩ ∧ validHit h h t b = false ∧
      resolve h h t b = none := by decide

/-- With gap-first growth, run the direct probes, stopping on the first mistaken alias. A hit
has no table effect. Only misses reserve a new slot. -/
def audit (h g : Tag) : List Fragment → Table → Store → Option (Table × Store)
  | [],t,s => some (t,s)
  | x::xs,t,s =>
    let found := inspect h g t x
    if sameBytes x found then
      match found with
      | some r => audit h g xs t ⟨s.data,s.entries ++ [⟨x,r.pos,false⟩]⟩
      | none =>
        let data := s.data ++ pad s.data x.align
        let owner : Entry := ⟨x,data.length,true⟩
        audit h g xs (put h (reserve h t) owner) ⟨data ++ x.bytes,s.entries ++ [owner]⟩
    else none

theorem validated (h g : Tag) (xs : List Fragment) {t s out}
    (inv : Ready h t s) (ok : audit h g xs t s = some out) :
    out = xs.foldl (fun st x => (update h st.1 st.2 x,Pool.step st.2 x)) (t,s) := by
  induction xs generalizing t s with
  | nil => exact (Option.some.inj ok).symm
  | cons x xs ih =>
    rw [audit] at ok
    dsimp only at ok
    split at ok
    · rename_i good
      have same := (exact_iff h g t x).mp good
      rw [same] at ok
      apply ih (advance inv x)
      rw [update,Pool.step,← first inv.2.2 x (x.align != 1) (by simp)]
      cases e : lookup h t x (x.align != 1) <;> rw [e] at ok <;> exact ok
    · contradiction

theorem certified {cap : Nat} (initial : 16 ≤ cap) (h g : Tag)
    (xs : List Fragment) {out} (ok : audit h g xs (blank cap) Pool.empty = some out) :
    out = run cap h xs ∧ Pool.sound out.2 := by
  have inv : Ready h (blank cap) Pool.empty := Probe.ready initial h []
  have same : out = run cap h xs := validated h g xs inv ok
  have snd (s : Store) (t : Table) :
      (xs.foldl (fun st x => (update h st.1 st.2 x,Pool.step st.2 x)) (t,s)).2 =
      xs.foldl Pool.step s := by
    clear same ok
    induction xs generalizing s t with
    | nil => rfl
    | cons _ _ ih => exact ih _ _
  rw [same,run,snd]
  exact ⟨rfl,(local_pool xs).1⟩

/-- The unchecked loop does not validate bytes. Both actions use the
same offset, padding and growth rules as the checked replay. -/
def direct (h g : Tag) (st : Table × Store) (x : Fragment) : Table × Store :=
  let (t,s) := st
  match inspect h g t x with
  | some r => (t,⟨s.data,s.entries ++ [⟨x,r.pos,false⟩]⟩)
  | none =>
    let data := s.data ++ pad s.data x.align
    let owner : Entry := ⟨x,data.length,true⟩
    (put h (reserve h t) owner,⟨data ++ x.bytes,s.entries ++ [owner]⟩)

theorem replay (h g : Tag) (xs : List Fragment) {t s out}
    (ok : audit h g xs t s = some out) :
    xs.foldl (direct h g) (t,s) = out := by
  induction xs generalizing t s with
  | nil => exact Option.some.inj ok
  | cons x xs ih =>
    rw [audit] at ok
    dsimp only at ok
    split at ok
    · rw [List.foldl_cons,direct]
      dsimp only
      cases e : inspect h g t x <;> rw [e] at ok <;> exact ih ok
    · contradiction

/-- Only fragments actually offered to this table need distinct keys. -/
def separated (h g : Tag) (input : List Fragment) :=
  ∀ a ∈ input, ∀ b ∈ input, h a.bytes = h b.bytes → g a.bytes = g b.bytes →
    a.bytes.length = b.bytes.length → a.bytes = b.bytes

theorem safe {input : List Fragment} {h g : Tag} (sep : separated h g input)
    {t s} (inv : Ready h t s) (past : ∀ r ∈ s.entries, r.fragment ∈ input)
    {x} (hx : x ∈ input) : validHit h g t x := by
  unfold validHit
  cases e : inspect h g t x with
  | none => rfl
  | some r =>
    unfold inspect at e
    have good := List.find?_some e
    simp only [fast,Mir.fastHit] at good
    split at good <;> try contradiction
    rename_i primary
    split at good <;> try contradiction
    rename_i secondary
    split at good <;> try contradiction
    rename_i length
    have member := List.mem_filter.mpr ⟨List.mem_of_find?_eq_some e,primary⟩
    rw [(inv.2.2 _).1] at member
    have old := past r (List.mem_filter.mp (List.mem_filter.mp member).1).1
    exact (beq_iff_eq _ _).mpr (sep _ old _ hx ((beq_iff_eq _ _).mp primary)
      ((beq_iff_eq _ _).mp secondary) ((beq_iff_eq _ _).mp length))

theorem accepts {input : List Fragment} {h g : Tag} (sep : separated h g input)
    (xs : List Fragment) (future : ∀ x ∈ xs, x ∈ input)
    {t s} (inv : Ready h t s) (past : ∀ r ∈ s.entries, r.fragment ∈ input) :
    ∃ out, audit h g xs t s = some out := by
  induction xs generalizing t s with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    have hx := future x (by simp)
    have good := safe sep inv past hx
    have next : ∀ r ∈ (Pool.step s x).entries, r.fragment ∈ input := by
      intro r
      unfold Pool.step
      split <;> simp only [List.mem_append,List.mem_singleton] <;>
        rintro (old | rfl)
      all_goals first | exact past _ old | exact hx
    obtain ⟨out,ok⟩ := ih (fun y hy => future y (by simp [hy])) (advance inv x) next
    refine ⟨out,?_⟩
    rw [audit]
    dsimp only
    unfold validHit at good
    rw [if_pos good,(exact_iff h g t x).mp good]
    rw [update,Pool.step,← first inv.2.2 x (x.align != 1) (by simp)] at ok
    cases e : lookup h t x (x.align != 1) <;> rw [e] at ok <;> exact ok

theorem stable_history {cap : Nat} (initial : 16 ≤ cap) {h g : Tag} {xs : List Fragment}
    (sep : separated h g xs) :
    let out := xs.foldl (direct h g) (blank cap,Pool.empty)
    out = run cap h xs ∧ Pool.sound out.2 := by
  have inv : Ready h (blank cap) Pool.empty := Probe.ready initial h []
  obtain ⟨out,ok⟩ := accepts sep xs (fun _ hy => hy) inv (by simp [Pool.empty])
  dsimp only
  rw [replay h g xs ok]
  exact certified initial h g xs ok

end Relr.Dynamic.Shard.Fast
