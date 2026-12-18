import DynPlaceMir
namespace Relr.Dynamic.Place
open Mir

structure Input where
  size : Nat
  align : Nat
  flags : Nat
  nobits : Bool
  relro : Bool
  removed : Bool
  deriving Repr, DecidableEq

structure Config where
  page : Nat
  base : Nat
  offset : Nat
  nmagic : Bool
  deriving Repr, DecidableEq

structure State where
  v : Nat
  f : Nat
  first : Option Nat := none
  stop : Nat := 0
  prev : Bool := false
  wrote : Bool := false
  tls : Option Nat := none
  deriving Repr, DecidableEq

structure Row where
  v : Nat
  f : Nat
  lma : Nat
  deriving Repr, DecidableEq

def Input.tb (x : Input) := tbss (x.flags.testBit 10) x.nobits
def Input.live (x : Input) := x.size != 0

def bound := 2^64
def valid (a : Nat) := a == 2^a.log2 && a < bound

def extra (c : Config) (s : State) (x : Input) :=
  gap c.nmagic s.wrote (x.flags.testBit 0) x.live (s.v % c.page == 0) c.page

def run (s : State) (x : Input) := nextRun x.relro x.live s.prev

def initial (c : Config) (s : State) (x : Input) :=
  let addr := s.v + extra c s x
  if exitRun s.prev (run s x) then up addr c.page else addr

def addr (c : Config) (s : State) (x : Input) :=
  up (if x.tb then s.tls.getD (s.v + extra c s x) else initial c s x) x.align

def pos (c : Config) (s : State) (x : Input) :=
  if x.nobits then s.f
  else file s.f (addr c s x - s.v) c.offset (addr c s x - c.base)

def row (c : Config) (s : State) (x : Input) : Row :=
  ⟨addr c s x,pos c s x,addr c s x⟩

def advanceState (c : Config) (s : State) (x : Input) : State :=
  let a := addr c s x
  if restore x.removed then s else
  if x.tb then {s with tls := some (a+x.size)} else
  let stop := if exitRun s.prev (run s x) && s.stop == s.v + extra c s x then initial c s x else s.stop
  let extendsRun := extend (run s x) s.first.isNone
    (contiguous (stop == initial c s x) s.prev (decide (c.base ≤ stop)))
  ⟨a+x.size, if x.nobits then s.f else pos c s x + x.size,
    if extendsRun then some (s.first.getD a) else s.first,
    if extendsRun then a+x.size else stop, run s x,
    s.wrote || firstData x.tb c.nmagic s.wrote (x.flags.testBit 0) x.live,s.tls⟩

def checked (c : Config) (s : State) (x : Input) :=
  valid x.align && valid c.page && s.v + extra c s x < bound && addr c s x + x.size < bound &&
    (x.nobits || (c.base ≤ addr c s x && pos c s x + x.size < bound))

def walk (c : Config) : State → List Input → Option (List Row × State)
  | s, [] => some ([],s)
  | s, x::xs => do
    guard (checked c s x)
    let (rs,t) ← walk c (advanceState c s x) xs
    return (row c s x :: rs,t)

/-- Characterization by a unique minimum, independent of the masking code. -/
def First (low target page result : Nat) :=
  low ≤ result ∧ result % page = target % page ∧ result < low + page ∧
  ∀ y, low ≤ y → y % page = target % page → result ≤ y

theorem skew_min (low target page : Nat) (hp : 0 < page) :
    First low target page (skew low target page) := by
  have h1 := Nat.mod_lt low hp
  have h2 := Nat.mod_lt target hp
  have floor : low - low % page = page*(low/page) := by
    have := Nat.div_add_mod low page
    omega
  have exactMod : skew low target page % page = target % page := by
    dsimp only [skew]
    split <;> simp [floor,Nat.add_mod]
  have bounds : low ≤ skew low target page ∧ skew low target page < low+page := by
    dsimp only [skew]
    split <;> omega
  refine ⟨bounds.1,exactMod,bounds.2,?_⟩
  intro y hy eq
  by_cases le : skew low target page ≤ y
  · exact le
  let d := skew low target page - y
  have decomp : y + d = skew low target page := by dsimp only [d]; omega
  have small : d < page := by omega
  have h : (y % page + d) % page = y % page := by
    rw [Nat.mod_add_mod,decomp,eq,exactMod]
  have h₃ := Nat.mod_lt y hp
  by_cases large : page ≤ y % page + d
  · rw [Nat.mod_eq_sub_mod large,Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem aligned (x a : Nat) (ha : 0 < a) :
    x ≤ up x a ∧ up x a % a = 0 ∧ ∀ y, x ≤ y → y % a = 0 → up x a ≤ y := by
  obtain ⟨l,m,_,f⟩ := skew_min x 0 a ha
  simpa [up] using And.intro l (And.intro m f)

theorem valid_pos {a : Nat} (h : valid a) : 0 < a := by
  have e := eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1
  rw [e]
  exact Nat.two_pow_pos _

theorem segment_start (v f page : Nat) (pad : Bool) (hp : 0 < page) :
    let (a,b) := segment v f page pad
    v ≤ a ∧ f ≤ b ∧ a % page = b % page ∧ up v page ≤ a ∧ First f a page b := by
  have av := aligned v page hp
  have af := aligned f page hp
  cases pad
  · let m := if v % page == 0 then v else v + page
    have above : up v page ≤ m := by
      dsimp only [m]
      split
      · rename_i h
        exact av.2.2 _ (Nat.le_refl _) (eq_of_beq h)
      · exact Nat.le_of_lt (skew_min v 0 page hp).2.2.1
    have b := skew_min f m page hp
    exact ⟨Nat.le_trans av.1 above,b.1,b.2.1.symm,above,b⟩
  · have b := skew_min f 0 page hp
    exact ⟨av.1,af.1,av.2.1.trans af.2.1.symm,Nat.le_refl _,by
      change First f (up v page) page (up f page)
      change First f 0 page (up f page) at b
      simpa [First,av.2.1] using b⟩

/-- The current file cursor is at or below the LOAD's linear map.
NOBITS can leave the cursor below it until initialized data resumes. -/
def Coherent (c : Config) (s : State) :=
  c.base ≤ s.v ∧ s.f + c.base ≤ s.v + c.offset ∧ s.v < bound ∧ s.f < bound

def Monotone (s t : State) := s.v ≤ t.v ∧ s.f ≤ t.f

def Safe (c : Config) (s : State) (x : Input) (r : Row) :=
  r.v % x.align = 0 ∧ r.lma = r.v ∧ r.v + x.size < bound ∧
  (x.tb = false → s.v ≤ r.v) ∧
  (x.nobits = true → r.f = s.f) ∧
  (x.nobits = false → s.f ≤ r.f ∧ r.f + x.size < bound ∧ r.f + c.base = r.v + c.offset)

variable {c : Config} {x : Input} {s : State}

theorem firstAligned (ok : checked c s x) :
    First (if x.tb then s.tls.getD (s.v + extra c s x) else initial c s x) 0 x.align
      (addr c s x) := by
  simp only [checked,Bool.and_eq_true] at ok
  exact skew_min _ _ _ (valid_pos ok.1.1.1.1)

theorem startsAfter (ok : checked c s x) (h : x.tb = false) : s.v ≤ addr c s x := by
  have lo := (firstAligned ok).1
  simp only [h, Bool.false_eq_true, ite_false, initial] at lo
  simp only [checked,Bool.and_eq_true] at ok
  have k := (aligned (s.v + extra c s x) c.page (valid_pos ok.1.1.1.2)).1
  split at lo <;> omega

theorem tlsCursor (ok : checked c s x) (h : x.tb = true) (keep : x.removed = false) :
    let t := advanceState c s x
    t.v = s.v ∧ t.f = s.f ∧ t.tls = some (addr c s x + x.size) ∧
    s.tls.getD (s.v + extra c s x) ≤ addr c s x := by
  have lo := (firstAligned ok).1
  simp [advanceState,restore,h,keep] at lo ⊢
  exact lo

theorem removed (h : x.removed = true) : advanceState c s x = s := by
  simp [advanceState,restore,h]

theorem protection (ok : checked c s x) (normal : x.tb = false)
    (prev : s.prev) (leave : x.relro = false) :
    up (s.v + extra c s x) c.page ≤ addr c s x := by
  simpa [normal,initial,run,nextRun,exitRun,prev,leave] using (firstAligned ok).1

theorem linear (h : Coherent c s) (ok : checked c s x) (backed : x.nobits = false) :
    s.f ≤ pos c s x ∧ pos c s x + x.size < bound ∧
    pos c s x + c.base = addr c s x + c.offset := by
  have n := startsAfter ok (by simp [Input.tb,tbss,backed])
  simp only [checked,Bool.and_eq_true,backed,Bool.false_or,decide_eq_true_eq] at ok
  unfold Coherent at h
  have large : s.f + (addr c s x - s.v) ≤ c.offset + (addr c s x - c.base) := by omega
  refine ⟨?_,ok.2.2,?_⟩ <;> simp [pos,backed,file,Nat.max_eq_right large] <;> omega

theorem placed (h : Coherent c s) (ok : checked c s x) :
    Safe c s x (row c s x) := by
  have k := firstAligned ok
  have e := ok
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨by simpa [row] using k.2.1,rfl,e.1.2,startsAfter ok,by intro eq; simp [row,pos,eq],
    linear h ok⟩

theorem progress (h : Coherent c s) (ok : checked c s x) :
    let t := advanceState c s x
    Coherent c t ∧ Monotone s t ∧
      (x.removed = false → x.tb = false → t.v = addr c s x + x.size) ∧
      (x.removed = false → x.nobits = false → t.f = pos c s x + x.size) := by
  have m := placed h ok
  have law : x.tb = true → x.nobits = true := by
    simp [Input.tb,tbss]
  dsimp only [Safe,row] at m
  unfold Coherent at h
  by_cases r : x.removed = true
  · simp [removed r,r,Monotone,Coherent,h]
  by_cases tb : x.tb = true
  · simp [advanceState,restore,r,tb,law tb,Monotone,Coherent]
    exact h
  have n := m.2.2.2.1 (Bool.eq_false_iff.mpr tb)
  cases fb : x.nobits
  · have k := m.2.2.2.2.2 fb
    simp only [advanceState,restore,r,tb,fb,Coherent,Monotone] at *
    simp <;> omega
  · simp [advanceState,restore,r,tb,fb,Coherent,Monotone]
    omega

def Before (p q : Input × Row) :=
  (p.1.removed = false → p.1.tb = false → q.1.tb = false → p.2.v+p.1.size ≤ q.2.v) ∧
  (p.1.removed = false → p.1.nobits = false → q.1.nobits = false → p.2.f+p.1.size ≤ q.2.f)

def Covered (c : Config) (s t : State) (p : Input × Row) :=
  let x := p.1
  let r := p.2
  r.v % x.align = 0 ∧ r.lma = r.v ∧ r.v+x.size < bound ∧
    (x.tb = false → s.v ≤ r.v ∧ (x.removed = false → r.v+x.size ≤ t.v)) ∧
    (x.nobits = false → s.f ≤ r.f ∧ r.f+c.base = r.v+c.offset ∧
      (x.removed = false → r.f+x.size ≤ t.f))

theorem stream {xs : List Input} {rs : List Row} {t : State}
    (h : Coherent c s) (ok : walk c s xs = some (rs,t)) :
    Coherent c t ∧ Monotone s t ∧ xs.length = rs.length ∧
      (xs.zip rs).Pairwise Before ∧ ∀ p ∈ xs.zip rs, Covered c s t p := by
  induction xs generalizing s rs with
  | nil =>
    simp [walk] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [h,Monotone]
  | cons x xs ih =>
    cases validStep : checked c s x with
    | false => simp [walk,validStep,guard] at ok; contradiction
    | true =>
      cases rest : walk c (advanceState c s x) xs with
      | none => simp [walk,validStep,guard,rest] at ok
      | some pair =>
        obtain ⟨out,u⟩ := pair
        simp [walk,validStep,guard,rest] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨step,⟨mv,mf⟩,endV,endF⟩ := progress h validStep
        obtain ⟨post,⟨tv,tf⟩,len,ordered,covers⟩ := ih step rest
        obtain ⟨alignedV,lma,bounded,starts,_,line⟩ := placed h validStep
        refine ⟨post,⟨Nat.le_trans mv tv,Nat.le_trans mf tf⟩,by simp [len],?_,?_⟩
        · rw [List.zip_cons_cons,List.pairwise_cons]
          refine ⟨?_,ordered⟩
          intro q hq
          obtain ⟨_,_,_,v,f⟩ := covers q hq
          exact ⟨fun live regular after => (endV live regular) ▸ (v after).1,
            fun live backed after => (endF live backed) ▸ (f after).1⟩
        · rw [List.zip_cons_cons,List.forall_mem_cons]
          constructor
          · exact ⟨alignedV,lma,bounded,
              fun regular => ⟨starts regular,fun live => (endV live regular) ▸ tv⟩,
              fun backed => ⟨(line backed).1,(line backed).2.2,fun live => (endF live backed) ▸ tf⟩⟩
          · intro q hq
            obtain ⟨a,b,d,v,f⟩ := covers q hq
            exact ⟨a,b,d,fun reg => ⟨Nat.le_trans mv (v reg).1,(v reg).2⟩,
              fun reg => ⟨Nat.le_trans mf (f reg).1,(f reg).2⟩⟩

end Relr.Dynamic.Place
