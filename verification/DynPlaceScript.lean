import DynPlaceScriptMir
import DynPlaceLoad

/-! Absolute script expressions, ordered output groups and convergence. -/
namespace Relr.Dynamic.Place.Script

structure Snapshot where
  count : Nat
  sections : List (Nat × Nat)
  symbols : List (Nat × Nat)
  owners : List (Nat × Nat)
  commonBlock : Option (Nat × Nat)
  /-- The values that assignments give the location counter. -/
  counters : List Nat := []
  deriving Repr, DecidableEq

/-- The last round that Rust runs accepts counters that still move. -/
def same (finalRound : Bool) (a b : Snapshot) :=
  Mir.same (a.count == b.count) (a.sections == b.sections)
    (a.symbols == b.symbols) (a.owners == b.owners) (a.commonBlock == b.commonBlock)
    (a.counters == b.counters) finalRound

theorem comparison (finalRound : Bool) (a b : Snapshot) :
    same finalRound a b ↔ a = { b with counters := a.counters } ∧
      (a.counters = b.counters ∨ finalRound) := by
  cases a; cases b
  simp only [same,Mir.same]
  repeat' first | split | simp_all

def settled (finalRound short dropSame declSame relroSame extrasFit declared loadsFit : Bool)
    (last : Option Snapshot) (result : Snapshot) :=
  Mir.done short dropSame declSame relroSame extrasFit (last.any fun a => same finalRound a result)
    declared loadsFit

theorem stable (finalRound short dropSame declSame relroSame extrasFit declared loadsFit : Bool)
    (last : Option Snapshot) (result : Snapshot) :
    settled finalRound short dropSame declSame relroSame extrasFit declared loadsFit last result ↔
    short = false ∧ dropSame ∧ declSame ∧ relroSame ∧ extrasFit ∧
      (∃ counters, last = some { result with counters } ∧
        (counters = result.counters ∨ finalRound)) ∧
      (declared ∨ loadsFit) := by
  have m : last.any (fun a => same finalRound a result) ↔
      ∃ counters, last = some { result with counters } ∧
        (counters = result.counters ∨ finalRound) := by
    cases last with
    | none => simp
    | some a =>
      simp only [Option.any_some,comparison,Option.some.injEq]
      constructor
      · intro ⟨eq,h⟩; exact ⟨a.counters,eq,h⟩
      · rintro ⟨counters,rfl,h⟩; exact ⟨rfl,h⟩
  rw [← m]
  simp only [settled,Mir.done]
  cases short <;> cases dropSame <;> cases declSame <;> cases relroSame <;>
    cases extrasFit <;> simp

def retry (floor request actual : Nat) (previous : Option Nat) :=
  let f := Mir.bump floor request actual previous
  (f,max actual f,some request)

theorem reserve (floor request actual : Nat) (previous : Option Nat) :
    let (f,n,_) := retry floor request actual previous
    floor ≤ f ∧ actual ≤ n ∧ f ≤ n ∧
      (previous = some actual → actual ≠ request → request ≤ n) := by
  dsimp only [retry,Mir.bump]
  by_cases p : previous = some actual <;> by_cases e : actual = request <;>
    simp [p,e] <;> omega

theorem two_cycle (floor first second : Nat) (h : first ≠ second) :
    let (f,n,prev) := retry floor second first (some first)
    let (_,m,_) := retry f n second prev
    n = max (max floor first) second ∧ m = n := by
  simp [retry,Mir.bump,h]
  split <;> omega

/-- The count requested for this pass, the request of the pass before it
and the floor, for the LOADs or for the other headers. -/
structure Reserve where
  request : Nat
  previous : Option Nat := none
  floor : Nat := 0
  deriving DecidableEq, Repr

def Reserve.covers (r : Reserve) (actual : Nat) :=
  Mir.covers (actual == r.request) (r.floor != 0) (decide (actual ≤ r.request))

def Reserve.next (r : Reserve) (actual : Nat) : Reserve :=
  let (floor,request,previous) := retry r.floor r.request actual r.previous
  ⟨request,previous,floor⟩

theorem Reserve.covered (r : Reserve) (actual : Nat) :
    r.covers actual ↔ actual = r.request ∨ (r.floor ≠ 0 ∧ actual ≤ r.request) := by
  by_cases e : actual = r.request <;> simp [covers,Mir.covers,e]

theorem Reserve.fits {r : Reserve} {actual : Nat} (ok : r.covers actual) :
    actual ≤ r.request := by
  rcases (r.covered actual).mp ok with e | ⟨_,le⟩ <;> omega

inductive Expr where
  | num (x : Nat)
  | dot
  | headers
  | addr (i : Nat)
  | load (i : Nat)
  | size (i : Nat)
  | alignOf (i : Nat)
  | neg (x : Expr)
  | complement (x : Expr)
  | logicalNot (x : Expr)
  | binary (op : Nat) (x y : Expr)
  | cond (test yes no : Expr)
  | align (value a : Expr)
  | minimum (x y : Expr)
  | maximum (x y : Expr)
  deriving Repr

structure Data where
  v : Nat
  p : Nat
  size : Nat
  alignment : Nat
  deriving DecidableEq, Repr

structure Env where
  lld : Bool
  dot : Nat
  headers : Nat
  current : List Data
  prior : List Data
  deriving DecidableEq, Repr

def lookup (e : Env) (i : Nat) := e.current[i]?.orElse fun _ => e.prior[i]?

theorem read_order (e : Env) (i : Nat) :
    lookup e i = if i < e.current.length then e.current[i]? else e.prior[i]? := by
  by_cases low : i < e.current.length
  · simp [lookup,low,Option.orElse]
  · simp [lookup,low,Option.orElse]

def evaluate (e : Env) : Expr → Option Nat
  | .num x => some (x%bound)
  | .dot => some e.dot
  | .headers => some e.headers
  | .addr i => (lookup e i).map Data.v
  | .load i => (lookup e i).map Data.p
  | .size i => some (((lookup e i).map Data.size).getD 0)
  | .alignOf i => some (((lookup e i).map Data.alignment).getD 0)
  | .neg x => do return (bound-(← evaluate e x))%bound
  | .complement x => do return bound-1-(← evaluate e x)
  | .logicalNot x => do return Mir.bit ((← evaluate e x) == 0)
  | .binary op x y => do
    let l ← evaluate e x
    if e.lld && op == 10 && l == 0 then some 0
    else if e.lld && op == 11 && l != 0 then some 1
    else Mir.binary e.lld l (← evaluate e y) op
  | .cond c x y => do
    if (← evaluate e c) == 0 then evaluate e y else evaluate e x
  | .align x y => do
    let a ← evaluate e y
    guard (Mir.legal e.lld a)
    return Mir.align (← evaluate e x) a
  | .minimum x y => do return min (← evaluate e x) (← evaluate e y)
  | .maximum x y => do return max (← evaluate e x) (← evaluate e y)

theorem lazy_branch (e : Env) (x y c : Expr) (v : Nat) (ht : evaluate e c = some v) :
    evaluate e (.cond c x y) = evaluate e (if v = 0 then y else x) := by
  by_cases h : v = 0 <;> simp [evaluate,ht,h]

theorem division (e : Env) (x : Nat) :
    evaluate e (.binary 3 (.num x) (.num 0)) = none ∧
      evaluate e (.binary 4 (.num x) (.num 0)) = none := by
  simp [evaluate,Mir.binary]

theorem align_min {x a : Nat} (pos : 0 < a) (fit : x+(a-1)<bound) :
    First x 0 a (Mir.align x a) := by
  have best := skew_min x 0 a pos
  have result : Mir.align x a = Place.Mir.up x a := by
    by_cases single : a ≤ 1
    · obtain rfl : a = 1 := by omega
      simp [Mir.align,Place.Mir.up,Place.Mir.skew,Nat.mod_one]
    · let top := x+(a-1)
      have identity : top / a * a + top % a = top := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have small := Nat.mod_lt top pos
      have exactVal : Mir.align x a = top / a * a := by
        rw [Mir.align,ite_eq_right single,Nat.mod_eq_of_lt fit]
        exact Nat.mod_eq_of_lt (by dsimp [top] at *; omega)
      rw [exactVal]
      obtain ⟨lo,md,_,minimal⟩ := best
      have low : x ≤ top / a * a := by dsimp [top] at *; omega
      have base := minimal _ low (by simp)
      have d : top / a * a - Place.Mir.skew x 0 a  < a := by dsimp [top] at *; omega
      have eq := Nat.add_sub_of_le base
      have mod := congrArg (· % a) eq
      rw [← Nat.mod_add_mod,md,Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt d,
        Nat.mul_mod_left] at mod
      unfold Place.Mir.up
      omega
  rw [result]; exact best

/-- One explicit PHDRS output group. The section alignment has already
been selected by input grouping. Each group uses a constant LMA bias. -/
structure Command where
  v : Expr
  p : Expr
  flags : Nat
  sections : List Input

structure Program where
  page : Nat
  lld : Bool
  headers : Nat
  commands : List Command

def Program.begin (p : Program) : Cursor := ⟨0,p.headers⟩

structure Result where
  groups : List Group
  image : List Load
  values : List Data
  deriving DecidableEq, Repr

def compile (p : Program) (prior : List Data) :
    List Data → Cursor → List Command → Option Result
  | known,_,[] => some ⟨[],[],known⟩
  | known,cur,cmd::rest => do
    let e := Env.mk p.lld cur.v p.headers known prior
    let v ← evaluate e cmd.v
    let a ← evaluate e cmd.p
    let group := Group.mk (.declared v a) cmd.flags cmd.sections
    let load ← one p.page cur group
    let init := (cmd.sections.head?.map Input.align).getD 1
    let t ← compile p prior (known ++ [⟨v,a,load.mem,init⟩]) load.endPos rest
    return ⟨group::t.groups,load::t.image,t.values⟩

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {r : β}
    (h : (x >>= f) = some r) : ∃ y, x = some y ∧ f y = some r := by
  cases x with
  | none => contradiction
  | some y => exact ⟨y,rfl,h⟩

theorem order {p : Program} {prior known : List Data} {cur : Cursor}
    {cmds : List Command} {r : Result} (ok : compile p prior known cur cmds = some r) :
    loads p.page cur r.groups = some r.image ∧
    r.groups.map Group.sections = cmds.map Command.sections ∧
    r.groups.map Group.flags = cmds.map Command.flags ∧
    r.values.length = known.length + cmds.length := by
  induction cmds generalizing known cur r with
  | nil =>
    rw [compile] at ok
    cases ok
    simp [loads]
  | cons c cs ih =>
    rw [compile] at ok
    obtain ⟨v,_,ok⟩ := bind_some ok
    obtain ⟨a,_,ok⟩ := bind_some ok
    obtain ⟨l,placed,ok⟩ := bind_some ok
    obtain ⟨t,rest,ok⟩ := bind_some ok
    cases ok
    obtain ⟨h,u,s,len⟩ := ih rest
    simp [loads,placed,h,u,s,len]
    omega

def pass (p : Program) (old : List Data) := compile p old [] p.begin p.commands

/-- On explicit groups all counts and section extents are fixed by the
inputs and starts. Re-evaluate until the entire environment is unchanged. -/
def settle (p : Program) : Nat → List Data → Option Result
  | 0,_ => none
  | n+1,old => do
    let r ← pass p old
    if r.values == old then some r else settle p n r.values

theorem fixed {p : Program} {fuel : Nat} {old : List Data} {r : Result}
    (ok : settle p fuel old = some r) :
    pass p r.values = some r := by
  induction fuel generalizing old with
  | zero => contradiction
  | succ n ih =>
    rw [settle] at ok
    obtain ⟨y,run,h⟩ := bind_some ok
    split at h
    · rename_i eq
      cases h
      rwa [eq_of_beq eq]
    · exact ih h

theorem publication {p : Program} {r : Result}
    (ok : settle p Mir.passes [] = some r) :
    pass p r.values = some r ∧ r.values.length = p.commands.length ∧
    r.groups.map Group.sections = p.commands.map Command.sections ∧
    r.image.Pairwise Load.apart ∧
    ∀ pair ∈ r.groups.zip r.image, Sound p.page pair.1 pair.2 := by
  have h := fixed ok
  obtain ⟨ld,rows,_,len⟩ := order h
  obtain ⟨pw,_,sound,_⟩ := loads_sound ld
  exact ⟨h,by simpa using len,rows,pw,sound⟩

theorem exhausted {p : Program} {old : List Data}
    (n : Nat) (changed : ∀ v r, pass p v = some r → r.values ≠ v) :
    settle p n old = none := by
  induction n generalizing old with
  | zero => rfl
  | succ n ih =>
    cases e : pass p old with
    | none => simp [settle,e]
    | some r => simp [settle,e,changed _ _ e,ih]


/-- Restart controller across arbitrary pass results. The environment provides
the relro adjustment token, symbol maps in canonical order and header count. -/
structure Counts where
  dropped : Nat
  declared : Option Nat
  relro : Option (Nat × Nat)
  deriving DecidableEq, Repr

structure Control where
  prior : Option Snapshot
  loads : Reserve
  extras : Reserve
  reserved : Nat
  counts : Counts
  deriving DecidableEq, Repr

structure Measured where
  next : Counts
  extra : Nat
  result : Snapshot
  headers : Nat
  deriving DecidableEq, Repr

def needed (c : Control) (m : Measured) :=
  min (m.result.count + m.extra) (c.counts.declared.getD (c.loads.request + c.extras.request))

def shortTable (lld : Bool) (c : Control) (m : Measured) :=
  Mir.shortTable lld c.counts.declared.isNone m.headers (needed c m)

def finalPass (lld finalRound : Bool) (c : Control) (m : Measured) :=
  settled finalRound (shortTable lld c m) (c.counts.dropped == m.next.dropped)
    (c.counts.declared == m.next.declared) (c.counts.relro == m.next.relro)
    (c.extras.covers m.extra) c.counts.declared.isSome (c.loads.covers m.result.count)
    c.prior m.result

def restart (lld : Bool) (c : Control) (m : Measured) : Control :=
  let reserved := Mir.headerFloor (shortTable lld c m) (needed c m) c.reserved
  ⟨some m.result,c.loads.next m.result.count,c.extras.next m.extra,reserved,m.next⟩

/-- The measured table includes the previous floor. A deficit raises
that floor strictly, but only as far as the current PHDR capacity. -/
theorem restart_headers (lld : Bool) (c : Control) (m : Measured)
    (fits : c.reserved ≤ m.headers) :
    if shortTable lld c m then
      c.reserved < (restart lld c m).reserved ∧
      (restart lld c m).reserved ≤ c.counts.declared.getD (c.loads.request + c.extras.request)
    else (restart lld c m).reserved = c.reserved := by
  simp only [restart, Mir.headerFloor]
  split
  · rename_i short
    have h : m.headers < needed c m := by
      simp [shortTable, Mir.shortTable] at short
      exact short.2
    exact ⟨Nat.lt_of_le_of_lt fits h, Nat.min_le_right _ _⟩
  · rfl

def drive (lld : Bool) (measure : Control → Option Measured) :
    Nat → Control → Option (Control × Measured)
  | 0,_ => none
  | fuel+1,c => do
    let m ← measure c
    if finalPass lld (fuel == 0) c m then some (c,m) else drive lld measure fuel (restart lld c m)

/-- Every successful execution is the last measured pass. Its symbol and
address maps coincide with the previous pass, as do its counters unless no
round is left, and any LLD header deficit has been discharged. The table has room for both counts, even when a
nonzero floor keeps more. -/
theorem replay {lld : Bool} {measure : Control → Option Measured} {n : Nat}
    {c last : Control} {m : Measured} (ok : drive lld measure n c = some (last,m)) :
    measure last = some m ∧ (∃ counters, last.prior = some { m.result with counters }) ∧
    last.counts = m.next ∧
    m.extra ≤ last.extras.request ∧
    (lld → last.counts.declared = none → needed last m ≤ m.headers) ∧
    (last.counts.declared = none → m.result.count ≤ last.loads.request) := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    obtain ⟨a,result,endState⟩ := bind_some ok
    split at endState
    · rename_i done
      cases endState
      obtain ⟨short,dropped,decl,relro,extras,same,sizes⟩ :=
        (stable _ _ _ _ _ _ _ _ _ _).mp done
      refine ⟨result,same.imp fun _ h => h.1,?_,Reserve.fits extras,?_,?_⟩
      · cases e : last.counts
        cases k : m.next
        simp [e,k] at dropped decl relro
        simp [dropped,decl,relro]
      · intro flag missing
        simpa [shortTable,Mir.shortTable,flag,missing] using short
      · intro missing
        simp [missing] at sizes
        exact Reserve.fits sizes
    · exact ih endState

def snapshot (r : Result) : Snapshot :=
  ⟨r.image.length,(r.image.flatMap Load.rows).map (fun row => (row.v,row.lma)),[],[],none,[]⟩

theorem accepted {p : Program} {r : Result}
    (ok : settle p Mir.passes [] = some r) (count : Nat) (loads : Reserve) :
    ∀ repeated, pass p r.values = some repeated →
      let counts : Counts := ⟨0,some count,none⟩
      let ctrl : Control := ⟨some (snapshot r),loads,⟨0,none,0⟩,0,counts⟩
      finalPass p.lld false ctrl ⟨counts,0,snapshot repeated,count⟩ = true ∧
        repeated.image.Pairwise Load.apart ∧
        ∀ pair ∈ repeated.groups.zip repeated.image, Sound p.page pair.1 pair.2 := by
  intro again result
  obtain ⟨run,_,_,pair,valid⟩ := publication ok
  rw [run] at result
  cases result
  refine ⟨?_,pair,valid⟩
  unfold finalPass
  apply (stable _ _ _ _ _ _ _ _ _ _).mpr
  simp [shortTable,Mir.shortTable,Reserve.covers,Mir.covers,snapshot]

end Relr.Dynamic.Place.Script
