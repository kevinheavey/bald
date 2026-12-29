import Std
import LinkBindingMir

/-! Winner indices on the serial, keyless, no-wrap path with only ordinary
strong definitions and undefined references. The position in the concatenation
of shard tables is the global ID. Each cell retains the input slots using it,
including undefined uses. No bind success or diagnostic result is inferred. -/
namespace LinkReference.Equivalence.DriverWinnerGate
open LinkBinding.Mir

abbrev Position := Nat × Nat

structure Key where
  length : Nat
  confirm : UInt64
  deriving DecidableEq, Repr

structure Row where
  key : Key
  pos : Position
  defined : Bool
  deriving DecidableEq, Repr

structure Cell where
  key : Key
  slots : List Position
  winner : Option Position
  deriving DecidableEq, Repr

abbrev Index := List Cell

/-- Table view. Visit the first occurrence of each identity, then take the
first surviving strong definition among its uses in input order. -/
def tableShard (xs : List Row) : Index :=
  let names := xs.foldl (fun seen x =>
    if x.key ∈ seen then seen else seen ++ [x.key]) ([] : List Key)
  names.map fun k =>
    let uses := xs.filter fun x => decide (x.key = k)
    ⟨k,uses.map Row.pos,(uses.find? Row.defined).map Row.pos⟩

/-- ShardNames.find_or_add observed as a dense local array. A miss
gets the previous size. The next pass consumes the recorded numbers. -/
def intern (k : Key) : Index → Nat × Index
  | [] => (0,[⟨k,[],none⟩])
  | c::cs =>
    if k = c.key then (0,c::cs)
    else
      let (i,tail) := intern k cs
      (i+1,c::tail)

def number (p : Index × List (Nat × Row)) (x : Row) :=
  let (i,cs) := intern x.key p.1
  (cs,p.2 ++ [(i,x)])

def visit (c : Cell) (x : Row) : Cell :=
  let rank := if c.winner.isSome then Rank.strong else Rank.undef
  let choice := select rank false false false false false false
  {c with
    slots := c.slots ++ [x.pos]
    winner := if x.defined && choice.incoming then some x.pos else c.winner}

def walkShard (xs : List Row) : Index :=
  let (cs,numbered) := xs.foldl number ([],[])
  numbered.foldl (fun acc p => acc.modify p.1 (fun c => visit c p.2)) cs

def collect (worker : List Row → Index) (rows : Nat → List Row) : Index :=
  (List.range 16).flatMap fun s => worker (rows s)

def start (h : String → UInt64) : Row := ⟨⟨6,h "_start"⟩,(0,1),true⟩
def useF (h : String → UInt64) : Row := ⟨⟨1,h "f"⟩,(0,2),false⟩
def provider (h : String → UInt64) : Row := ⟨⟨1,h "f"⟩,(1,1),true⟩

def entry (h : String → UInt64) : Cell := ⟨(start h).key,[(0,1)],some (0,1)⟩
def target (h : String → UInt64) : Cell := ⟨(useF h).key,[(0,2),(1,1)],some (1,1)⟩

def pairRows (a b : Nat) (h : String → UInt64) (s : Nat) : List Row :=
  (if a = s then [start h] else []) ++ (if b = s then [useF h,provider h] else [])

def result (a b : Nat) (h : String → UInt64) : Index :=
  if a ≤ b then [entry h,target h] else [target h,entry h]

/-- Length separates the names even if the confirming hashes agree. -/
theorem shard (a b s : Nat) (h : String → UInt64) :
    let xs := pairRows a b h s
    walkShard xs = tableShard xs ∧ tableShard xs =
      (if a = s then [entry h] else []) ++ (if b = s then [target h] else []) := by
  simp only [pairRows]
  split <;> split <;> simp [walkShard,number,intern,tableShard,start,useF,provider,entry,target,
    List.modify,visit,select]

private theorem ordered (a b n : Nat) (x y : Cell) :
    (List.range n).flatMap (fun s =>
      (if a = s then [x] else []) ++ (if b = s then [y] else [])) =
    let left := if a < n then [x] else []
    let right := if b < n then [y] else []
    if a ≤ b then left ++ right else right ++ left := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    repeat' first | rfl | omega | split

theorem indices {a b : Nat} (ha : a < 16) (hb : b < 16) (h : String → UInt64) :
    collect walkShard (pairRows a b h) = collect tableShard (pairRows a b h) ∧
    collect tableShard (pairRows a b h) = result a b h := by
  constructor
  · exact congrArg (List.flatMap · (List.range 16)) (funext fun s => (shard a b s h).1)
  · unfold collect
    rw [funext fun s => (shard a b s h).2,ordered]
    simp [ha,hb,result]

#print axioms shard
#print axioms indices
end LinkReference.Equivalence.DriverWinnerGate
