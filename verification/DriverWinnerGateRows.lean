import DriverWinnerGateWalk
import DriverShardPrep

/-! Read every scattered symbol from its own object, before interning.
The phase-one join preserves empty file slices. Reject missing indices,
unsupported bindings, unkept definitions and mismatched file counts. -/
namespace LinkReference.Equivalence.DriverWinnerGate
open SystemLink (InputSymbol)
open DriverPositiveExample
open DriverShardPrep (expected)
open SystemExample (b)
open LinkRoutes (Types Calls)

abbrev Symbols := Array InputSymbol
abbrev Keep := Nat → Nat → Bool

def decode (h : String → UInt64) (live : Keep) (i : Nat) (syms : Symbols)
    (slot : Option Nat) : Option Row := do
  let j ← slot
  let sym ← syms[j]?
  guard (sym.binding = 1)
  let key : Key := ⟨sym.name.toUTF8.size,h sym.name⟩
  match sym.location with
  | .undefined => return ⟨key,(i,j),false⟩
  | .inside k =>
    guard (live i k)
    return ⟨key,(i,j),true⟩
  | _ => none

def readRows (h : String → UInt64) (live : Keep) (i : Nat) :
    List Symbols → List (List (Option Nat)) → Option (List Row)
  | [], [] => some []
  | u::us, xs::rest => do
    let localRows ← xs.mapM (decode h live i u)
    return localRows ++ (← readRows h live (i+1) us rest)
  | _, _ => none

theorem decoded (route : String → Nat) (h : String → UInt64) (s : Nat) :
    readRows h (fun _ _ => true) 0 [PC.a.symbols,b.symbols] (expected route s) =
      some (pairRows (route "_start") (route "f") h s) := by
  unfold expected pairRows
  split <;> split <;> rfl

/-- The carrier can be chosen by the binder. Its index observation must
retain all slots and winners, so a constant pack cannot witness the gate. -/
structure View (T : Types) where
  symbols : T.Object → Symbols
  confirm : T.Settings → String → UInt64
  pack : Index → T.Winners
  inspect : T.Winners → Index
  copy : ∀ cs, inspect (pack cs) = cs

variable {T : Types} {W : Type} (a : DriverShardPrep.Gathering T W)
  (v : View T) (t : Calls T)

def inputs (x : T.Settings) (us : List T.Object) (d : T.Dropped) (z : T.Shards)
    (s : Nat) : Option (List Row) :=
  readRows (v.confirm x) (t.kept d) 0 (us.map v.symbols) (a.rows z s)

/-- Only use the projected table on supported rows. Other inputs keep
the existing implementation. This changes no bind or diagnostic call. -/
def install : Calls T :=
  {t with winners := fun x us d z =>
    let rows := inputs a v t x us d z
    if (List.range 16).all (fun s => (rows s).isSome) then
      v.pack (collect tableShard fun s => (rows s).getD [])
    else t.winners x us d z}

variable {x : T.Settings} {us : List T.Object} {d : T.Dropped} {z : T.Shards}

theorem installed {xs : Nat → List Row}
    (read : ∀ s, s < 16 → inputs a v t x us d z s = some (xs s)) :
    (install a v t).winners x us d z = v.pack (collect tableShard xs) := by
  have valid : (List.range 16).all (fun s => (inputs a v t x us d z s).isSome) = true :=
    List.all_eq_true.mpr fun s hs => by rw [read s (List.mem_range.mp hs)]; rfl
  simp only [install,valid,ite_true,collect]
  congr 1
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  rw [read s (List.mem_range.mp hs)]
  rfl

#print axioms decoded
#print axioms installed
end LinkReference.Equivalence.DriverWinnerGate
