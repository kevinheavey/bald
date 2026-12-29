import DriverRepeatInstall

namespace LinkReference.Equivalence.DriverRepeatInstall.Controls
open DriverRepeatShard DriverRepeatRefusal DriverDrainExtract LinkBinding.Mir

private abbrev Error := ResolveError Nat
private abbrev State := Rank × Option Row × List Error

private def view : View Nat where
  files := 2
  span f := (3+f,4+f)
  occ _ _ := some 1
  lookup k := if k = 9 then some 7 else none
  got _ := some 7
  symbol _ := 1
  nameAt _ := 7

private def fmt (z : Row) (unique : Bool) : Error :=
  ⟨if unique then "unique" else "duplicate",z.file⟩

private def worker (info : Meta) (allow : Bool) : Worker State Error where
  initial := (.undef,none,[])
  rank x _ := x.1
  owner x _ := x.2.1
  errors x := x.2.2
  earlier _ _ := true
  demand _ _ := true
  visit x p :=
    let row : Row := ⟨p.1,view.symbol p,false⟩
    let u := select x.1 false false allow false true true
    let push := if info.suppressed x.2.1 row then [] else u.collision.toList.map (fmt row)
    (if u.rank == 3 then .strong else .weak,
      if u.incoming then some row else x.2.1,x.2.2 ++ push)

private def syms : Syms := fun _ => SystemExample.b0.symbols.toList
private def flags (_ _ : Nat) := 0
private def strict := worker (metadata syms flags) false

private def jobs : Join Nat Nat Nat (ShardOut Nat) :=
  ⟨List.range 16,List.range 16,List.range 16,fun i _ =>
    if i = 3 then ⟨strict.result view⟩ else ⟨[]⟩⟩

private def route : Routing Nat Nat Nat Nat State Nat syms where
  join := jobs
  view _ _ := view
  hash _ := 19
  key _ := 9
  size := rfl
  regions := rfl
  sections := rfl
  files _ := rfl
  laws _ := by
    constructor
    · intro f hf
      change f < 2 at hf
      match f with
      | 0 | 1 => rfl
      | _+2 => omega
    · exact fun _ _ _ _ _ _ _ _ => ⟨7,rfl,rfl⟩
    · exact fun _ _ _ _ => ⟨rfl,rfl⟩
  flags := flags
  clear _ _ := by simp [flags]
  fmt := fmt
  worker _ := strict
  empty _ := rfl
  fresh _ _ _ := rfl
  visit := by
    intro q id _ before p after eq _
    have mem : p ∈ places view.span view.files := by rw [eq]; simp
    change p ∈ [(0,3),(1,4)] at mem
    simp at mem
    rcases mem with rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩
  publish _ := rfl
  drain := ⟨false,4,fun limit i j => if (limit,i,j) = (4,3,0) then ": f" else "wrong"⟩

/-- Exercise the actual selected site with nonzero slice bases, a local
ID different from the shard index and a position-sensitive suffix. -/
theorem indexed :
    let q : Site jobs 3 := ⟨3,3,3,rfl,rfl,rfl⟩
    Steps (metadata syms flags) false route.format .undef none [⟨0,1,false⟩,⟨1,1,false⟩] []
      (enrich false 4 route.drain.text 3 (q.shard jobs)).errors ∧
    (enrich false 4 route.drain.text 3 (q.shard jobs)).errors = [⟨"duplicate: f",1⟩] ∧
    (enrich false 4 route.drain.text 2 (q.shard jobs)).errors = [⟨"duplicatewrong",1⟩] := by
  intro q
  refine ⟨route.steps (fun _ _ => rfl) q 7 rfl ?_ ?_,rfl,rfl⟩
  · exact ⟨(0,3),List.mem_cons_self,rfl,rfl,rfl⟩
  · exact ⟨(1,4),by change (1,4) ∈ [(0,3),(1,4)]; simp,rfl,rfl,rfl⟩

theorem suppressed :
    (worker (metadata syms flags) true).result view = [] ∧
    (worker (metadata syms (fun i _ => if i = 0 then 32 else 0)) false).result view = [] ∧
    strict.result {view with files := 1} = [] := ⟨rfl,rfl,rfl⟩

#print axioms indexed
#print axioms suppressed
end LinkReference.Equivalence.DriverRepeatInstall.Controls
