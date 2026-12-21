import MarkInsert

/-! Run the actual mutable operation for each late root. The flags depend
only on the initial set and the preceding requests, and their sum is
the exact amount added to the cached population. -/
open Aeneas Aeneas.Std Result bitmap
namespace Wasm.Marks

def replay (state : Reachable) : List Cell → Result (List Bool × Reachable)
  | [] => ok ([], state)
  | p :: ps => do
    let (fresh, state) ← Reachable.insert state p
    let (flags, state) ← replay state ps
    ok (fresh :: flags, state)

def addRoot (seen : Point → Bool) (p q : Point) := seen q || decide (q = p)

def flags (seen : Point → Bool) : List Point → List Bool
  | [] => []
  | p :: ps => (!seen p) :: flags (addRoot seen p) ps

def unionOf (seen : Point → Bool) (ps : List Point) (q : Point) :=
  seen q || decide (q ∈ ps)

def added (xs : List Bool) := (xs.map Bool.toNat).sum

theorem tailSet (seen : Point → Bool) (ps : List Point) (p : Point) :
    unionOf (addRoot seen p) ps = unionOf seen (p :: ps) := by
  funext q
  simp [addRoot,unionOf,Bool.or_assoc]

theorem history (ds : Rows) (ws : Words) (n : Std.Usize) (ps : List Cell)
    (shape : Shape ds.val ws.val) (size : n.val = count ws.val)
    (enough : extent ds.val ≤ Usize.max) (safe : ∀ p ∈ ps, legal ds.val (point p)) :
    let old := live ds.val ws.val
    let events := flags old (ps.map point)
    ∃ xs m, replay (.Bits ds ws n) ps = ok (events, .Bits ds xs m) ∧
      Shape ds.val xs.val ∧ m.val = count xs.val ∧ m.val = n.val + added events ∧
      live ds.val xs.val = unionOf old (ps.map point) := by
  dsimp only
  induction ps generalizing ws n with
  | nil =>
    refine ⟨ws,n,rfl,shape,size,by simp [added,flags],?_⟩
    funext q
    simp [unionOf]
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at safe
    obtain ⟨d,w,t⟩ := writable shape safe.1
    obtain ⟨mid,k,step,changed,exactCount⟩ := insert ds ws n p d w t size enough
    have valid : Shape ds.val mid.val := by rw [changed]; exact t.preserves
    have update : live ds.val mid.val = addRoot (live ds.val ws.val) (point p) := by
      rw [changed]
      exact funext t.update
    have delta : k.val = n.val + (!live ds.val ws.val (point p)).toNat := by
      rw [exactCount,changed,size]
      exact t.recount
    obtain ⟨xs,m,run,kept,eq,growth,last⟩ := ih mid k valid exactCount safe.2
    rw [update] at run growth last
    rw [tailSet] at last
    refine ⟨xs,m,?_,kept,eq,?_,last⟩
    · simp only [replay,step,bind_ok,uncurry,run,List.map_cons,flags]
    · rw [growth,delta,Nat.add_assoc]
      rfl

#print axioms tailSet
#print axioms history
end Wasm.Marks
