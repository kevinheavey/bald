import DriverBaseIndex
import DriverNoGrowPair
import DriverProductionObserveCalls

/-! Address coverage for the stripped GNU PC32 writer. Keep the result type
of the native decoder abstract so its error and absent cases need no
dummy output id. Storage is indexed before filtering empty hosts. -/
namespace LinkReference.Equivalence.DriverImageListed
open SystemLink.Meaning SystemLink.Stages DriverBaseIndex
open DriverPositiveExample

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {α β : Type}

/-- Exactly the conjunction returned by DriverPcToPlaced.six, with
the three successful decoder results as parameters. -/
def Six (read : Nat → Nat → Option (α × Nat)) (t d z : α) : Prop :=
  read 0 1 = some (t,0) ∧ read 0 3 = some (d,0) ∧ read 0 4 = some (z,0) ∧
  read 1 1 = some (t,8) ∧ read 1 2 = some (d,1) ∧ read 1 3 = some (z,0)

def keys (p : Selection) := (List.range p.atoms.size).map (key p)

/-- Consult the physical section slot for each retained input. In
particular a missing placement is different from an offset of zero. -/
def rows (p : Selection) (read : Nat → Nat → Option (α × Nat))
    (number : α → Option Nat) (outputs : List β) (addr : β → Nat) : List (Nat × Nat) :=
  (keys p).zipIdx.filterMap fun (s,i) => do
    let (target,off) ← read s.1 s.2
    let id ← number target
    let host ← outputs[id]?
    return (i,addr host + off)

variable {extra : List Section} {read : Nat → Nat → Option (α × Nat)}
  {t d z : α} {number : α → Option Nat} {outputs : List β}

theorem retained (allowed : PC.program.allows extra = true) :
    keys (PC.program.grown extra) =
      DriverNoGrowPair.allocated #[PC.a,SystemExample.b] := by
  have h := DriverNoGrowPair.unchanged {}
  rw [Selection.allows_nil allowed DriverNoGrowPair.selection.off,← h.1,h.2.1,
    DriverNoGrowPair.positions]
  kernel_rfl

/-- In particular the two BSS entries are separately indexed even
though they share their address. No relation between addresses needed. -/
def sixRows (a b c : Nat) : List (Nat × Nat) :=
  [(0,a),(1,b),(2,c),(3,a+8),(4,b+1),(5,c)]

theorem exactRows (allowed : PC.program.allows extra = true)
    (six : Six read t d z) (ht : number t = some 0) (hd : number d = some 1)
    (hz : number z = some 2) (size : outputs.length = 3) (addr : β → Nat) :
    rows (PC.program.grown extra) read number outputs addr =
      sixRows (addr outputs[0]) (addr outputs[1]) (addr outputs[2]) := by
  obtain ⟨r,s,u,v,w,y⟩ := six
  rw [rows,retained allowed,DriverNoGrowPair.positions]
  simp [r,s,u,v,w,y,ht,hd,hz,sixRows,
    List.getElem?_eq_getElem (show 0 < outputs.length by omega),
    List.getElem?_eq_getElem (show 1 < outputs.length by omega),
    List.getElem?_eq_getElem (show 2 < outputs.length by omega)]

theorem indexed (allowed : PC.program.allows extra = true) (a b c : Nat) :
    Indexed (PC.program.grown extra) (sixRows a b c) := by
  have k := (retained allowed).trans DriverNoGrowPair.positions
  have size := congrArg List.length k
  simp only [keys,List.length_map,List.length_range] at size
  refine ⟨?_,?_,?_⟩
  · change (keys _).Nodup
    rw [k]
    decide
  · change [0,1,2,3,4,5].Nodup
    decide
  · intro x mem
    rw [size]
    simp only [sixRows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private theorem ordered (c : Case) :
    c.present.Pairwise fun x y => x.1 < y.1 := by
  unfold Case.present
  rw [List.pairwise_filterMap]
  refine List.pairwise_lt_range.imp fun {i j} lt s hs u hu => ?_
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hu
  exact lt

/-- The actual address field and the whole ordered list it counts.
Installing the map preserves startup and all unrelated choices. -/
theorem covered (allowed : PC.program.allows extra = true)
    (six : Six read t d z) (ht : number t = some 0) (hd : number d = some 1)
    (hz : number z = some 2) (size : outputs.length = 3) (addr : β → Nat)
    (w : SystemLink.Meaning.Places) (f : File) :
    let p := PC.program.grown extra
    let rs := rows p read number outputs addr
    let c := Case.mk p (install p rs w) f
    c.listed = true ∧ c.present = rs ∧ rs.map Prod.fst = List.range p.atoms.size ∧
    ∀ s a, c.places.base[s]? = some a ↔ ∃ i, (i,a) ∈ rs ∧ key p i = s := by
  dsimp only
  rw [exactRows allowed six ht hd hz size addr]
  have h := indexed allowed (addr outputs[0]) (addr outputs[1]) (addr outputs[2])
  refine ⟨listed h (.refl _),?_,?_,h.lookup⟩
  · apply List.Perm.eq_of_pairwise (le := fun x y => x.1 < y.1)
      (fun _ _ _ _ lt gt => False.elim (Nat.lt_asymm lt gt)) (ordered _) _ (coverage h (.refl _))
    apply (List.pairwise_map (f := Prod.fst) (R := (· < ·))).mp
    exact List.pairwise_lt_range (n := 6)
  · have len := congrArg List.length ((retained allowed).trans DriverNoGrowPair.positions)
    simp only [keys,List.length_map,List.length_range] at len
    rw [len]
    rfl

open LinkRoutes DriverProductionObserve

variable {T : Types} {ε G P R D L : Type} {calls : Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {prep : DriverProductionObserve.Prepared calls x us} {a : R} {post : D}

/-- Project the reads from the sections passed to the content writer
and the hosts from its assigned addresses. The remaining native bridge
must identify those projections with DriverPcToPlaced.read and data.outputs
for the same Placed return. No address or byte from the reference layout. -/
theorem writer (o : Output r prep a post)
    (get : T.Sections → Nat → Nat → Option (α × Nat))
    (storage : T.Addresses → List β) (addr : β → Nat)
    (agreement : ∀ file sec, get (calls.sections (r.frames o.native)) file sec = read file sec)
    (six : Six read t d z)
    (ht : number t = some 0) (hd : number d = some 1) (hz : number z = some 2)
    (size : (storage (r.addresses o.native)).length = 3)
    (allowed : PC.program.allows extra = true) (w : SystemLink.Meaning.Places)
    {f : File} (opened : File.open o.jobs.image w.startup = .ok f) :
    let p := PC.program.grown extra
    let rs := rows p (get (calls.sections o.plan.frames)) number (storage o.plan.addresses) addr
    let c := Case.mk p (install p rs w) f
    r.checked post = .ok c.file.bytes ∧ c.listed = true ∧ c.present = rs ∧
    rs.map Prod.fst = List.range p.atoms.size ∧
    ∀ s v, c.places.base[s]? = some v ↔ ∃ i, (i,v) ∈ rs ∧ key p i = s := by
  rw [o.frames] at agreement
  have eq := funext fun file => funext (agreement file)
  rw [o.addresses] at size
  dsimp only
  rw [eq]
  refine ⟨?_,covered allowed six ht hd hz size addr w f⟩
  rw [o.result]
  unfold File.open at opened
  split at opened
  · cases opened
    rfl
  · contradiction

#print axioms retained
#print axioms exactRows
#print axioms covered
#print axioms writer
end LinkReference.Equivalence.DriverImageListed
