import DriverImageListed
import DriverImageRequiredPilot

/-! The two image tests consume one assignment. Relate the indexed
writer list to physical lookups, including queries outside the atoms.
Neither construction needs injectivity of output addresses. -/
namespace LinkReference.Equivalence.DriverPairRows
open SystemLink SystemLink.Meaning SystemLink.Stages DriverBaseIndex
open DriverImageListed DriverImageRequired DriverPositiveExample
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {α β : Type}

def projection (read : Nat → Nat → Option (α × Nat)) (number : α → Option Nat)
    (outputs : List β) (addr : β → Nat) : Rows where
  piece f n := do
    let (target,off) ← read f n
    return (← number target,off)
  output i := outputs[i]?.map addr

private theorem outside (r : Rows) (keep : Nat → Nat → Bool) (s : Section)
    (xs : List Section) (absent : s ∉ xs) : (index (r.address keep) xs)[s]? = none := by
  induction xs with
  | nil => simp [index]
  | cons t ts ih =>
    simp only [List.mem_cons,not_or] at absent
    unfold index at *
    rw [List.foldr_cons]
    cases r.address keep t <;>
      simp [Std.HashMap.getElem?_insert,Ne.symm absent.1,ih absent.2]

/-- Even if some reads fail, the successful rows have the same keys
and values in both indices. Missing decoder results never become zero. -/
theorem lookup {p : Selection} {read : Nat → Nat → Option (α × Nat)}
    {number : α → Option Nat} {outputs : List β} {addr : β → Nat}
    (h : Indexed p (rows p read number outputs addr)) (w : Meaning.Places) (s : Section) :
    let r := projection read number outputs addr
    let keep := fun (_ _ : Nat) => true
    (install p (rows p read number outputs addr) w).base[s]? =
      (r.install keep p w).base[s]? := by
  intro r keep
  have iff (v : Nat) :
      (install p (rows p read number outputs addr) w).base[s]? = some v ↔
        s ∈ keys p ∧ r.address keep s = some v := by
    simp only [install,h.lookup]
    have eq : rows p read number outputs addr = (keys p).zipIdx.filterMap fun (t,i) =>
        (r.address keep t).map (i,·) := by
      unfold rows
      congr 1
      funext ⟨t,i⟩
      simp [r,keep,projection,Rows.address,guard,Option.map_eq_bind,Option.bind_assoc]
    rw [eq]
    constructor
    · rintro ⟨i,mem,rfl⟩
      obtain ⟨⟨t,j⟩,atRow,hit⟩ := List.mem_filterMap.mp mem
      obtain ⟨_,value,pair⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      have get : (keys p)[j]? = some t := List.mem_zipIdx_iff_getElem?.mp atRow
      have lt : j < p.atoms.size := by
        simpa [keys] using (List.getElem?_eq_some_iff.mp get).choose
      have member := List.mem_of_getElem? get
      rw [keys,List.getElem?_map,List.getElem?_range lt,Option.map_some] at get
      cases Option.some.inj get
      exact ⟨member,value⟩
    · rintro ⟨mem,hit⟩
      obtain ⟨i,lt,rfl⟩ := List.mem_map.mp mem
      refine ⟨i,List.mem_filterMap.mpr ⟨(key p i,i),List.mem_zipIdx_iff_getElem?.mpr ?_,?_⟩,rfl⟩
      · rw [keys,List.getElem?_map,List.getElem?_range (List.mem_range.mp lt)]
        rfl
      · exact Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩
  by_cases mem : s ∈ p.atoms.toList.map (fun a => (a.file,a.data.index))
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    have hit := Array.mem_toList_iff.mp ha
    rw [placed r keep w hit]
    have inside : (a.file,a.data.index) ∈ keys p := by
      obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp hit
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,by rw [key,getElem!_pos p.atoms i lt]⟩
    exact Option.ext fun v => (iff v).trans (and_iff_right inside)
  · rw [Rows.install]
    dsimp only
    rw [outside r keep s _ mem]
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro v found
    obtain ⟨i,lt,rfl⟩ := List.mem_map.mp ((iff v).mp found).1
    have bound := List.mem_range.mp lt
    apply mem
    exact List.mem_map.mpr ⟨p.atoms[i],Array.mem_toList_iff.mpr (Array.getElem_mem bound),
      by rw [key,getElem!_pos p.atoms i bound]⟩

abbrev Deliveries (α : Type) := List (Nat × Nat × α)
abbrev Read := Nat → Nat → Option (Nat × Nat)

def positions (xs : Deliveries α) : List Section := xs.map fun (f,j,_) => (f,j)

/-- Precisely the projection of DriverPcSerial.Produced.places. The
payload is the classifier item, not an atom or a reference address. -/
def Returned (xs : Deliveries α) (place : Read) : Prop :=
  xs.map (fun (f,j,_) => (f,j,place f j)) =
    [(0,1,some (0,0)),(0,3,some (1,0)),(0,4,some (2,0)),
     (1,1,some (0,8)),(1,2,some (1,1)),(1,3,some (2,0))]

/-- Independently traverse the native vector. Lose the entire result
on a missing slot or host, including either zero-sized contribution. -/
def assigned (xs : Deliveries α) (place : Read) (hosts : List β) (addr : β → Nat) :=
  (positions xs).zipIdx.mapM fun (s,i) => do
    let (id,off) ← place s.1 s.2
    let host ← hosts[id]?
    return (i,addr host + off)

variable {xs : Deliveries α} {place : Read} {extra : List Section}

theorem Returned.order (h : Returned xs place) (ok : PC.program.allows extra = true) :
    keys (PC.program.grown extra) = positions xs ∧ Six place 0 1 2 := by
  unfold Returned at h
  have ps : positions xs = [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by
    have m := congrArg (List.map fun (f,j,_) => (f,j)) h
    rw [List.map_map] at m
    exact m
  refine ⟨(retained ok).trans (DriverNoGrowPair.positions.trans ps.symm),?_⟩
  have eq : (positions xs).map (fun s => (s.1,s.2,place s.1 s.2)) =
      xs.map (fun (f,j,_) => (f,j,place f j)) := by rw [positions,List.map_map]; rfl
  rw [← eq] at h
  rw [ps] at h
  simpa [Six] using h

theorem Returned.assigned_eq (h : Returned xs place) (ok : PC.program.allows extra = true)
    {hosts : List β} (size : hosts.length = 3) (addr : β → Nat) :
    assigned xs place hosts addr =
      some (rows (PC.program.grown extra) place some hosts addr) := by
  obtain ⟨order,six⟩ := h.order ok
  rw [assigned,← order,retained ok,DriverNoGrowPair.positions,
    exactRows ok six (number := some) rfl rfl rfl size addr]
  obtain ⟨a,b,c,d,e,f⟩ := six
  simp [a,b,c,d,e,f,sixRows,List.mapM_cons,
    List.getElem?_eq_getElem (show 0 < hosts.length by omega),
    List.getElem?_eq_getElem (show 1 < hosts.length by omega),
    List.getElem?_eq_getElem (show 2 < hosts.length by omega)]

/-- The placement bridge can be used before any bytes are written.
Every query agrees, even for headers the classifier skipped. -/
theorem Returned.shared (h : Returned xs place) (ok : PC.program.allows extra = true)
    {hosts : List β} (size : hosts.length = 3) (addr : β → Nat)
    {keep : Nat → Nat → Bool} (allKept : keep = fun _ _ => true) (w : Meaning.Places) :
    let p := PC.program.grown extra
    let rs := rows p place some hosts addr
    let r := projection place some hosts addr
    let places := install p rs w
    (∀ s : Section, places.base[s]? = (r.install keep p w).base[s]?) ∧
    (∀ atom ∈ p.atoms, places.base[((atom.file,atom.data.index) : Section)]? =
      r.address keep (atom.file,atom.data.index)) := by
  intro p rs r places
  have ix : Indexed p rs := by
    unfold rs p
    rw [exactRows ok (h.order ok).2 (number := some) rfl rfl rfl size addr]
    exact indexed ok _ _ _
  have same (s : Section) : places.base[s]? = (r.install keep p w).base[s]? := by
    rw [allKept]
    exact lookup ix w s
  exact ⟨same,fun atom mem => (same _).trans (placed r keep w mem)⟩

open DriverProductionObserve (Native Output)
open DriverProductionRoot (Front calls)
open DriverScopeJoin (Execution Caller)
open DriverComdatPrep (Projection table)
open DriverFreshExits (argv)

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {n : Native T ε G P R D L}
  {u : Caller n} {front : Front T} {t : LinkRoutes.Calls T} {fs : CoreLink.Files}
  {q : Projection T ε} (e : Execution u front (table q t) fs) {a : R} {d : D}

/-- The two selected objects, the post-diagnosis writer and the opened
file belong to the same caller. The classifier deliveries, slots and assigned hosts
are projections of its return, with no separate lookup function. -/
theorem production (reads : DriverScopeDisk.Reads fs .caller)
    (seen : Extracts q front fs (n.settings e.g)) (bound : n.bind e.pop = .ok a)
    (checked : n.diagnose e.pop a = .ok d) (o : Output n e.prep a d)
    (vector : T.Sections → Deliveries α) (get : T.Sections → Read)
    (storage : T.Addresses → List β) (addr : β → Nat)
    (returned : Returned (vector (t.sections (n.frames o.native))) (get (t.sections (n.frames o.native))))
    (ok : PC.program.allows extra = true)
    (size : (storage (n.addresses o.native)).length = 3)
    (w : Meaning.Places) (start : Nat) (empty : w.startup = some (start,start))
    (headers : DriverOpenStatic.Headers o.jobs.image) :
    let xs := vector (t.sections o.plan.frames)
    let place := get (t.sections o.plan.frames)
    let hosts := storage o.plan.addresses
    let p := PC.program.grown extra
    let rs := rows p place some hosts addr
    let r := projection place some hosts addr
    let places := install p rs w
    AsksSystemFor DriverGnuDomain.inv fs argv PC.program ∧
    u.run fs argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (calls front (table q t)) fs argv = some o.jobs.image ∧
    assigned xs place hosts addr = some rs ∧
    rs.map (fun row => key p row.1) = positions xs ∧
    (∀ s : Section, places.base[s]? = (r.install (n.kept a) p w).base[s]?) ∧
    (∀ atom ∈ p.atoms, places.base[((atom.file,atom.data.index) : Section)]? =
      r.address (n.kept a) (atom.file,atom.data.index)) ∧
    ∃ f, File.open o.jobs.image places.startup = .ok f ∧
      let c := Case.mk p places f
      n.checked d = .ok c.file.bytes ∧ c.listed = true ∧ c.required = true ∧
      c.present = rs ∧
      ∀ s v, c.places.base[s]? = some v ↔ ∃ i, (i,v) ∈ rs ∧ key p i = s := by
  intro xs place hosts p rs r places
  obtain ⟨run,link⟩ := e.image bound checked o
  have asks := DriverScopeDisk.casesOf (xs := argv) ⟨rfl,_,reads⟩
  rw [reads.kind] at asks
  obtain ⟨f,opened,_,_⟩ := headers.opened start
  rw [← empty] at opened
  rw [o.frames] at returned
  obtain ⟨order,six⟩ := returned.order ok
  obtain ⟨bytes,listed,present,ids,find⟩ := DriverImageListed.writer o
    get storage addr (by rw [o.frames]; intros; rfl)
    six (number := some) rfl rfl rfl size ok w opened
  rw [o.addresses] at size
  obtain ⟨same,atAtom⟩ := returned.shared ok size addr (mask e reads seen bound) w
  refine ⟨asks.1,run,link,returned.assigned_eq ok size addr,?_,same,atAtom,
    f,opened,bytes,listed,required ok _ _,present,find⟩
  change rs.map (fun row => key p row.1) = positions xs
  have ord : keys p = positions xs := order
  have full : rs.map Prod.fst = List.range p.atoms.size := ids
  rw [← ord,keys,← full,List.map_map]
  rfl

#print axioms lookup
#print axioms Returned.order
#print axioms Returned.assigned_eq
#print axioms Returned.shared
#print axioms production
end LinkReference.Equivalence.DriverPairRows
