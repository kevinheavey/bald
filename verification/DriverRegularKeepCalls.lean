import DriverTwicePairModel
import DriverDomainOpen

/-! A model of the direct GNU selection prefix. Settings are supplied by
the caller. The path suffix is read from argv, including repeated names.
The regular winner walk checks collisions only. No later stage is modeled. -/
namespace LinkReference.Equivalence.DriverRegularKeep
open CoreLink LinkRoutes SystemLink DriverGnuDomain DriverTwicePair

abbrev Losses := List (Nat × Std.HashSet Nat)

/-- Retain the extent even for files with no group signatures. -/
def compete : Std.HashSet String → List ObjectFile → Losses
  | _, [] => []
  | seen, u :: us =>
    let step := Choosing.compete seen u.comdats
    (u.sections.size,step.2) :: compete step.1 us

def kept (ds : Losses) (f n : Nat) : Bool :=
  ds[f]?.any fun (size,lost) => n < size && !lost.contains n

def types : Between :=
  ⟨Options,List String,String × ByteArray,ObjectFile,Losses,Rows,Unit,String → Walk,
    String → Walk,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

def calls (o : Options) (strip : Bool) : Calls types.types where
  openInputs _ xs :=
    let pre := argv strip []
    if xs.take pre.length = pre then some (o,xs.drop pre.length) else none
  select fs _ paths := paths.mapM fun p => (fs.read p).map (p,·)
  parse := Model.parse
  comdat _ us := some (compete {} us)
  globals _ us := some (rows us)
  winners x _ _ rs := walk x.multiple rs
  bind _ us _ w := if clean (rows us) w then some w else none
  collects x := x.gc
  kept := kept
  edges _ _ := none
  overlaps _ _ _ := false
  markEarly _ _ _ _ _ := ()
  drain _ _ := ()
  finishMarks _ _ _ _ _ := none
  collect _ _ _ _ _ := none
  classify _ _ _ := none
  undefined _ _ _ _ := none
  bin _ _ _ _ := none
  references _ _ _ _ := none
  scan _ _ _ _ _ _ := none
  place _ _ _ _ _ := none
  shape _ _ _ _ _ _ := none
  frames _ _ _ _ _ := none
  assign _ _ _ _ _ := none
  first := ()
  next _ _ _ _ _ := none
  count _ := 0
  sizes _ := []
  sections _ := ()
  extent _ _ _ _ _ := none
  contents _ _ _ _ _ := none
  dynamic _ _ _ _ _ := none
  unwind _ _ _ _ _ := none
  tables _ _ _ _ _ := none
  headers _ _ _ _ _ := none
  identify _ _ := none

abbrev Run := LinkRoutes.Program types.types

variable {fs : Files} {o : Options} {strip : Bool} {paths : List String} {us : List ObjectFile}

theorem command (fs : Files) (o : Options) (strip : Bool) (paths : List String) :
    Ideal.command (calls o strip) fs (argv strip paths) = some (o,paths) := by
  have eq : argv strip paths = argv strip [] ++ paths := by simp [argv]
  rw [eq]
  change (if (argv strip [] ++ paths).take (argv strip []).length = argv strip [] then
    some (o,(argv strip [] ++ paths).drop (argv strip []).length) else none) = _
  simp

def Read (fs : Files) (u : ObjectFile) : Prop :=
  u.path ≠ "<common>" ∧ fs.read u.path = some u.bytes ∧
    regular u.bytes = true ∧ ObjectFile.read u.path u.bytes = .ok u

private theorem batch {bs : List (String × ByteArray)}
    (direct : ∀ p ∈ paths, Direct fs p)
    (raw : paths.mapM (fun p => (fs.read p).map (p,·)) = some bs)
    (parsed : bs.mapM Model.parse = some us) :
    us.map ObjectFile.path = paths ∧ ∀ u ∈ us, Read fs u := by
  induction paths generalizing bs us with
  | nil =>
    cases raw
    cases parsed
    exact ⟨rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨good,_,_,b,disk,small⟩ := direct p List.mem_cons_self
    simp only [List.mapM_cons,disk,Option.map_some,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at raw
    obtain ⟨tail,rest,rfl⟩ := raw
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.pure_def,
      Option.bind_eq_some_iff,Option.some.injEq] at parsed
    obtain ⟨u,one,more,many,rfl⟩ := parsed
    have read : ObjectFile.read p b = .ok u := by
      change (ObjectFile.read p b).toOption = some u at one
      cases h : ObjectFile.read p b <;> simp [h,Except.toOption] at one
      rw [one]
    obtain ⟨name,bytes⟩ := ObjectFile.read_bytes read
    obtain ⟨names,all⟩ := ih (fun q h => direct q (List.mem_cons_of_mem _ h)) rest many
    refine ⟨by rw [List.map_cons,name,names],?_⟩
    intro v mem
    rcases List.mem_cons.mp mem with rfl | h
    · unfold Read
      rw [name,bytes]
      refine ⟨?_,disk,small,read⟩
      intro bad
      rw [bad] at good
      exact (by decide +kernel : path "<common>" ≠ true) good
    · exact all v h

theorem reads (domain : Domain fs (argv strip paths))
    (parsed : Ideal.objects (calls o strip) fs (argv strip paths) = some us) :
    us.map ObjectFile.path = paths ∧ ∀ u ∈ us, Read fs u := by
  simp only [Ideal.objects,Ideal.raw,command] at parsed
  change ((paths.mapM fun p => (fs.read p).map (p,·)).bind
    fun bs => bs.mapM Model.parse) = some us at parsed
  rw [Option.bind_eq_some_iff] at parsed
  obtain ⟨bs,raw,ok⟩ := parsed
  exact batch (DriverDomainOpen.directOfDomain domain) raw ok

theorem binding (parsed : Ideal.objects (calls o strip) fs (argv strip paths) = some us) :
    Ideal.binding (calls o strip) fs (argv strip paths) =
      if clean (rows us) (walk o.multiple (rows us)) then some (walk o.multiple (rows us)) else none := by
  unfold Ideal.binding Ideal.winners Ideal.shards Ideal.dropped
  rw [command,parsed]
  rfl

/-- Binding still has to succeed. Neither the edge builder nor any
root or closure computation contributes to this branch. -/
theorem route (parsed : Ideal.objects (calls o strip) fs (argv strip paths) = some us)
    (off : o.gc = false) :
    Ideal.dropped (calls o strip) fs (argv strip paths) = some (compete {} us) ∧
    Ideal.live (calls o strip) fs (argv strip paths) =
      if clean (rows us) (walk o.multiple (rows us)) then some (kept (compete {} us)) else none := by
  have drop : Ideal.dropped (calls o strip) fs (argv strip paths) = some (compete {} us) := by
    simp only [Ideal.dropped,command,parsed]
    rfl
  refine ⟨drop,?_⟩
  simp only [Ideal.live,command,parsed,drop,binding parsed]
  split
  · change (if o.gc then _ else some (kept (compete {} us))) = _
    rw [off,ite_eq_right Bool.false_ne_true]
  · rfl

theorem selectedRun (parsed : Ideal.objects (calls o strip) fs (argv strip paths) = some us)
    (off : o.gc = false) (good : clean (rows us) (walk o.multiple (rows us)) = true) :
    (driven (calls o strip)).select fs (argv strip paths) =
      some ⟨o,us,walk o.multiple (rows us),(calls o strip).kept (compete {} us)⟩ := by
  have live := (route parsed off).2
  have bound := binding parsed
  rw [ite_eq_left good] at live bound
  exact LinkRoutes.program (command fs o strip paths) parsed bound live

private theorem blank (none : ∀ u ∈ us, u.comdats = []) (seen : Std.HashSet String) :
    compete seen us = us.map fun u => (u.sections.size,{}) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [compete,none u List.mem_cons_self,List.map_cons]
    exact congrArg (List.cons (u.sections.size,{})) (ih (fun v h => none v (List.mem_cons_of_mem _ h)))

theorem kept_iff {r : Resolved} (files : r.files = us.toArray)
    (none : ∀ u ∈ us, u.comdats = []) (f n : Nat) :
    (calls o strip).kept (compete {} us) f n = true ↔ Live.Place r f n := by
  change kept _ _ _ = true ↔ _
  rw [kept,blank none,List.getElem?_map,Live.Place,files]
  by_cases h : f < us.length
  · simp [h,getElem!_pos]
  · simp [h]

#print axioms reads
#print axioms route
#print axioms selectedRun
#print axioms kept_iff
end LinkReference.Equivalence.DriverRegularKeep
