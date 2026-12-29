import DriverRepeatRefusal
import DriverProductionObserveInput
import DriverScopeDisk
import DriverTwicePair

/-! The repeated provider stops before DriverRefusalJob.native's successful
bind premise. In particular changing the diagnostic job, its tables or
any subsequent continuation cannot mask this error. Use the Entry proved
by DriverRefusalDisk.entry for the two caller fields. -/
namespace LinkReference.Equivalence.DriverRepeatRefusal
open DriverProductionObserve DriverProductionRoot DriverMergeErrorExtract
open DriverFreshExits (argv)
open DriverGnuDomain (inv)
open LinkRoutes (Types Calls)
open CoreLink (Files Offer)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Only the regular definitions of the queried name in this file. -/
def regular (name : String) (file : Nat) (os : List (Offer SystemLink.Claim)) : List Row :=
  os.filterMap fun o =>
    match o.claim with
    | .regular weak => if o.name = name then some ⟨file,o.symbol,weak⟩ else none
    | _ => none

variable {T : Types} {ε G P R D L E S : Type} {fs : Files}

/-- Local projections from the same winner used by both bind calls.
The shard and error types can retain the entire native records. -/
structure Merge (T : Types) (E S ε : Type) where
  initial : T.Winners → List E
  shards : T.Winners → List S
  errors : S → List E
  sort : T.Settings → List T.Object → T.Dropped → T.Winners → Permute E
  extra : T.Settings → List T.Object → T.Dropped → T.Winners → List E
  render : List E → Bool → ε

variable (m : Merge T E S ε) (r : Native T ε G P R D L) (g : G) (pop : P)
  (front : Front T) (tail : Calls T)
  (p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop))

def Merge.table (later : Calls T) : Calls T :=
  { later with
    bind := fun x us d =>
      projectedBind (m.sort x us d) m.initial m.shards m.errors
        (fun w => some (m.extra x us d w)) (later.bind x us d) }

def Merge.bind : Except ε R :=
  (r.comdat pop).bind fun d =>
    let x := r.settings g
    let us := r.objects pop
    let w := r.winners pop
    match resolve_finish (m.sort x us d w) (m.initial w) ((m.shards w).map m.errors)
        (m.extra x us d w) with
    | some (lld,sent) => .error (m.render sent lld)
    | none => r.bind pop

/-- Install the strict finish call, retaining the original clean path.
The outer caller replaces run and expanded, as in DriverDriveSites.project. -/
def native (run : Files → List String → Except ε ByteArray) (expanded : G → Except ε ByteArray) :
    Native T ε G P R D L :=
  { r with run, expanded, bind := m.bind r g
           finish := fun z => (m.bind r g z).bind (r.bound z) }

def prepared :
    DriverProductionObserve.Prepared (calls front (m.table tail)) (r.settings g) (r.objects pop) :=
  ⟨p.shards,p.dropped,p.classes,p.globals,p.comdat,p.classify,p.off,p.ordinary⟩

/-- Handoff of the eager reads, surviving rows and per-name shard steps.
The shard trace supplies local updates before either bind result. -/
structure Handoff (fs : Files) (format : Row → Bool → E) where
  raw : Inputs T.Object
  batch : expand front fs (r.settings g) paths = some raw
  loaded : r.objects pop = raw.map Raw.object
  offers : Nat → T.Object → List (Offer SystemLink.Claim)
  rows : ∀ i u obj, raw[i]? = some u → SystemLink.ObjectFile.read u.path u.bytes = .ok obj →
    offers i u.object = (obj.summary {}).offers.toList
  globals : (r.globals pop).toOption = tail.globals (r.settings g) (r.objects pop)
  comdat : (r.comdat pop).toOption = tail.comdat (r.settings g) (r.objects pop)
  classify : (r.classify pop).toOption = tail.classify (r.settings g) (r.objects pop) p.dropped
  winners : r.winners pop = p.winners
  shard : S
  found : shard ∈ m.shards (r.winners pop)
  start : List E
  info : Meta
  flags : ∀ i, i < paths.length → info.flags ⟨i,1,false⟩ &&& 32 = 0
  absolute : ∀ i u obj, raw[i]? = some u → SystemLink.ObjectFile.read u.path u.bytes = .ok obj →
    ∀ j, j < obj.symbols.size → ∀ weak, info.absolute ⟨i,j,weak⟩ =
      if obj.symbols[j]!.location = .absolute then some obj.symbols[j]!.value else none
  steps : Steps info DriverRouteEvidence.Witness.o1.multiple format .undef none
    ((r.objects pop).zipIdx.flatMap fun (u,i) => regular "f" i (offers i u)) start (m.errors shard)

variable {format : Row → Bool → E}

/-- Recover two distinct file indices even though the byte arrays,
symbol indices and names coincide. -/
theorem visits (disk : DriverScopeDisk.Reads fs .repeated)
    (h : Handoff m r g pop front tail p fs format) :
    Steps h.info false format .undef none [⟨0,1,false⟩,⟨1,1,false⟩] h.start (m.errors h.shard) ∧
    h.info.absolute ⟨1,1,false⟩ = none := by
  have raw := expand_iff.mp h.batch
  obtain ⟨a,u,ha,_,left⟩ := raw.2 0 (by decide)
  obtain ⟨b,v,hb,_,right⟩ := raw.2 1 (by decide)
  have one := Option.some.inj (ha.symm.trans disk.readA)
  have two := Option.some.inj (hb.symm.trans disk.readB)
  subst a b
  have first := (h.rows 0 _ _ left DriverGnuDomain.Clash.read_a).trans DriverTwicePair.pair_offers.1
  have second := (h.rows 1 _ _ right SystemExample.read_b).trans DriverTwicePair.pair_offers.2
  have objs : r.objects pop = [u,v] := by
    rw [h.loaded]
    apply List.ext_getElem?
    rintro (_ | _ | i)
    · rw [List.getElem?_map,left]; rfl
    · rw [List.getElem?_map,right]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_map,raw.1]; simp [paths]),
        List.getElem?_eq_none (by simp)]
  have steps := h.steps
  rw [objs,DriverTwicePair.ordinary.2.2.2.2] at steps
  change Steps h.info false format .undef none
    (regular "f" 0 (h.offers 0 u) ++ (regular "f" 1 (h.offers 1 v) ++ [])) _ _ at steps
  rw [first,second] at steps
  refine ⟨steps,?_⟩
  exact h.absolute 1 _ _ right SystemExample.read_b 1 (by decide) false

private theorem ok {X : Type} {v : Except ε X} {a} (eq : v.toOption = some a) : v = .ok a := by
  cases v with
  | error => cases eq
  | ok => exact congrArg Except.ok (Option.some.inj eq)

open DriverRouteEvidence.Witness (o1 agreed_is)
open DriverGnuDomain.Clash (choice chosen_is choice_is)
open LinkEvaluate (go_is)
/-- The permissive pass witnesses a clash on this disk. The actual
visit policy remains strict. No reference program is required. -/
theorem clash (reads : DriverScopeDisk.Reads fs .repeated) : ClashesFor inv fs argv := by
  have chosenPair : SystemLink.Request.choose {SystemLink.request o1 with multiple := true}
      (SystemLink.supplied o1 DriverGnuDomain.Clash.inputs) = .ok choice := by
    rw [chosen_is,← choice_is]
    rfl
  exact .twice reads.hands ((go_is _ _).symm.trans reads.opened) (by rw [agreed_is]; rfl)
    DriverTwicePair.ordinary.2.2.2.1 DriverTwicePair.ordinary.2.2.2.2 chosenPair DriverTwicePair.twice.clash

/-- Both premises of DriverRefusalDisk.clash and its exact native
result. Only an Entry is required from the script-aware caller. -/
theorem disk (disk : DriverScopeDisk.Reads fs .repeated)
    (h : Handoff m r g pop front tail p fs format)
    {run expanded} (entry : Entry (native m r g run expanded) fs argv g pop) :
    let n := native m r g run expanded
    let q := prepared m r g pop front tail p
    referenceFor inv fs argv = none ∧ Gates n pop q ∧
    (m.table tail).bind (n.settings g) (n.objects pop) q.dropped q.winners = none ∧
    ∃ sent, format ⟨1,1,false⟩ false ∈ sent ∧
      sent.Perm (m.initial p.winners ++ (m.shards p.winners).flatMap m.errors ++
        m.extra (r.settings g) (r.objects pop) p.dropped p.winners) ∧
      n.bind pop = .error (m.render sent false) ∧
      n.finish pop = .error (m.render sent false) ∧
      n.run fs argv = .error (m.render sent false) ∧
      ¬ ∃ b, n.bind pop = .ok b := by
  intro n q
  have found := h.found
  rw [h.winners] at found
  obtain ⟨steps,ordinary⟩ := visits m r g pop front tail p disk h
  obtain ⟨stop,sent,report,mem,perm⟩ := delivered (m.sort (r.settings g) (r.objects pop) p.dropped)
    m.initial m.shards m.errors (m.extra (r.settings g) (r.objects pop) p.dropped)
    (tail.bind (r.settings g) (r.objects pop) p.dropped) found steps
    (h.flags 0 (by decide)) (h.flags 1 (by decide)) ordinary
  have drop := ok (h.comdat.trans p.comdat)
  have failed : n.bind pop = .error (m.render sent false) := by
    change m.bind r g pop = _
    simp only [Merge.bind,drop,Except.bind,h.winners,report]
  have done : n.finish pop = .error (m.render sent false) := by
    change (n.bind pop).bind (r.bound pop) = _
    rw [failed]; rfl
  have impossible : ∀ b, n.bind pop = .ok b → False := by
    intro b eq
    rw [failed] at eq
    contradiction
  refine ⟨?_,?_,stop,sent,mem,perm,failed,done,entry.result.trans done,?_⟩
  · exact reference_clashes_for (clash disk)
  · refine ⟨ok (h.globals.trans p.globals),drop,h.winners,ok (h.classify.trans p.classify),
      fun b eq => (impossible b eq).elim,rfl,?_,fun b eq => (impossible b eq).elim,
      fun b eq => (impossible b eq).elim⟩
    rw [failed]
    exact stop
  · exact fun ⟨b,eq⟩ => impossible b eq

/-- The first failed call in the serial table is bind. The job and
tables behind diagnose are arbitrary. No ReachedOutput premise. -/
theorem trace (reads : DriverScopeDisk.Reads fs .repeated)
    (h : Handoff m r g pop front tail p fs format)
    {run expanded} (entry : Entry (native m r g run expanded) fs argv g pop)
    (cmd : front.command fs argv = some (r.settings g,paths)) :
    let c := calls front (m.table tail)
    let n := native m r g run expanded
    Observed c fs argv n pop ∧
      ∃ t, LinkRoutes.Does c serial fs argv (LinkRoutes.start c) bindFailure t ∧
        t.binding = none ∧ t.checked = none := by
  intro c n
  obtain ⟨_,gates,stop,_,_,_,_,_,_,noBind⟩ := disk m r g pop front tail p reads h entry
  let q := prepared m r g pop front tail p
  let s := { LinkRoutes.start c with
    command := some (r.settings g,h.raw), raw := some h.raw,
    objects := some (h.raw.map Raw.object) }
  have opened : LinkRoutes.Does c serial fs argv (LinkRoutes.start c)
      [.call .openInputs true,.call .select true,.call .parse true] s :=
    prefixRun (m.table tail) serial cmd h.batch
  have command : s.command = some (r.settings g,h.raw) := rfl
  have objects : s.objects = some (r.objects pop) := congrArg some h.loaded.symm
  have output : ReachedOutput n pop q := fun b ok => (noBind ⟨b,ok⟩).elim
  exact ⟨DriverProductionObserve.finish entry gates output opened command objects rfl,
    q.ready s,DriverProductionObserve.append
      (DriverProductionObserve.append opened (q.prepare command objects))
      (q.collision command objects stop),rfl,rfl⟩

#print axioms clash
#print axioms trace
#print axioms visits
#print axioms disk
end LinkReference.Equivalence.DriverRepeatRefusal
