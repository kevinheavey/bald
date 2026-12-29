import DriverRepeatRefusalDisk
import DriverRepeatOffersRows

/-! Both occurrences of the provider on any disk in the repeated scope.
Only use the expansion prefix. In particular there is no dependency on
DriverScopeJoin.Execution.gates or a successful binding. -/
namespace LinkReference.Equivalence.DriverRepeatOffers
open DriverProductionRoot DriverProductionObserve DriverRepeatRefusal
open Relr.Elf.Objects (FileInfo readInfoAs)
open LinkShared (second)
open LinkRoutes (Types Calls)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def directlyNumbered (b : ByteArray) : Bool :=
  match readInfoAs 8 1 b with
  | .error _ => false
  | .ok f => f.symbols.all fun z => z.sect < 0xff00

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem provider : ∃ f, readInfoAs 8 1 second = .ok f ∧ Direct f := by
  have h : directlyNumbered second = true := by decide +kernel
  unfold directlyNumbered at h
  split at h
  · contradiction
  · rename_i f eq
    exact ⟨f,eq,fun _ _ row _ =>
      of_decide_eq_true (Array.all_eq_true'.mp h _ (Array.mem_of_getElem? row))⟩

private theorem ordinary : Ordinary SystemExample.b := by
  intro j pos lt
  change j < 2 at lt
  have : j = 1 := by omega
  subst j
  refine ⟨by decide +kernel,?_⟩
  simp [SystemLink.ObjectFile.loses,show SystemExample.b.symbols[1]!.location = .inside 1 from rfl]
  rfl

variable {T : Types} {front : Front T} {fs : CoreLink.Files} {x : T.Settings}
  {raw : Inputs T.Object} {project : T.Object → Fields}

/-- Take the projections from the actual return of the indexed worker.
The FileInfo is fixed by the old ELF reader, independently of the summary. -/
def Readers (front : Front T) (x : T.Settings) (project : T.Object → Fields) : Prop :=
  ∀ i (lt : i < paths.length) u, front.eager x i paths[i] second = some u →
    ∀ f, readInfoAs 8 1 second = .ok f → ReadsFields (project u) f

private theorem source (disk : DriverScopeDisk.Reads fs .repeated)
    (i : Nat) (lt : i < paths.length) : fs.read paths[i] = some second := by
  match i with
  | 0 => exact disk.readA
  | 1 => exact disk.readB
  | i+2 => simp [paths] at lt; omega

theorem rows (disk : DriverScopeDisk.Reads fs .repeated)
    (batch : expand front fs x paths = some raw) (readers : Readers front x project) :
    ∀ (i : Nat) (u : Raw T.Object) (obj : SystemLink.ObjectFile),
      raw[i]? = some u → SystemLink.ObjectFile.read u.path u.bytes = .ok obj →
      offers (project u.object) = (obj.summary {}).offers.toList := by
  intro i u obj atU read
  obtain ⟨len,each⟩ := expand_iff.mp batch
  have lt := (List.getElem?_eq_some_iff.mp atU).1
  rw [len] at lt
  obtain ⟨b,v,src,eager,get⟩ := each i lt
  cases Option.some.inj ((source disk i lt).symm.trans src)
  cases Option.some.inj (get.symm.trans atU)
  obtain ⟨f,parsed,direct⟩ := provider
  have fields := readers i lt v eager f parsed
  refine fromFields read ?_ ?_ parsed direct fields
  all_goals
    match i with
    | 0 =>
      cases Except.ok.inj (DriverGnuDomain.Clash.read_a.symm.trans read)
      first | rfl | exact ordinary
    | 1 =>
      cases Except.ok.inj (SystemExample.read_b.symm.trans read)
      first | rfl | exact ordinary
    | i+2 => simp [paths] at lt; omega

/-- A concrete projection for the object-buffer contract. The error arm
cannot be reached on either worker result. No reference summary is read. -/
def decode (b : ByteArray) : Fields :=
  match readInfoAs 8 1 b with
  | .ok f => table f
  | .error _ => ⟨0,fun _ => [],fun _ => 0,fun _ => 0⟩

theorem bufferReaders {bytes : T.Object → ByteArray}
    (disk : DriverScopeDisk.Reads fs .repeated) (reads : Reads front fs x bytes) :
    Readers front x (decode ∘ bytes) := by
  intro i lt u eager f parsed
  obtain ⟨v,got,data⟩ := reads.eager i lt second (source disk i lt)
  cases Option.some.inj (got.symm.trans eager)
  simp only [Function.comp_apply,data,decode,parsed]
  exact tableReads f

/-- Order at the shard input, independently of whether the shard ever
finishes. Equal input buffers still produce two distinct file indices. -/
theorem visits (disk : DriverScopeDisk.Reads fs .repeated)
    (batch : expand front fs x paths = some raw) (readers : Readers front x project)
    {us : List T.Object} (loaded : us = raw.map Raw.object) :
    (us.zipIdx.flatMap fun (u,i) => regular "f" i (offers (project u))) =
      [⟨0,1,false⟩,⟨1,1,false⟩] := by
  obtain ⟨len,each⟩ := expand_iff.mp batch
  have get : ∀ i (lt : i < paths.length), ∃ u, raw[i]? = some ⟨paths[i],second,u⟩ := by
    intro i lt
    obtain ⟨b,u,src,_,pos⟩ := each i lt
    cases Option.some.inj ((source disk i lt).symm.trans src)
    exact ⟨u,pos⟩
  obtain ⟨a,left⟩ := get 0 (by decide)
  obtain ⟨b,right⟩ := get 1 (by decide)
  have first := (rows disk batch readers 0 _ _ left DriverGnuDomain.Clash.read_a).trans
    DriverTwicePair.pair_offers.1
  have next := (rows disk batch readers 1 _ _ right SystemExample.read_b).trans
    DriverTwicePair.pair_offers.2
  have pair : us = [a,b] := by
    rw [loaded]
    apply List.ext_getElem?
    rintro (_ | _ | i)
    · rw [List.getElem?_map,left]; rfl
    · rw [List.getElem?_map,right]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_map,len]; simp [paths]),
        List.getElem?_eq_none (by simp)]
  rw [pair]
  change regular "f" 0 (offers (project a)) ++ (regular "f" 1 (offers (project b)) ++ []) = _
  change offers (project a) = _ at first
  change offers (project b) = _ at next
  rw [first,next]
  rfl

variable {ε G P R D L E S : Type} {m : Merge T E S ε} {r : Native T ε G P R D L}
  {g : G} {pop : P} {tail : Calls T}
  {p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop)}
  {format : Row → Bool → E}

/-- The remaining observations of the materializer, resolver and reporter.
Steps consumes exactly the offers computed from the loaded objects. -/
def handoff (disk : DriverScopeDisk.Reads fs .repeated)
    (batch : expand front fs (r.settings g) paths = some raw)
    (loaded : r.objects pop = raw.map Raw.object)
    (readers : Readers front (r.settings g) project)
    (globals : (r.globals pop).toOption = tail.globals (r.settings g) (r.objects pop))
    (comdat : (r.comdat pop).toOption = tail.comdat (r.settings g) (r.objects pop))
    (classify : (r.classify pop).toOption = tail.classify (r.settings g) (r.objects pop) p.dropped)
    (winners : r.winners pop = p.winners)
    (shard : S) (found : shard ∈ m.shards (r.winners pop))
    (start : List E) (info : Meta)
    (flags : ∀ i, i < paths.length → info.flags ⟨i,1,false⟩ &&& 32 = 0)
    (absolute : ∀ (i : Nat) (u : Raw T.Object) (obj : SystemLink.ObjectFile),
      raw[i]? = some u → SystemLink.ObjectFile.read u.path u.bytes = .ok obj →
      ∀ j, j < obj.symbols.size → ∀ weak, info.absolute ⟨i,j,weak⟩ =
        if obj.symbols[j]!.location = .absolute then some obj.symbols[j]!.value else none)
    (steps : Steps info DriverRouteEvidence.Witness.o1.multiple format .undef none
      ((r.objects pop).zipIdx.flatMap fun (u,i) => regular "f" i (offers (project u)))
      start (m.errors shard)) :
    Handoff m r g pop front tail p fs format :=
  ⟨raw,batch,loaded,fun _ u => offers (project u),rows disk batch readers,
    globals,comdat,classify,winners,shard,found,start,info,flags,absolute,steps⟩

#print axioms rows
#print axioms bufferReaders
#print axioms visits
#print axioms handoff
end LinkReference.Equivalence.DriverRepeatOffers
