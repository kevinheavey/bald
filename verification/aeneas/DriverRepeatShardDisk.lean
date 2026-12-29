import DriverRepeatShard
import DriverRepeatRefusalDisk
import DriverDrainExtract

/-! Transfer the worker at the selected index to the merge input of the
same prepared winner. The per-index change after collection matters even
in strict mode. In particular membership of the raw row would not suffice. -/
namespace LinkReference.Equivalence.DriverRepeatShard
open DriverRepeatRefusal DriverProductionObserve DriverProductionRoot
open LinkRoutes (Types Calls)
open CoreLink (Files Offer)

variable {N G B S E ε K : Type}

section Drain
open DriverDrainExtract

/-- The publication equation used below, specialized to the extracted
strict join. Neither the suffix nor its display limit is constrained. -/
def enrich (empty : Bool) (limit : Nat) (text : Suffix) (i : Nat) (row : ShardOut K) :=
  if empty then row else
    ShardOut.mk (row.errors.mapIdx fun j e => { e with message := e.message ++ text limit i j })

theorem ordered (empty : Bool) (limit : Nat) (text : Suffix) (rows : List (ShardOut K)) :
    (resolve_mid_exclusions (none : Option Unit) empty limit text rows).1.shard_out =
      rows.mapIdx (enrich empty limit text) := by
  rw [strict]
  cases empty
  · rfl
  · apply List.ext_getElem?; intro i
    simp
    cases rows[i]? <;> rfl

end Drain

variable {T : Types} {Group P R D L : Type} {fs : Files}
  (m : Merge T E S ε) (r : Native T ε Group P R D L) (g : Group) (pop : P)
  (front : Front T) (tail : Calls T)
  (p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop))
  {format : Row → Bool → E}

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def symbols (project : T.Object → List SystemLink.InputSymbol) (i : Nat) :=
  ((r.objects pop)[i]?.map project).getD []

def visible (x : SystemLink.InputSymbol) := x.binding != 0

open SystemExample (b)

/-- Only symbol projection is needed here. The two objects can carry
different paths or other native state. -/
theorem sameRow (disk : DriverScopeDisk.Reads fs .repeated)
    (raw : Inputs T.Object) (batch : expand front fs (r.settings g) paths = some raw)
    (loaded : r.objects pop = raw.map Raw.object)
    (project : T.Object → List SystemLink.InputSymbol)
    (aligned : ∀ (i : Nat) (u : Raw T.Object) obj, raw[i]? = some u → SystemLink.ObjectFile.read u.path u.bytes = .ok obj →
      project u.object = obj.symbols.toList) :
    ∃ x, (symbols r pop project 0)[1]? = some x ∧ (symbols r pop project 1)[1]? = some x ∧
      visible x = true ∧ x.name = "f" := by
  have opened := expand_iff.mp batch
  obtain ⟨a,u,ha,_,left⟩ := opened.2 0 (by decide)
  obtain ⟨c,v,hc,_,right⟩ := opened.2 1 (by decide)
  have one := Option.some.inj (ha.symm.trans disk.readA)
  have two := Option.some.inj (hc.symm.trans disk.readB)
  subst a c
  have first := aligned 0 _ _ left DriverGnuDomain.Clash.read_a
  have second := aligned 1 _ _ right SystemExample.read_b
  refine ⟨b.symbols[1]!,?_,?_,?_,?_⟩
  · erw [symbols,loaded,List.getElem?_map,left]
    change (project u)[1]? = _
    rw [show project u = _ from first]
    kernel_rfl
  · erw [symbols,loaded,List.getElem?_map,right]
    change (project v)[1]? = _
    rw [show project v = _ from second]
    kernel_rfl
  · kernel_rfl
  · kernel_rfl

/-- Supply the non-routing fields of Handoff as before. The step proof
now sees both occurrences on the chosen worker, with the actual table ID.
It need not locate that worker in the final merge vector. -/
theorem handoff (w : Join N G B S) (view : ∀ i, Site w i → View K)
    (size : w.numbers.length = 16) (regions : w.regions.length = w.numbers.length)
    (sections : w.sections.length = w.numbers.length)
    (disk : DriverScopeDisk.Reads fs .repeated)
    (project : T.Object → List SystemLink.InputSymbol) (hash : String → Nat) (key : String → K)
    (laws : ∀ q : Site w (hash "f" % 16), Laws (view _ q) (symbols r pop project) visible
      (fun x => hash x.name) (fun x => key x.name) (hash "f" % 16))
    (files : ∀ q : Site w (hash "f" % 16), 2 ≤ (view _ q).files)
    (finish : Nat → S → S) (collected : m.shards p.winners = w.rows.mapIdx finish)
    (raw : Inputs T.Object) (batch : expand front fs (r.settings g) paths = some raw)
    (loaded : r.objects pop = raw.map Raw.object)
    (aligned : ∀ (i : Nat) (u : Raw T.Object) obj, raw[i]? = some u → SystemLink.ObjectFile.read u.path u.bytes = .ok obj →
      project u.object = obj.symbols.toList)
    (offers : Nat → T.Object → List (Offer SystemLink.Claim))
    (rows : ∀ (i : Nat) (u : Raw T.Object) obj, raw[i]? = some u → SystemLink.ObjectFile.read u.path u.bytes = .ok obj →
      offers i u.object = (obj.summary {}).offers.toList)
    (globals : (r.globals pop).toOption = tail.globals (r.settings g) (r.objects pop))
    (comdat : (r.comdat pop).toOption = tail.comdat (r.settings g) (r.objects pop))
    (classify : (r.classify pop).toOption = tail.classify (r.settings g) (r.objects pop) p.dropped)
    (winners : r.winners pop = p.winners)
    (start : List E) (info : Meta)
    (flags : ∀ i, i < paths.length → info.flags ⟨i,1,false⟩ &&& 32 = 0)
    (absolute : ∀ (i : Nat) (u : Raw T.Object) obj, raw[i]? = some u → SystemLink.ObjectFile.read u.path u.bytes = .ok obj →
      ∀ j, j < obj.symbols.size → ∀ weak, info.absolute ⟨i,j,weak⟩ =
        if obj.symbols[j]!.location = .absolute then some obj.symbols[j]!.value else none)
    (steps : ∀ (q : Site w (hash "f" % 16)) (id : Nat), (view _ q).lookup (key "f") = some id →
      Member (view _ q) id 0 1 → Member (view _ q) id 1 1 →
      Steps info DriverRouteEvidence.Witness.o1.multiple format .undef none
        ((r.objects pop).zipIdx.flatMap fun (u,i) => regular "f" i (offers i u)) start
        (m.errors (finish (hash "f" % 16) (q.shard w)))) :
    ∃ h : Handoff m r g pop front tail p fs format,
      (m.shards (r.winners pop))[hash "f" % 16]? = some h.shard ∧
      ∃ q : Site w (hash "f" % 16), ∃ id, h.shard = finish (hash "f" % 16) (q.shard w) ∧
        (view _ q).lookup (key "f") = some id ∧ Member (view _ q) id 0 1 ∧
        Member (view _ q) id 1 1 := by
  obtain ⟨x,left,right,gx,name⟩ := sameRow r g pop front disk raw batch loaded project aligned
  have routed := repeated (hash := fun z => hash z.name) (key := fun z => key z.name)
    (global := visible) (syms := symbols r pop project) w view size regions sections left right gx gx rfl rfl
  dsimp only at routed
  rw [name] at routed
  obtain ⟨q,atQ,id,table,a,other⟩ := routed laws files
  have hit : (m.shards (r.winners pop))[hash "f" % 16]? =
      some (finish (hash "f" % 16) (q.shard w)) := by
    rw [winners,collected]
    simp [atQ]
  exact ⟨⟨raw,batch,loaded,offers,rows,globals,comdat,classify,winners,_,
    List.mem_of_getElem? hit,start,info,flags,absolute,steps q id table a other⟩,hit,
    q,id,rfl,table,a,other⟩

#print axioms ordered
#print axioms sameRow
#print axioms handoff
end LinkReference.Equivalence.DriverRepeatShard
