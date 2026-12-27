import DriverProductionDuplicateWalk
import DriverProductionDuplicateSink
import DriverTwiceBindStages
import BindObjects

/-! From the occurrence-indexed offers used by DriverTwiceBindStages
to the strict GNU call. ShardRuns covers each name with a surviving strong offer.
There is no assumption about observed winners or a successful binding. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProductionDuplicate
open LinkRoutes bald_resolve_walk
open bald_resolve_walk.bald_resolve_types (Global)
open _root_.bald_resolve_shard_state (ShardOut)
open _root_.bald_resolve_shard_state.bald_args_diagnostics (ResolveError)
open private pushed from ShardLists

variable {σ τ ρ : Type} [bald_resolve_walk.Foreign σ] [bald_output_apply_types.Foreign τ]
  [bald_resolve_shard_state.Foreign ρ]

/-- One surviving regular offer at its original file and symbol number.
The symbol bytes come from Parsed. The loss test is the walk's own. -/
def Located (us : List (BaldStage.Parsed τ)) (inputs : Inputs (σ := σ)) (on : bald_resolve_walk.Contents)
    (id f j : Nat) : Prop :=
  ∃ p ∈ places on inputs.files.val.length, p.1 = f ∧ nameAt on p = id ∧
    (on.at_ p.1 p.2).symbol.val = j ∧ f < 2^32 ∧ j < 2^32 ∧
    ∃ u v x, us[f]? = some u ∧ inputs.files.val[f]? = some v ∧ Carried v u.file ∧
      u.file.symbols.val[j]? = some x ∧ x.st_info.val / 16 = 1 ∧
      0 < x.st_shndx.val ∧ x.st_shndx.val < 0xff00 ∧
      lost v (maskOf inputs f) (on.leaves f) j = false

variable {us : List (BaldStage.Parsed τ)} {inputs : Inputs (σ := σ)} {on : bald_resolve_walk.Contents}
  {id f j : Nat}

def position (o : Visit σ) : Nat × Nat :=
  ((show Std.U32 from o.source.file).val,(show Std.U32 from o.source.sym).val)

def strongRows (inputs : Inputs (σ := σ)) (on : bald_resolve_walk.Contents) (id : Nat) : List (Nat × Nat) :=
  ((symbolsOf inputs on (places on inputs.files.val.length) id).filter (·.strong)).map position

theorem Located.member (h : Located us inputs on id f j) : (f,j) ∈ strongRows inputs on id := by
  obtain ⟨p,here,rfl,named,rfl,smallF,smallJ,u,v,x,_,file,same,atX,global,pos,low,alive⟩ := h
  rw [same.symbols,List.getElem?_map,Option.map_eq_some_iff] at atX
  obtain ⟨y,read,rfl⟩ := atX
  change y.st_info.val / 16 = 1 at global
  change 0 < y.st_shndx.val at pos
  change y.st_shndx.val < 0xff00 at low
  let o : Visit σ := look v (maskOf inputs p.1) (on.leaves p.1) p.1 (on.at_ p.1 p.2).symbol.val
  have seen : row inputs on p = some o := by simp [row,file,read,o,look]
  have strong : o.strong = true := by
    have ordinary : y.st_shndx.val ≠ 0xfff2 := by omega
    simp [Visit.strong,Visit.live,o,look,read,alive,global,ordinary,Nat.ne_of_gt pos]
  refine List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨List.mem_filterMap.mpr
    ⟨p,List.mem_filter.mpr ⟨here,by simp [named]⟩,seen⟩,strong⟩,?_⟩
  change ((BitVec.ofNat 32 p.1).toNat,(BitVec.ofNat 32 (on.at_ p.1 p.2).symbol.val).toNat) = _
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt smallF,Nat.mod_eq_of_lt smallJ]

/-- The two returns of the GNU branch of Clashes::report, projected
onto self.errors. R can restrict Clashes to states borrowing these inputs.
The external formatter and places push may fail. A completed unsuppressed
call must have executed Vec.push with ResolveErrorKind::Duplicate. -/
def Clashes {R : Type} (inputs : Inputs (σ := σ)) (hears : Report (σ := σ) R)
    (vector : R → alloc.vec.Vec ResolveError) : Prop :=
  inputs.policy.lld_duplicates = false → ∀ r g f j collision r',
    hears.report r g f j collision = ok r' →
    if suppressed inputs g.def f.val j.val then vector r' = vector r
    else ∃ e : ResolveError, e.kind = .Duplicate ∧ alloc.vec.Vec.push (vector r) e = ok (vector r')

theorem Clashes.reports {R : Type} {hears : Report (σ := σ) R}
    {vector : R → alloc.vec.Vec ResolveError} (h : Clashes inputs hears vector) :
    Reports inputs hears (fun r => (vector r).val.map isDuplicate) := by
  intro gnu r g f j collision r' ran
  have step := h gnu r g f j collision r' ran
  split at step
  · next guard => simp [guard,step]
  · next guard =>
    obtain ⟨e,kind,push⟩ := step
    simp [guard,pushed push,isDuplicate,kind]

/-- One actual returned walk and its entry in resolve_mid.shard_out.
The table and reporter types can be different for different shards. -/
structure Run (inputs : Inputs (σ := σ)) (on : bald_resolve_walk.Contents)
    (shards : List (ShardOut (σ := ρ))) where
  T : Type
  R : Type
  inst : Table (σ := σ) T
  hears : Report (σ := σ) R
  shows : T → Nat → Option (Global (σ := σ))
  Inv : T → Option Nat → List Place → Prop
  Does : Place → Global (σ := σ) → Global (σ := σ) → Prop
  laws : LawfulFor Does inst on shows Inv
  steady : Steady Does inputs on
  regular : Regular inputs on
  few : inputs.files.val.length ≤ 2^32
  strict : inputs.policy.allow_multiple_def = false
  vector : R → alloc.vec.Vec ResolveError
  clashes : Clashes inputs hears vector
  t : T
  inv : Inv t none []
  empty : ∀ n, shows t n = none
  sections : Slice Std.U32
  notes : ShardNotes
  r : R
  out : T × Slice Std.U32 × ShardNotes × R
  ran : walk_shard inst hears inputs t sections notes r = ok out
  index : Nat
  shard : ShardOut (σ := ρ)
  found : shards[index]? = some shard
  sent : kinds shard = publish false ((vector out.2.2.2).val.map isDuplicate)

variable {i : Between} {c : Calls i.types} {x : i.Settings} {objs : List i.Object}
  {d : i.Dropped} {w : i.Winners} {shards : i.Winners → List (ShardOut (σ := ρ))}

theorem bind_none (finish : Finish (c.bind x objs d) shards false)
    (run : Run inputs on (shards w)) (two : 2 ≤ (strongRows inputs on id).length) :
    c.bind x objs d w = none := by
  rw [strongRows,List.length_map] at two
  exact finish.failed run.found run.sent (duplicate run.laws run.steady run.regular run.clashes.reports
    run.few run.inv run.empty run.ran run.strict two)

private theorem pair {α : Type} {xs : List α} {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (ne : a ≠ b) : 2 ≤ xs.length := by
  match xs with
  | [] => cases ha
  | [_] => exact False.elim (ne ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm))
  | _ :: _ :: _ => simp

/-- Correspondence only for surviving strong offers, preserving occurrence
indices even when two arguments have identical bytes. -/
def Covers (us : List (BaldStage.Parsed τ)) (inputs : Inputs (σ := σ)) (on : bald_resolve_walk.Contents)
    (id : Nat) (rs : DriverTwicePair.Rows) (n : String) : Prop :=
  ∀ (f : Nat) os, rs[f]? = some os → ∀ j, (⟨n,j,.regular false⟩ : CoreLink.Offer SystemLink.Claim) ∈ os → Located us inputs on id f j

def ShardRuns (us : List (BaldStage.Parsed τ)) (inputs : Inputs (σ := σ))
    (outputs : List (ShardOut (σ := ρ)))
    (chosen : SystemLink.Choosing) : Prop :=
  ∀ (n : String) (f : Nat) os, (DriverTwiceBind.ordered chosen)[f]? = some os →
      ∀ j, (⟨n,j,.regular false⟩ : CoreLink.Offer SystemLink.Claim) ∈ os → ∃ on id, Nonempty (Run inputs on outputs) ∧
        Covers us inputs on id (DriverTwiceBind.ordered chosen) n

open private DriverAuditRefusal.row from DriverAuditRefusal in
theorem twice_bind_none (finish : Finish (c.bind x objs d) shards false)
    (parse : i.Object → BaldStage.Parsed τ) {chosen : SystemLink.Choosing}
    (twice : chosen.Twice) (inputs : Inputs (σ := σ))
    (runs : ShardRuns (objs.map parse) inputs (shards w) chosen) :
    c.bind x objs d w = none := by
  obtain ⟨n,f,g,j,k,a,b,s,t,ne,fa,fs,gb,gt,left,right⟩ := twice
  have lhs : (DriverTwiceBind.ordered chosen)[f]? = some (a.summary s).offers.toList := by
    rw [DriverTwiceBind.ordered,List.getElem?_map,DriverAuditRefusal.row.mpr ⟨a,s,fa,fs,rfl⟩]
    rfl
  have rhs : (DriverTwiceBind.ordered chosen)[g]? = some (b.summary t).offers.toList := by
    rw [DriverTwiceBind.ordered,List.getElem?_map,DriverAuditRefusal.row.mpr ⟨b,t,gb,gt,rfl⟩]
    rfl
  obtain ⟨on,id,⟨run⟩,covers⟩ := runs n f _ lhs j (Array.mem_toList_iff.mpr left)
  refine bind_none finish run (pair (covers _ _ lhs j (Array.mem_toList_iff.mpr left)).member
    (covers _ _ rhs k (Array.mem_toList_iff.mpr right)).member ?_)
  intro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  simp at ne

/-- Use only the winner state actually returned on this command. The
finish equation is uniform over winner states. Only the reached state
needs witnesses of the walks. Earlier stages may already have failed. -/
theorem refused {chosen : SystemLink.Choosing} (twice : chosen.Twice)
    (parse : i.Object → BaldStage.Parsed τ) {fs : CoreLink.Files} {args : List String}
    (production : ∀ x paths us d w, Ideal.command c fs args = some (x,paths) →
      Ideal.objects c fs args = some us → Ideal.dropped c fs args = some d →
      Ideal.winners c fs args = some w →
      ∃ inputs : Inputs (σ := σ), Nonempty (Finish (c.bind x us d) shards false) ∧
        ShardRuns (us.map parse) inputs (shards w) chosen) :
    Ideal.binding c fs args = none ∧ (driven c).link fs args = none := by
  have failed : Ideal.binding c fs args = none := by
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro b ok
    simp only [Ideal.binding,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨x,paths⟩,cmd,us,objects,d,dropped,w,wins,bound⟩ := ok
    obtain ⟨inputs,⟨finish⟩,runs⟩ := production _ _ _ _ _ cmd objects dropped wins
    rw [twice_bind_none finish parse twice inputs runs] at bound
    cases bound
  refine ⟨failed,?_⟩
  rw [driven_link]
  apply link_none_inputs
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro p ok
  have bound := (known ok).2.2.1
  rw [failed] at bound
  cases bound

#print axioms Clashes.reports
#print axioms refused
#print axioms Located.member
#print axioms bind_none
#print axioms twice_bind_none
end LinkReference.Equivalence.DriverProductionDuplicate
