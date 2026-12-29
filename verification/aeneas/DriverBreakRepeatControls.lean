import DriverBreakRepeat

/-! The two provider reads stay fixed. Shorten only the second file's
scatter slice, or reverse the already enriched vector. Run the worker,
strict drain and both merge guards on the resulting rows. -/
namespace LinkReference.Equivalence.DriverBreakRepeat.Controls
open DriverRepeatRefusal DriverRepeatInstall DriverRepeatShard DriverDrainExtract
open DriverMergeErrorExtract LinkBinding.Mir
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private abbrev Error := ResolveError Nat
private abbrev Shard := ShardOut Nat
private abbrev State := Rank × Option Row × List Error

private def syms : Syms := fun _ => SystemExample.b0.symbols.toList
private def flags (_ _ : Nat) := 0
private def hash (_ : String) := 21
private def key (s : String) := s

private def view (collapse : Bool) : View String where
  files := 2
  span i := (i,if collapse && i == 1 then i else i+1)
  occ _ _ := some 1
  lookup name := if name = "f" then some 0 else none
  got _ := some 0
  symbol _ := 1
  nameAt _ := 0

private def fmt (row : Row) (_ : Bool) : Error := ⟨"duplicate f",row.file⟩

private def worker : Worker State Error where
  initial := (.undef,none,[])
  rank x _ := x.1
  owner x _ := x.2.1
  errors x := x.2.2
  earlier _ _ := false
  demand _ _ := false
  visit x p :=
    let row : Row := ⟨p.1,1,false⟩
    let u := select x.1 false false false false false false
    let push := if (metadata syms flags).suppressed x.2.1 row then []
      else u.collision.toList.map (fmt row)
    (if u.rank == 3 then .strong else .weak,
      if u.incoming then some row else x.2.1,x.2.2 ++ push)

private def jobs (collapse : Bool) : Join Nat Nat Nat Shard :=
  ⟨List.range 16,List.range 16,List.range 16,fun i _ =>
    if i = hash "f" % 16 then ⟨worker.result (view collapse)⟩ else ⟨[]⟩⟩

private def drain : Drain := ⟨false,0,fun _ i _ => if i = 5 then " in b.o" else " elsewhere"⟩

private def output (collapse : Bool) :=
  (resolve_mid_exclusions (none : Option Unit) drain.empty drain.limit drain.text
    (jobs collapse).rows).1.shard_out

private def report : DriverRepeatRender.Report Shard Error String String where
  enrich _ e := e.message
  initial := []
  extra := []
  sort xs := ⟨xs,.refl _⟩
  render := DriverRepeatRender.definitionErrors id 0

private def nativeBind (xs : List Shard) :=
  report.bind xs ShardOut.errors (fun _ => Except.ok (37 : Nat))

private def tableBind (xs : List Shard) :=
  projectedBind (fun _ es => ⟨es,.refl _⟩) (fun _ => []) (fun _ => xs)
    ShardOut.errors (fun _ => some []) (fun _ => some 37) ()

/-- All numbering, readback and local update equations still hold on
every reached position, including in the shortened walk. -/
private theorem assigned (c : Bool) :
    ∀ f < (view c).files, ∀ i < ((view c).span f).2 - ((view c).span f).1, ∀ j x,
      (view c).occ f (((view c).span f).1 + i) = some j → (syms f)[j]? = some x →
      ∃ id, (view c).lookup (key x.name) = some id ∧ (view c).got (f,i) = some id := by
  intro f _ i _ j x occ row
  cases occ
  have eq : (syms f)[1]? = some (SystemExample.b0.symbols[1]) := rfl
  cases Option.some.inj (eq.symm.trans row)
  exact ⟨0,rfl,rfl⟩

private theorem update (c : Bool) (x : State) (p : Place) :
    worker.UpdateAt (metadata syms flags) false fmt (view c) x p
      (((syms p.1)[(view c).symbol p]!).binding == 2) := ⟨rfl,rfl,rfl⟩

private def intact : Routing Nat Nat Nat String State Nat syms where
  join := jobs false
  view _ _ := view false
  hash := hash
  key := key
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
    · exact assigned false
    · exact fun _ _ _ _ => ⟨rfl,rfl⟩
  flags := flags
  clear _ _ := by simp [flags]
  fmt := fmt
  worker _ := worker
  empty _ := rfl
  fresh _ _ _ := rfl
  visit _ _ _ _ p _ _ _ := update false _ p
  publish _ := rfl
  drain := drain

theorem passing :
    let q : Site intact.join intact.index := ⟨5,5,5,rfl,rfl,rfl⟩
    Steps (metadata syms flags) false intact.format .undef none [⟨0,1,false⟩,⟨1,1,false⟩] []
      (enrich drain.empty drain.limit drain.text intact.index (q.shard intact.join)).errors ∧
    (output false)[intact.index]? = some ⟨[⟨"duplicate f in b.o",1⟩]⟩ ∧
    tableBind (output false) = none ∧ nativeBind (output false) = .error "duplicate f in b.o" := by
  intro q
  refine ⟨intact.steps (fun _ _ => rfl) q 0 rfl ?_ ?_,rfl,rfl,rfl⟩
  · exact ⟨(0,0),List.mem_cons_self,rfl,rfl,rfl⟩
  · exact ⟨(1,1),by change (1,1) ∈ [(0,0),(1,1)]; simp,rfl,rfl,rfl⟩

/-- Same count and multiset, same refusal, wrong indexed payload. -/
theorem reversed :
    (output false).reverse.Perm (output false) ∧
    (output false).reverse[intact.index]? ≠ (output false)[intact.index]? ∧
    (output false).reverse[10]? = (output false)[intact.index]? ∧
    tableBind (output false).reverse = none ∧
    nativeBind (output false).reverse = .error "duplicate f in b.o" := by
  refine ⟨List.reverse_perm _,?_,rfl,rfl,rfl⟩
  intro eq
  cases eq

/-- The input still clashes. Both entries and the shared local ID survive
in the source and numbering table, but the walk loses file one's visit.
Even an ordered sixteen-shard return now takes both clean continuations. -/
theorem collapsed :
    ClashesFor DriverGnuDomain.inv DriverGnuDomain.Clash.files DriverRouteEvidence.Witness.args ∧
    (view true).files = 2 ∧ (view true).lookup "f" = some 0 ∧
    (∀ i, i < 2 → syms i = SystemExample.b.symbols.toList) ∧
    ¬ Laws (view true) syms visible (fun x => hash x.name) (fun x => key x.name) intact.index ∧
    Member (view true) 0 0 1 ∧ ¬ Member (view true) 0 1 1 ∧
    (output true).length = 16 ∧ tableBind (output true) = some 37 ∧
    nativeBind (output true) = .ok 37 := by
  refine ⟨DriverTwicePair.witness.2.1,rfl,rfl,fun _ _ => rfl,?_,
    ⟨(0,0),List.mem_cons_self,rfl,rfl,rfl⟩,?_,rfl,rfl,rfl⟩
  · intro laws
    have bad := laws.scatter 1 (by decide)
    cases bad
  · rintro ⟨p,mem,file,_⟩
    change p ∈ [(0,0)] at mem
    cases List.mem_singleton.mp mem
    cases file

#print axioms passing
#print axioms reversed
#print axioms collapsed
end LinkReference.Equivalence.DriverBreakRepeat.Controls
