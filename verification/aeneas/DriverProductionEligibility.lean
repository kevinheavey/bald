import DriverProductionEligibilityDomain
import DriverProductionEligibilityTables
import DriverProductionEligibilityWalk

/-! Eligibility for static GNU diagnosis from direct input selection,
the shard walks and the translated settlement and gather operations. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverProductionEligibility
open LinkReference.Equivalence
open DriverBindOrdinary DriverStrongHome DriverTwicePair
open SystemLink SystemLink.Meaning SystemLink.Stages
open bald_resolve_assign (At Tabled Settled Finds Binds Idle Three latest rows written)
open bald_resolve_assign.bald_resolve_names (NameIndex)
open bald_resolve_shard_state (ShardLists ShardOut Placed)
open bald_resolve_types (Resolution)

variable {o : SystemLink.Options} {inputs : List Input} {named : List Nat}
  {c : Choosing} {p : Selection} {encode : String → List Nat}

/-- A raw global symbol, before asking whether it has a provider.
This spelling contract is for direct, unwrapped input, without versions. -/
def Source (c : Choosing) (encode : String → List Nat) (n : List Nat) : Prop :=
  ∃ i j : Nat, i < c.files.size ∧ j < c.files[i]!.symbols.size ∧
    c.files[i]!.symbols[j]!.binding ≠ 0 ∧
    (let y := c.files[i]!.symbols[j]!
     encode (if y.location = .undefined then referenceName y.name else y.name) = n)

/-- Dead declarations also need coverage. Merely being a name the linker
*may* supply does not suffice. -/
def Closed (c : Choosing) (encode : String → List Nat) (bounds : Bool)
    (must : List Nat → Prop) : Prop :=
  ∀ n, Declaration c n → Provided c n ∨ (bounds = true ∧ Three (encode n)) ∨ must (encode n)

/-- Existing home evidence can supply the ordinary branch of Closed. -/
theorem providedOfBound {k} (bound : Bound p (binding c.files) k)
    (free : p.link.name k ∉ Resolved.assignedNames) : Provided c (p.link.name k) := by
  obtain ⟨f,j,w⟩ := bound.winner
  exact ⟨free,f,j,w.strong⟩

/-- In the ordinary GNU bounds case a successful definitions check
supplies the providers for all used spellings. Only declarations with no
used key need an extra provider. A guaranteed linker name needs neither. -/
theorem closedOfHomes (success : Success o inputs named c p) {report : Chosen}
    (table : report.homes = (binding c.files).homes) (passed : report.moved p = [])
    {must : List Nat → Prop}
    (dead : ∀ n, Declaration c n → n ∉ Resolved.assignedNames → ¬ must (LinkReserved.ascii n) →
      (∀ k ∈ report.used p, p.link.name k ≠ n) → ∃ f j, Strong c.files n f j) :
    Closed c LinkReserved.ascii true must := by
  intro n decl
  by_cases own : n ∈ Resolved.assignedNames
  · exact .inr (.inl ⟨rfl,List.mem_map.mpr ⟨n,own,rfl⟩⟩)
  by_cases reserved : must (LinkReserved.ascii n)
  · exact .inr (.inr reserved)
  refine .inl ⟨own,?_⟩
  by_cases live : ∃ k ∈ report.used p, p.link.name k = n
  · obtain ⟨k,use,rfl⟩ := live
    have hit : report.homes[p.link.name k]? = some (Chosen.homeIn p (Chosen.units p) k) := by
      by_contra miss
      have bad : k ∈ report.moved p := List.mem_filter.mpr ⟨use,bne_iff_ne.mpr miss⟩
      simp [passed] at bad
    rw [table,Binding.homes,Std.HashMap.getElem?_map] at hit
    obtain ⟨⟨f,j⟩,found,_⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨f,j,(success.plain.lookup success.single).mp found⟩
  · exact dead n decl own reserved fun k used eq => live ⟨k,used,eq⟩

variable {α ρ : Type} [bald_resolve_assign.Foreign α] [bald_resolve_walk.Foreign ρ]
  {w : Walks ρ}
  {look : NameIndex (σ := α) → List Nat → Option Nat}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := α) → List Nat}
  {shards sh : NameIndex (σ := α)} {gs final : List (Assigned α)}
  {may must : List Nat → Prop} {bounds : Bool} {xs : List (List Nat × Std.U64)}

private theorem fromSource (success : Success o inputs named c p) (order : DirectOrder c)
    (offers : OffersAt w c encode look shards gs) (closed : Closed c encode bounds must)
    {n} (src : Source c encode n) (free : bounds = true → ¬ Three n) (ordinary : ¬ must n) :
    ∃ a, At look shards gs n = some a ∧ a.rank ≠ 0#u8 := by
  obtain ⟨i,j,hi,hj,global,spelt⟩ := src
  have file : c.files[i]! ∈ c.files := by
    rw [getElem!_pos c.files i hi]
    exact Array.getElem_mem hi
  obtain ⟨_,one,no,_⟩ := (success.plain.files _ file).ordinary j hj global
  dsimp only at spelt
  by_cases undef : c.files[i]!.symbols[j]!.location = .undefined
  · rw [ite_eq_left undef] at spelt
    subst n
    have decl : Declaration c (referenceName c.files[i]!.symbols[j]!.name) :=
      ⟨i,j,hi,hj,one,undef,rfl⟩
    rcases closed _ decl with provider | ⟨b,t⟩ | reserved
    · obtain ⟨_,_,_,_,_,_,win⟩ := selected success order decl provider
      exact offered offers win
    · exact absurd t (free b)
    · exact absurd reserved ordinary
  · rw [ite_eq_right undef] at spelt
    subst n
    have strong : Strong c.files c.files[i]!.symbols[j]!.name i j := by
      refine ⟨hi,hj,rfl,one,?_⟩
      cases loc : c.files[i]!.symbols[j]!.location <;> simp_all
    exact offered offers (((success.plain.exact success.single).2 _ _ _).mpr strong)

private theorem growth (initial : Tabled look spell shards gs)
    (done : Settled look spell may must bounds xs shards gs sh final) : gs.length ≤ final.length := by
  by_contra! lt
  have here := List.getElem?_eq_getElem lt
  have keep := done.numbers _ _ ((initial _ _).mpr ⟨_,here,rfl⟩)
  obtain ⟨a,row,_⟩ := (done.tabled _ _).mp keep
  simp at row

variable [bald_resolve_assign.Calls α]
  {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := α)}
  {O : Type} {inst : bald_resolve_assign.order.Others (σ := α) O}
  {plan : bald_resolve_assign.order.Plan}

/-- A new forced name outside the special definitions must already have
an input spelling. This allows forcing an existing definition, but rules
out a new unsatisfied -u even if no section ever mentions it. -/
def Forced (plan : bald_resolve_assign.order.Plan) (must : List Nat → Prop)
    (look : NameIndex (σ := α) → List Nat → Option Nat)
    (shards : NameIndex (σ := α)) (gs : List (Assigned α)) : Prop :=
  ∀ n ∈ plan.forced.val.map written, (plan.bounds = true → ¬ Three n) →
    latest (rows plan.numbers.val) n = none → ¬ must n → ∃ a, At look shards gs n = some a

/-- On the closed nonweak slice even an unreferenced row cannot be a
rank-zero WeakUndef. Bounds, explicit numbers and guaranteed reserved
definitions are discharged by the corresponding settlement rules. -/
theorem resolved (success : Success o inputs named c p) (order : DirectOrder c)
    {gs : alloc.vec.Vec (Assigned α)}
    (offers : OffersAt w c encode look shards gs.val)
    (source : ∀ n a, At look shards gs.val n = some a → Source c encode n)
    (closed : Closed c encode plan.bounds must) (forced : Forced plan must look shards gs.val)
    (finds : Finds look spell keys) (idle : Idle inst) (binds : Binds inst spell may must)
    {arena values s r}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (initial : Tabled look spell shards gs.val)
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    {i : Nat} {a} (row : r.2.2.1.val[i]? = some a) (zero : a.rank = 0#u8) :
    a.def ≠ .WeakUndef := by
  have done := (bald_resolve_assign.settled finds idle binds few initial ran).1
  let n := spell a.name
  have hit : look r.2.1 n = some i := (done.tabled n i).mpr ⟨a,row,rfl⟩
  have atName : At look r.2.1 r.2.2.1.val n = some a := by rw [At,hit]; exact row
  have impossible : ∀ b, At look r.2.1 r.2.2.1.val n = some b → b.rank ≠ 0#u8 → False := by
    intro b h ne
    cases atName.symm.trans h
    exact ne zero
  have free : plan.bounds = true → ¬ Three n := by
    intro b t
    obtain ⟨x,h,_,rank⟩ := done.own b n t
    exact impossible x h (by rw [rank]; decide)
  have absent : latest (rows plan.numbers.val) n = none := by
    cases eq : latest (rows plan.numbers.val) n with
    | none => rfl
    | some v =>
      obtain ⟨x,h,_,rank⟩ := done.defsym n v free eq
      exact (impossible x h (by rw [rank]; decide)).elim
  have unranked : ∀ b, At look shards gs.val n = some b → b.rank = 0#u8 := by
    intro b h
    by_contra ne
    obtain ⟨x,hx,_,rank⟩ := done.object n b free absent h ne
    exact impossible x hx (by rw [rank]; exact ne)
  by_cases guaranteed : must n
  · rw [done.sure n a free absent unranked atName guaranteed]
    simp
  have old : ∃ b, At look shards gs.val n = some b := by
    by_cases added : n ∈ plan.forced.val.map written
    · exact forced n added free absent guaranteed
    · exact previous finds idle binds few initial ran hit free absent added
  obtain ⟨b,h⟩ := old
  obtain ⟨x,hx,ne⟩ := fromSource success order offers closed (source n b h) free guaranteed
  exact (ne (unranked x hx)).elim

/-- The Boolean interface for PositiveDiag.serial on the actual diagnosis
Resolution. The shard tables and assignment vector count the same globals.
Assembly is the cross-translation handoff at the end of resolve_finish. -/
theorem eligible {σ β : Type} [Foreign σ] [bald_resolve_shard_state.Foreign β]
    (success : Success o inputs named c p) (order : DirectOrder c)
    {gs : alloc.vec.Vec (Assigned α)}
    (offers : OffersAt w c encode look shards gs.val)
    (source : ∀ n a, At look shards gs.val n = some a → Source c encode n)
    (closed : Closed c encode plan.bounds must) (forced : Forced plan must look shards gs.val)
    (finds : Finds look spell keys) (idle : Idle inst) (binds : Binds inst spell may must)
    {arena values s r}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (initial : Tabled look spell shards gs.val)
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    {tables : List (ShardTable β)} {out : Slice (ShardOut (σ := β))} {lists : ShardLists}
    (placed : Placed 0 tables out.val) (gather : ShardLists.gather out = ok lists)
    (size : (tables.flatMap (·.val)).length = gs.val.length)
    {res : Resolution (σ := σ)} (assembly : Assembly gs.val.length lists r.2.2.1.val res) :
    ready res = true := by
  have done := (bald_resolve_assign.settled finds idle binds few initial ran).1
  have ids := valid placed (by omega) gather (res := res) (final := r.2.2.1.val)
    (by rw [size]; exact assembly) (by rw [size]; exact growth initial done)
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,
    List.all_eq_true.mpr fun id h => decide_eq_true (ids id h)⟩
  intro g mem
  obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨a,row,rank,weak⟩ := assembly.copy i g here
  apply (clear_iff g).mpr
  intro zero undef
  exact (resolved success order offers source closed forced finds idle binds few initial ran row
    (rank.symm.trans zero) (weak.mp undef)).elim

#print axioms closedOfHomes
#print axioms providedOfBound
#print axioms resolved
#print axioms eligible
end bald_undefined_diagnose.DriverProductionEligibility
