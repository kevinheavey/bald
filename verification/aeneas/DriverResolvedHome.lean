import DriverResolvedHomeSources

/-! Assemble Whole and Gnu on the direct path. The finish, the per-file
numbers and the shard walk all refer to the same base offsets. -/
namespace DriverResolvedHome
open DriverBindingOffers BaldStage BindFinish LinkObjects
open SystemLink SystemLink.Meaning SystemLink.Stages
open Relr.Elf.Objects (FileInfo)
open bald_resolve_walk (Inputs Contents Together Occurs Leaves)
open bald_resolve_assign (Tabled Three)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [bald_output_apply_types.Foreign α]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : Inputs (σ := ρ)} {on : Nat → Contents}
  {infos after : Nat → FileInfo} {route : List Nat → Nat} {must : List Nat → Prop}
  {d : Demand} {raw : List ByteArray} {us : List (Parsed α)} {m : Match}
  {b : Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))} {base : Nat → Nat}

/-- The GNU hypotheses left after deriving selected slots and provenance. -/
structure Policy (d : Demand) (raw : List ByteArray) (us : List (Parsed α)) (m : Match)
    (b : Binding α) (i : LinkResolve.Input) (ps : List LinkObjects.Part) (must : List Nat → Prop) : Prop where
  direct : Direct d raw us m
  ordinary : d.mode = .ordinary
  flavor : d.request.options.flavor = some .gnu
  decoded : Decoded d d.request.options i ps
  noNote : m.note = none
  noAssignments : d.request.options.definitions = []
  noArchive : i.archive = []
  noGroups : LinkResolve.discarded i = []
  noDrops : ∀ f s, b.dropped f s = false
  simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = []
  unassigned : LinkReference.Equivalence.Unassigned i
  few : ∀ u ∈ us, u.file.sections.val.length ≤ 2^32
  image : ∀ n ∈ bald_resolve_bind_undefined.gnuImage, must n
  requested : ∀ x ∈ d.request.options.start :: d.request.options.forced,
    ∃ f j z, Sole i f j z ∧ z.name = x.bytes

theorem Policy.gnu (a : Policy d raw us m b i ps must) (src : DriverBindingOffers.Sources d raw us m b) :
    Gnu d raw us m b i ps must := by
  refine ⟨a.direct,a.ordinary,a.flavor,a.decoded,a.noNote,?_,a.noAssignments,a.noArchive,
    a.noGroups,a.noDrops,a.simple,a.unassigned,a.few,src,a.image,a.requested⟩
  simp [slots a.direct a.ordinary a.decoded a.noArchive]

open LinkResolve in
theorem noBound (unassigned : LinkReference.Equivalence.Unassigned i) {n} (three : Three n) :
    LinkPlan.oracle i (key n) = none := by
  have absent : ∀ t ∈ unmasked i, t.key ≠ key n := by
    intro t mem
    obtain ⟨o,sel,decl⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    exact unassigned _ sel _ decl n three
  have rows : LinkReference.Selector.rows (ordinaryDefs (unmasked i)) (key n) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t mem
    simp [absent _ (List.mem_filter.mp mem).1]
  have none_ : requests (unmasked i) (key n) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t mem
    simp [absent _ mem]
  rw [Visit.oracle_of,(Visit.winner _ _).weak (by simp [rows]) none_,rows]
  rfl

/-- No final winner, uniqueness, provenance, selected-slot correspondence
or individual home is supplied. The only choices are the pre-finish
ones delivered by `shard`. A successful finish includes calls of bind_all
as recorded by Handled. -/
theorem resolved [bald_resolve_assign.Calls σ] {τ : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (handled : Handled inst inner rules marks spell) (tight : ¬bald_resolve_bind_undefined.Loose rules)
    (a : Policy d raw us m b i ps (fun n => bald_resolve_bind_undefined.Sure rules n ∨ marks n))
    {more : List Nat} (left : Leaves i ps more)
    (together : ∀ sh < 16, Together inputs (on sh) us m raw (LinkResolve.discarded i ++ more) infos after)
    (decoded : ∀ f old, f < inputs.files.val.length → raw[f]? = some old →
      Relr.Elf.Objects.readInfoAs 8 1 old = .ok (infos f))
    (small : ∀ n, route n < 16) (occurs : ∀ sh < 16, Occurs inputs (on sh) infos route sh)
    (named : Named infos raw.length)
    (walks : ∀ sh < 16, Shard inputs (on sh) infos after m i more read (shown sh))
    (within : ∀ sh n h, shown sh n = some h → sh < 16)
    {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle inst)
    {plan : bald_resolve_assign.order.Plan} {arena shards values s r}
    {gs : Aeneas.Std.alloc.vec.Vec (Assign.Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val) (joined : Joined spell read base shown gs.val)
    (free : plan.numbers.val = [])
    (forced : ∀ n ∈ plan.forced.val.map bald_resolve_assign.written, ∃ f < inputs.files.val.length,
      ∃ (j : Nat) (z : Relr.Elf.Objects.Symbol), (infos f).symbols[j]? = some z ∧ z.binding ≠ 0 ∧ z.name = n)
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = .ok r)
    (carried : Carried spell r.2.2.1.val inputs on base us b) :
    Whole spell inputs on infos after route d raw raw us m (LinkResolve.discarded i ++ more) b i ps
      (fun n => bald_resolve_bind_undefined.Sure rules n ∨ marks n) ∧
    Gnu d raw us m b i ps (fun n => bald_resolve_bind_undefined.Sure rules n ∨ marks n) := by
  obtain ⟨done_,_,kept⟩ := bald_resolve_assign.settled finds idle (BindFinish.binds static_ handled) few tabled ran
  have contains : ∀ files, LinkReference.Equivalence.Contents d files → files = raw := by
    rintro _ ⟨ms,mem,rfl⟩
    obtain ⟨_,mem',eq⟩ := a.direct.contents
    rw [eq,Except.ok.inj (mem.symm.trans mem')]
  have whole : Whole spell inputs on infos after route d raw raw us m (LinkResolve.discarded i ++ more)
      b i ps (fun n => bald_resolve_bind_undefined.Sure rules n ∨ marks n) := by
    refine ⟨together,decoded,contains,small,occurs,?_⟩
    refine ⟨r.2.2.1.val,base,carried,?_,fun _ _ _ _ x y eq => BindFinish.once done_.tabled x y eq⟩
    intro sh lt p place
    obtain ⟨h,c,here,holds,agree,has,wants⟩ := (walks sh lt).choice p place
    obtain ⟨_,_,_,ok⟩ := a.decoded.read
    exact BindFinish.symbol (together sh lt) joined (occurs sh lt) tabled (walks sh lt).called
      done_ (reading_static d) ok a.simple (by simp [a.noAssignments]) place here holds
      (fun _ _ => agree) left has (by rw [free]; intro v e; cases e)
      (fun _ three => .inr (noBound a.unassigned three))
      (fun _ => kept (BindFinish.keeps static_ handled tight)) wants
  refine ⟨whole,a.gnu (sources (together 0 (by decide)).length decoded occurs a.direct named
    finds idle (BindFinish.binds static_ handled) few tabled joined
    (fun sh lt => (walks sh lt).called) within free ?_ ran carried)⟩
  intro n asks
  obtain ⟨f,lt,j,z,row,global,rfl⟩ := forced n asks
  have occ := occurs _ (small z.name)
  obtain ⟨p,place,_,_,spelling⟩ := place_of occ lt row global rfl
  have walk := walks _ (small z.name)
  obtain ⟨h,_,here,_⟩ := walk.choice p place
  obtain ⟨⟨g,found,_⟩,_⟩ := BindFinish.spelt joined occ tabled walk.called done_ place here
  rw [spelling] at found
  exact (Option.bind_eq_some_iff.mp found).imp fun _ h => h.1

#print axioms Policy.gnu
#print axioms noBound
#print axioms resolved

/-- Apply the pair produced by `resolved` to one ordered list of direct
inputs. The caller projects path, bytes and parsed object from the same
occurrence. System may append synthetic files after these paths. -/
theorem definitions {β : Type} (batch : List β) (path : β → String) (bytes : β → ByteArray)
    (parsed : β → Parsed α) {lost : List Nat}
    (stage : Whole spell inputs on infos after route d (batch.map bytes) (batch.map bytes)
      (batch.map parsed) m lost b i ps must ∧ Gnu d (batch.map bytes) (batch.map parsed) m b i ps must)
    {choice : LinkReference.Named.Choice} {job : Job}
    (found : LinkReference.Named.Resolves d.request choice job)
    (bounds : ∀ x ∈ choice.bounds, must x.edge.name.bytes)
    {parts : List LinkObjects.Part} (chosen : Decoded d (choice.request d.request).options job.source.input parts)
    {suffix : List String} {c : Chosen} {p : Selection}
    (order : (p.link.source.files.map (·.path)).toList = batch.map path ++ suffix)
    (report : c.homes = homes (labels (batch.map path)) (batch.map parsed) b)
    (all : ∀ k ∈ c.used p, ∃ f j z, Regular p k (batch.map bytes) job.source.input parts f j z) :
    Backed b.Own choice ∧ (∀ k ∈ c.used p, ¬ b.Own (CoreLink.letters (p.link.name k))) ∧
    c.moved p = [] ∧ (c.conditions p)[2]? = some ("definitions",true) := by
  apply chosen_definitions stage.1 stage.2 found bounds chosen report
  intro k used
  obtain ⟨f,j,z,winner⟩ := all k used
  obtain ⟨_,_,_,_,file,_⟩ := winner.read
  have lt := (List.getElem?_eq_some_iff.mp file).1
  exact ⟨f,j,z,winner,label order (by simpa only [List.length_map] using lt)⟩

#print axioms definitions
end DriverResolvedHome
