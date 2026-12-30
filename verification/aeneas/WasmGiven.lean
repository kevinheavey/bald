import WasmSetting
import WasmAskedFor
import WasmFitsReplayed

/-! `Selected.Fits` for links with archives, from what Bald has after its last round and from the command alone. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_gc_roots ParseRun
open WasmChosen (Spelled)
open WasmNamed (Spells)
open WasmReplay (isDefinition seenOf Counted)
open WasmWinner (Object Row row symbol?)
open WasmLink.Meaning (Link Symbol.isLocal)
open WasmMadeNames (In Names Definitions Holds)
open WasmFits (whole)
open WasmFitsReplayed (Table)
open WasmSetting (loaded provider Given)
open bald_wasm_load_order.bald_wasm_load_order_types (Input Order)
namespace WasmGiven
set_option linter.unusedSectionVars false
variable {σ : Type} [bald_wasm_gc_roots.Foreign σ] [bald_wasm_gc_roots.Calls σ] [bald_wasm_load_order.Foreign σ] [bald_wasm_load_order.Calls σ]

section
variable {i : Input} {st : state.State} {rows : List (Slice Std.Usize)} {objects : List WasmLink.ObjectFile} 
  {has : hashbrown_1.set.HashSet Str foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global → Str → Prop} {first : Nat → WasmLink.ObjectFile}
  {lazy : List bald_wasm_archive.archive.Lazy} {os0 : List Object} {file : Nat → WasmLink.ObjectFile}

/-- **`Selected.Fits` for links with archives,** from Bald's own data. `counted` is what Bald reads of the command: the objects, and each member with how many objects precede it.
`links` is the Lean linker's link of the same command. `kept` is what `rounds_right` proves of the last round, and `given` what Bald tells the replay of it.

The files are as compilers make them (`once`, `agree`), and `scanned`, `held` and `reads` are for the readers. `typed` and `data` are about names whose kind or type files disagree on.
Not here: links with bitcode, `--wrap`, shared or stub libraries, those where Bald has no table of definitions in the end, and those that need no replay although an archive is there. -/
theorem given_right {l : Link} {inputs : List WasmLink.Input} {placed : List (WasmLink.ObjectFile × Nat)} (counted : Counted inputs 0 objects placed)
    {needs : List String} (links : WasmReplay.CommandLine.Links inputs needs l)
    (wraps : l.options.wraps = []) (alone : ∀ z : String, l.supplied[z]? = none) (agreed : l.beyond = none)
    -- The last round.
    {o : Order} (sets : WasmGroups.Sets has) (fresh : ∀ s z, hashbrown_1.set.HashSetTRandomStateGlobal.new Str = ok s → ¬has s z) (new_ : WasmReplay.NewIsEmpty σ)
    (kept : WasmSteps.Kept has (fun f => objects.getD f default) (fun m => (placed.map (·.1)).getD m default) i.eager.val lazy rows st os0 file os0.length os0.length)
    (scanned : ∀ (m : Nat) l, lazy[m]? = some l → List.Forall₂ Spelled (WasmOffers.namesOf l) (((seenOf ((placed.map (·.1)).getD m default)).filter isDefinition).map (·.name)))
    -- The replay.
    (given : Given i st rows) (single_ : WasmReplay.Native i) (provides : WasmReplay.Provides i (provider i.definitions.val)) (libraries : i.libraries.val = [])
    (eager_ : i.eager.val = objects.length) (positions_ : i.positions.val.map (·.val) = placed.map (·.2)) (members_ : lazy.length = placed.length)
    {zs : List Str} (asked : WasmAskedFor.Asked st.known.names zs (i.roots.val.map (·.val))) (spelled : List.Forall₂ Spelled zs needs)
    (ran : bald_wasm_load_order.load_order.order i = ok o) (selected : o.unselected.val = [])
    (once : ∀ f ∈ objects ++ placed.map (·.1), ((seenOf f).filter isDefinition).Pairwise (·.name ≠ ·.name))
    (agree : ∀ e f, e < i.active.val.length → f < i.active.val.length → e ≠ f → WasmReplay.Agree (loaded i objects (placed.map (·.1)) e) (loaded i objects (placed.map (·.1)) f))
    -- What Bald did then.
    {mem left} {look : Definitions → Str → Option Row} (map : Table look) (holds : Holds mem left look)
    {st' st'' : state.State} {order : arrange.Arrangement} {rules : bald_wasm_resolution.winner.Rules} {ins ins' firsts position defs} (native : WasmWinner.Native rules)
    (parse_ : order.parse.val = o.parse.val) (layout_ : order.layout.val = o.list.val) (left_ : order.unreached.val = o.unreached.val)
    (follow : arrange.follow st order (alloc.vec.Vec.deref o.first_definitions) ins rules = ok ((firsts,position),st',ins'))
    (table : arrange.table st' rules (alloc.vec.Vec.deref firsts) = ok (some defs,st''))
    {act act' : alloc.vec.Vec Bool} {v d m retain} (keeps : WasmMadeNames.Retains retain)
    (names : made.names (alloc.vec.Vec.deref st'.objects) (alloc.vec.Vec.deref act) (l.options.movable,l.options.output matches .library) defs = ok m)
    (add : made.add m.names (st'.objects,act,defs) retain = ok (v,d,act'))
    -- What is left for others.
    (typed : ∀ (c d : Std.Usize × Std.Usize) s a, c ∈ firsts.val → symbol? st'.objects.val (row c) = some s → symbol? st'.objects.val (row d) = some a → s.«name» = a.«name» →
      WasmWinner.Counts (alloc.vec.Vec.deref st'.objects) c → WasmWinner.Counts (alloc.vec.Vec.deref st'.objects) d → a.kind = s.kind ∧ WasmWinner.Typed (alloc.vec.Vec.deref st'.objects) s c d)
    (held : ∀ (f i' : Nat) o s sy, os0[f]? = some o → o.symbols.val[i']? = some s → (loaded i objects (placed.map (·.1)) f).symbols[i']? = some sy →
      sy.kind ≠ .section_ ∨ sy.definition = .undefined → WasmSelected.heldOf o s = (loaded i objects (placed.map (·.1)) f).held sy)
    (reads : ∀ (p i : Nat) (o : Object) (c : bald_wasm_object.object.Chunk) z, st'.objects.val[p]? = some o → act.val[p]? = some true →
      o.data_names.val[i]? = some z → o.data.val[i]? = some c → c.tls = false → ∃ x, Spelled z x ∧ l.section_ x ≠ [])
    (data : ∀ f i s z, l.symbol? (f,i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = false → l.chosen[s.name]? = none → In mem m.names z → Spelled z s.name → s.kind = .data) :
    ∃ parsed, l.files.toList = parsed.map (loaded i objects (placed.map (·.1))) ∧ (whole v.val (look d) (o.list.val.map (·.val)) parsed st'.objects.val.length).Fits l := by
  obtain ⟨places,q,es,good,lists,placed_,first_⟩ := WasmSetting.setting_good counted kept scanned given libraries eager_ positions_ members_ once agree
  let g := WasmSetting.setting i st.known.names objects (placed.map (·.1)) places q
  have handed_ : WasmRounds.Handed g st.known.names st.symbols st.objects.val st.members.val rows := WasmSetting.handed kept given
  obtain ⟨needs,rfl,roots_,named⟩ := WasmAskedFor.needs_right kept.recorded.made asked spelled
  obtain ⟨multiple,pool,pool',work,s,shelved,walked,files_,groups_,chosen_,right⟩ := links
  rw [List.map_map] at walked
  refine WasmFitsReplayed.archives_fit (g := g) ran single_ provides new_ selected given.complete rfl rfl good lists placed_ (needs := needs) (fun x mx => ?_) roots_ shelved walked files_ groups_ chosen_ right
    wraps alone agreed map holds sets fresh (WasmSteps.Kept.named (g := g) kept handed_ first_) handed_ native parse_ layout_ left_ follow table keeps names add typed held reads data
  have := named x mx
  obtain ⟨id,z⟩ := x
  cases id with
  | some id =>
    obtain ⟨y,a,b⟩ := this
    refine ⟨?_,(WasmSetting.word_right a).name b⟩
    show id < i.names.val
    rw [given.names]
    obtain ⟨_,h,_⟩ := a
    exact (List.getElem?_eq_some_iff.mp h).1
  | none =>
    intro id lt e
    have lt : id < st.known.names.values.val.length := given.names ▸ lt
    obtain ⟨y,x,a,b,ne⟩ := this id lt
    exact ne (((WasmSetting.word_right a).name b).symm.trans e)

#print axioms given_right
end
end WasmGiven
