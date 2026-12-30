import WasmFits
import WasmFollow

/-! `Selected.Fits` for links with archives, where Bald replays wasm-ld's order. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_gc_roots ParseRun
open WasmChosen (Spelled)
open WasmReplay (Setting isDefinition seenOf)
open WasmWinner (Object Row row symbol?)
open WasmLink.Meaning (Link Symbol.isLocal)
open WasmMadeNames (In Names Definitions Holds)
open WasmFits (whole)
namespace WasmFitsReplayed
set_option linter.unusedSectionVars false
variable {σ : Type} [bald_wasm_gc_roots.Foreign σ] [bald_wasm_gc_roots.Calls σ] [bald_wasm_load_order.Foreign σ] [bald_wasm_load_order.Calls σ]

/-- What Bald's map of definitions has to do, in any of its forms. -/
structure Table (look : Definitions → Str → Option Row) : Prop where
  lookup : WasmWinner.Lookup look
  numbered : WasmFollow.Numbered look

/-- **`Selected.Fits` for links with archives.** The members are loaded (`kept`, which `rounds_right` proves of the last round), Bald replays the order (`ran`), and arranges its objects by it
(`follow`). Then it takes its table of definitions (`table`) and adds its own names.

About the inputs: `lists` and `placed` say that the counts which Bald keeps of them give their order on the command line. The files are as compilers make them (`good`, which
`Kept.replays` proves from that). `held`, `reads` and what `kept` says of objects are for the reader. `typed` and `data` are about names whose kind or type files disagree on.
Not here: links with bitcode, `--wrap`, shared or stub libraries, those where Bald has no table of definitions in the end, and those that need no replay although an archive is there. -/
theorem archives_fit {g : Setting} {l : Link} {has} {first : Nat → WasmLink.ObjectFile} {lazy rows}
    -- The replay, and what it is given.
    {i : bald_wasm_load_order.bald_wasm_load_order_types.Input} {o : bald_wasm_load_order.bald_wasm_load_order_types.Order} {p}
    (ran : bald_wasm_load_order.load_order.order i = ok o) (single_ : WasmReplay.Native i) (provides : WasmReplay.Provides i p) (new_ : WasmReplay.NewIsEmpty σ)
    (selected : o.unselected.val = []) (complete : i.complete = true) (world_ : g.w = WasmReplay.world i p) (names_ : g.names = i.names.val) (good : g.Good)
    -- What the Lean linker did.
    {inputs es} (lists : g.Lists inputs 0 0 0 es) (placed : g.w.Placed es 0 0 0)
    {needs : List (Option Nat × String)} (named : ∀ i ∈ needs, g.Named i.1 i.2) (numbers : g.w.roots = needs.filterMap (·.1))
    {multiple : Bool} {pool pool' : CoreLink.Pool WasmLink.Meaning.Task} {work : List (List WasmLink.Meaning.Task)} {s : WasmLink.Meaning.Loading}
    (shelved : WasmReplay.shelveAll (#[],[]) inputs = .ok (pool,work))
    (walked : WasmLink.Meaning.Loading.walk.run {multiple := multiple} pool (work.reverse.flatten ++ needs.map fun i => .need i.2) = .ok (s,pool'))
    (files_ : l.files = s.files) (groups_ : l.groups = s.groups) (chosen_ : ∀ z, l.chosen[z]? = (s.names.getD z {}).row) (right : WasmLink.Meaning.Chosen l)
    (wraps : l.options.wraps = []) (alone : ∀ z : String, l.supplied[z]? = none) (agreed : l.beyond = none)
    -- What Bald did.
    {mem left} {look : Definitions → Str → Option Row} (map : Table look) (holds : Holds mem left look) (sets : WasmGroups.Sets has)
    (fresh : ∀ s z, hashbrown_1.set.HashSetTRandomStateGlobal.new Str = ok s → ¬has s z)
    {st st' st'' : state.State} {os0 : List Object} {order : arrange.Arrangement} {rules : bald_wasm_resolution.winner.Rules} {ins ins' firsts position defs}
    (kept : WasmSteps.Kept has first g.member g.w.eager lazy rows st os0 g.file os0.length os0.length)
    (handed : WasmRounds.Handed g st.known.names st.symbols st.objects.val st.members.val rows) (native : WasmWinner.Native rules)
    (parse_ : order.parse.val = o.parse.val) (layout_ : order.layout.val = o.list.val) (left_ : order.unreached.val = o.unreached.val)
    (follow : arrange.follow st order (alloc.vec.Vec.deref o.first_definitions) ins rules = ok ((firsts,position),st',ins'))
    (table : arrange.table st' rules (alloc.vec.Vec.deref firsts) = ok (some defs,st''))
    {act act' : alloc.vec.Vec Bool} {v d m retain} (keeps : WasmMadeNames.Retains retain)
    (names : made.names (alloc.vec.Vec.deref st'.objects) (alloc.vec.Vec.deref act) (l.options.movable,l.options.output matches .library) defs = ok m)
    (add : made.add m.names (st'.objects,act,defs) retain = ok (v,d,act'))
    -- What is left for others.
    (typed : ∀ (c d : Std.Usize × Std.Usize) s a, c ∈ firsts.val → symbol? st'.objects.val (row c) = some s → symbol? st'.objects.val (row d) = some a → s.«name» = a.«name» →
      WasmWinner.Counts (alloc.vec.Vec.deref st'.objects) c → WasmWinner.Counts (alloc.vec.Vec.deref st'.objects) d → a.kind = s.kind ∧ WasmWinner.Typed (alloc.vec.Vec.deref st'.objects) s c d)
    (held : ∀ (f i : Nat) o s sy, os0[f]? = some o → o.symbols.val[i]? = some s → (g.file f).symbols[i]? = some sy →
      sy.kind ≠ .section_ ∨ sy.definition = .undefined → WasmSelected.heldOf o s = (g.file f).held sy)
    (reads : ∀ (p i : Nat) (o : Object) (c : bald_wasm_object.object.Chunk) z, st'.objects.val[p]? = some o → act.val[p]? = some true →
      o.data_names.val[i]? = some z → o.data.val[i]? = some c → c.tls = false → ∃ x, Spelled z x ∧ l.section_ x ≠ [])
    (data : ∀ f i s z, l.symbol? (f,i) = some s → s.kind ≠ .section_ → Symbol.isLocal s = false → l.chosen[s.name]? = none → In mem m.names z → Spelled z s.name → s.kind = .data) :
    ∃ parsed, l.files.toList = parsed.map g.file ∧ (whole v.val (look d) (o.list.val.map (·.val)) parsed st'.objects.val.length).Fits l := by
  obtain ⟨parsed,listed,others,list,parse,found,reached,others_⟩ := WasmReplay.definitions_right ran single_ provides new_ selected world_ names_ good lists placed named numbers shelved walked
    files_ groups_ chosen_ right
  have found' : g.Found l parsed listed ((alloc.vec.Vec.deref o.first_definitions).val.map row) := by rw [WasmSteps.deref_val]; exact found
  obtain ⟨_,files,looked⟩ := WasmFollow.replayed_right good found' sets fresh map.lookup map.numbered kept handed native (by rw [parse_]; exact parse) (by rw [layout_]; exact list) others_
    (fun m => by rw [left_]; exact reached complete m) follow table typed held
  refine ⟨parsed,found.files,?_⟩
  rw [list]
  have size : os0.length = g.w.objects := by rw [handed.objects_,kept.length_]
  exact WasmFits.selection_fits holds files looked wraps alone agreed (fun f i s hs kind loc def_ => WasmSelected.every_right good found alone (fun f lt i s hi seen def_ y hy z hz =>
    WasmSelected.one_group (kept.read_ f _ (List.getElem?_eq_getElem (by rw [size]; exact lt))).1 hi seen def_ hy hz) hs kind loc def_) reads names add keeps data

#print axioms archives_fit
end WasmFitsReplayed
