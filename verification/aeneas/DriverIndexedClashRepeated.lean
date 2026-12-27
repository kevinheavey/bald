import DriverIndexedClash
import DriverNumberedOriginsActive

/-! The same path yields one parse and two indexed stamps. Only
survival is tested independently at the second position. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverIndexedClash
open LinkRoutes DriverProductionDuplicate DriverClashJoin DriverBindOrigins
open DriverNumberedOrigins DriverProductionNames
open DriverProductionRoot (Raw)
open DriverGnuDomain (argv inv)
open bald_input_parse (Layouts KeysOf lookOf)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {ω τ ρ σ υ δ K H A : Type} [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
  [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]
  [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ] [bald_output_apply_types.Foreign υ]
  [bald_resolve_shards.Foreign δ] {i : BaldStage.Inner}
  {r : DriverReadJoin.Reader σ υ} {cmd : DriverReadJoin.Command}
  {fs : CoreLink.Files} {paths : List String} {strip : Bool} {x : BaldStage.Settings}
  {raw : List (Raw (BaldStage.Parsed υ))} {keys : Keys}
  {keyOf : KeyFn K} {source : Nat → bald_resolve_shards.FileRows (σ := δ) K}
  {extra : List ReadAt} {order : Order} {enabled : Bool}
  {alloc : Nat → Option (List (Cell ω))}

theorem repeated (batch : DriverReadJoin.Batch r cmd i fs x paths raw)
    {f g j : Nat} (hf : f < paths.length) (hg : g < paths.length)
    (same : paths[f] = paths[g]) {u sym}
    (first : (raw.map Raw.object)[f]? = some u)
    (defn : Definition u (decoded raw f) j sym)
    {inputs : bald_resolve_walk.Inputs (σ := ω)}
    (alive : Survives inputs g sym) :
    Offer (raw.map Raw.object) (decoded raw) inputs sym.name g j := by
  have each := (DriverProductionRoot.expand_iff.mp batch.run).2
  obtain ⟨b,a,read,parse,left⟩ := each f hf
  obtain ⟨b',a',read',parse',right⟩ := each g hg
  rw [← same] at read' parse' right
  cases Option.some.inj (read.symm.trans read')
  change (DriverReadJoin.parse r paths[f] b).map (DriverProductionRoot.Bald.stamp r.origin f) =
    some a at parse
  change (DriverReadJoin.parse r paths[f] b).map (DriverProductionRoot.Bald.stamp r.origin g) =
    some a' at parse'
  obtain ⟨v,call,rfl⟩ := Option.map_eq_some_iff.mp parse
  rw [call,Option.map_some] at parse'
  cases Option.some.inj parse'
  have leftRow : raw[f]? = some (⟨paths[f],b,DriverProductionRoot.Bald.stamp r.origin f v⟩ : Raw (BaldStage.Parsed υ)) := left
  have rightRow : raw[g]? = some (⟨paths[f],b,DriverProductionRoot.Bald.stamp r.origin g v⟩ : Raw (BaldStage.Parsed υ)) := right
  rw [List.getElem?_map,leftRow,Option.map_some] at first
  cases Option.some.inj first
  have eq : decoded raw g = decoded raw f := by simp only [decoded,leftRow,rightRow]
  refine ⟨DriverProductionRoot.Bald.stamp r.origin g v,sym,by rw [List.getElem?_map,rightRow,Option.map_some],?_,rfl,alive⟩
  rw [eq]
  exact ⟨defn.machine,defn.elf64,defn.little,defn.row,defn.global,defn.positive,
    defn.regular,defn.direct⟩

theorem singleton {path : String} {f g j : Nat}
    (hf : f < [path].length) (hg : g < [path].length) : ¬ (f,j) ≠ (g,j) := by
  simp only [List.length_cons,List.length_nil] at hf hg
  have eq : f = g := by omega
  simp [eq]

theorem stale {a : Between} {b : Bindings a ρ} {args : List String}
    {y : a.Settings} {rs : a.Inputs} {us : List a.Object} {d : a.Dropped} {w w' : a.Winners}
    (h : Reached b fs args y rs us d w) (wrong : w' ≠ w) :
    Ideal.winners b.calls fs args ≠ some w' :=
  fun eq => wrong (Option.some.inj (eq.symm.trans h.wins))

/-- On an all-active scan the unrestricted callback adapter suffices.
Use the two stamps of one definition in the very same winning collection. -/
theorem active_repeat (b : Bindings (Stage i υ) ρ)
    (tail : Calls (i.types υ)) (frontEnd : b.c = DriverProductionRoot.Bald.production
      (DriverReadJoin.source r cmd) tail)
    (command : cmd inv fs (argv strip paths) = some (x,paths))
    (batch : DriverReadJoin.Batch r cmd i fs x paths raw)
    {d : i.Dropped} {z : i.Shards}
    (comdat : b.calls.comdat x (raw.map Raw.object) = some d)
    (globals : b.calls.globals x (raw.map Raw.object) = some z)
    (small : ∀ item ∈ raw, item.bytes.size < 2^32)
    (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Slice (bald_output_apply_types.bald_input_types.ObjectFile (σ := υ)))
    (ordered : files.val = (raw.map Raw.object).map BaldStage.Parsed.file)
    (occ : DriverBindNumbering.Occurrences) (estimates : Std.Array Std.Usize 16#usize)
    (ahead : Nat → Bool) (enabled : Bool) (p : Setup ω τ ρ)
    (pass : DriverProductionNames.check keys (raw.map Raw.object) extra = true)
    {f g j : Nat} (hf : f < paths.length) (hg : g < paths.length)
    (same : paths[f] = paths[g]) (ne : f ≠ g) {u sym}
    (first : (raw.map Raw.object)[f]? = some u)
    (defn : Definition u (decoded raw f) j sym)
    (alive : Survives (strict p.inputs) f sym) (alive' : Survives (strict p.inputs) g sym)
    (aligned : Aligned occ (raw.map Raw.object) (decoded raw) (strict p.inputs)
      (region p.storage ((lookOf keys).route sym.name) p.exclude 0#u32) keyOf source)
    (ready : DriverNumberedOrigins.Ready ⟨r.storage,files,occ,estimates,ahead⟩ (raw.map Raw.object)
      (region p.storage ((lookOf keys).route sym.name) p.exclude 0#u32) order alloc)
    (active : Active (Scan.mk r.storage files occ estimates ahead)
      ((lookOf keys).route sym.name) raw.length)
    (snaps : Snapshots (Scan.mk r.storage files occ estimates ahead) ((lookOf keys).route sym.name)
      (region p.storage ((lookOf keys).route sym.name) p.exclude 0#u32) raw.length)
    (dispatch : Dispatch p (b.collected (b.calls.winners x (raw.map Raw.object) d z))
      ((lookOf keys).route sym.name) ⟨r.storage,files,occ,estimates,ahead⟩ order enabled alloc) :
    let us := raw.map Raw.object
    let w := b.calls.winners x us d z
    let s := (lookOf keys).route sym.name
    let c := Scan.mk r.storage files occ estimates ahead
    Reached b fs (argv strip paths) x raw us d w ∧
    b.calls.bind x us d w = none ∧ Ideal.binding b.calls fs (argv strip paths) = none ∧
    (driven b.calls).link fs (argv strip paths) = none ∧
    ∃ rs, ∃ ns : Slice DriverBindRegions.Row, ∃ t : DriverBindRegions.Trace (Cell ω),
      ∃ buf n table cursor q id walk, ∃ serial : Serial ns t p (b.collected w) s,
      ∃ few : p.inputs.files.val.length ≤ 2^32,
      ∃ hn : ns.val[s]? = some (project order s ((0#u32,n,table),cursor)),
      ∃ hw : t.calls[s]? = some walk,
      let worker := site serial few hn hw
      let v := p.whereAt ns s
      c.run = some rs ∧ rs[s]? = some ((0#u32,n,table),cursor) ∧ ns.val = rows order rs ∧
      DriverBindRegions.resolveMid ns [] enabled alloc = some t ∧
      DriverBindRegions.Bound ns buf enabled [] t ∧
      spelling q = sym.name ∧ DriverBindNumbering.lookup table (query keys q) = some id ∧
      AtSlot t buf s v (query keys q) id ∧ v.Writes f j id ∧ v.Writes g j id ∧
      (f,j) ∈ strongRows worker.inputs worker.on id ∧ (g,j) ∈ strongRows worker.inputs worker.on id ∧
      Delivery b worker x us d := by
  intro us w s c
  have h := reached b tail frontEnd command batch comdat globals
  have left : Offer us (decoded raw) (strict p.inputs) sym.name f j := ⟨u,sym,first,defn,rfl,alive⟩
  have right := repeated batch hf hg same first defn alive'
  have different : (f,j) ≠ (g,j) := fun eq => ne (congrArg Prod.fst eq)
  obtain ⟨rs,n,table,cursor,t,word,q,id,run,pos,⟨ns,buf,eq,mid,bound,prefix_,slot⟩,
      spell,hit,l,rw_,lw,wr,_⟩ :=
    DriverNumberedOrigins.active_batch batch small layouts hash files ordered occ estimates ahead
      enabled p.exclude p.inputs p.storage pass aligned ready left right different active snaps
  have hn : ns.val[s]? = some (project order s ((0#u32,n,table),cursor)) := by
    rw [eq]; exact indexed pos
  have value : word = base ns s := by
    unfold base
    rw [← prefix_]
    exact UScalar.eq_of_val_eq (LinkReference.Keys.narrow_val word.bv.isLt).symm
  subst word
  have saved := slot
  obtain ⟨walk,_,_,hw,_⟩ := slot
  have serial := dispatch rs run ns eq t mid
  have few : p.inputs.files.val.length ≤ 2^32 := aligned.count.trans_le aligned.few
  let worker := site serial few hn hw
  have pair : Pair b worker _root_.id us := by
    refine ⟨id,f,j,g,j,?_,?_,different⟩
    · change Located (us.map _root_.id) _ _ _ _ _
      rw [List.map_id]; exact l
    · change Located (us.map _root_.id) _ _ _ _ _
      rw [List.map_id]; exact rw_
  have stopped := (DriverClashJoin.bind_none (x := x) (d := d) b worker _root_.id pair).1
  obtain ⟨failed,link,delivery⟩ := DriverClashJoin.refused b worker _root_.id h.command h.objects h.dropped h.wins pair
  exact ⟨h,stopped,failed,link,rs,ns,t,buf,n,table,cursor,q,id,walk,serial,few,hn,hw,
    run,pos,eq,mid,bound,spell,hit,saved,lw,wr,l.member,rw_.member,delivery⟩

#print axioms repeated
#print axioms singleton
#print axioms stale
#print axioms active_repeat
end LinkReference.Equivalence.DriverIndexedClash
