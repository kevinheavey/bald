import DriverBindOriginsRead
import DriverBindOriginsScatter

/-! Bind the two surviving definitions to one number, starting with
reference symbol indices in the stamped objects of DriverReadJoin.
The numbering table stores shard-local IDs. Names.number also writes
the rebased ID to the symbol's slot (Region.numbered). -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverBindOrigins
open DriverReadJoin DriverProductionNames DriverProductionDuplicate
open bald_input_parse (Layouts KeysOf lookOf)
open bald_resolve_walk (Inputs Carried places)
open bald_resolve_names (Spot Listed Finds spots)
open Relr.Elf.Objects (FileInfo)
open private DriverProductionDuplicate.pair from DriverProductionDuplicate

variable {σ τ ω ρ K : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  [bald_output_apply_types.Foreign τ] [bald_resolve_walk.Foreign ω] [bald_resolve_shards.Foreign ρ]
  {r : Reader σ τ} {us : List (BaldStage.Parsed τ)} {infos : Nat → FileInfo}
  {inputs : Inputs (σ := ω)} {d : Region ω} {keys : Keys}

/-- The views at the file and slot boundaries, uniform over the shard.
The numbering loop uses the slice of unkeyed original names, with no
wrap substitutions. Its successful callback laws are specified below. -/
structure Files (us : List (BaldStage.Parsed τ)) (infos : Nat → FileInfo)
    (inputs : Inputs (σ := ω)) (d : Region ω) (keyOf : KeyFn K)
    (rows : Nat → bald_resolve_shards.FileRows (σ := ρ) K) : Prop where
  same : inputs.files = d.names.files
  count : inputs.files.val.length = us.length
  few : us.length ≤ 2^32
  shard : d.shard.val < 16
  ordered : ∀ f < us.length, LinkObjects.orderedBindings (infos f) = true
  carried : ∀ (f : Nat) (u : BaldStage.Parsed τ), us[f]? = some u → ∃ v, inputs.files.val[f]? = some v ∧ Carried v u.file
  first : ∀ (f : Nat) (u : BaldStage.Parsed τ), us[f]? = some u → ∀ here, bald_resolve_walk.hereOf d.names f = some here →
    here.first = u.file.first_global
  scattered : ∀ (f : Nat) (u : BaldStage.Parsed τ), us[f]? = some u → Scatter keyOf d f u (rows f)
  ready : ∀ p ∈ spots d.span us.length, d.Ready p

/-- The translated number_names call. The catalog's atomic store does
not itself retain the new high word. The callback laws describe actual
storage reads on callback states, and published identifies the final
occurrence arrays with those passed to Names.number. -/
structure Numbering (us : List (BaldStage.Parsed τ)) (d : Region ω) (keyOf : KeyFn K)
    (rows : Nat → bald_resolve_shards.FileRows (σ := ρ) K) where
  S : Type
  N : Type
  sym : bald_resolve_names.number.Symbols S
  num : bald_resolve_names.number.Numbers N
  storage : S → Nat → List bald_resolve_walk.bald_resolve_occ.Occ
  inside : S → Nat → Prop
  table : N → bald_resolve_names.Name → Option Nat
  files : Std.Usize
  count : files.val = us.length
  keyed : Std.U32
  added : Std.U32
  start : S
  finish : S
  initial : N
  final : N
  view : S → bald_resolve_shards.ShardSymbols
  /-- The extracted view retains the original occurrences separately
  from mutable storage. All nonempty slices have unkeyed symbols. -/
  enter : ∀ {s f r t}, sym.enter s f = ok (r,t) →
    bald_resolve_shards.ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.enter (view s) f =
      ok (r,view t) ∧
    (view s).shard = d.shard ∧
    ((view s).per_file.val[f.val]?).map Prod.snd = (d.names.per_file.val[f.val]?).map Prod.snd ∧
    (∀ mask, (view s).unkeyed.val[f.val]? = some mask → mask.val.testBit d.shard.val = false →
      (d.span f.val).2 = 0) ∧
    d.stored (storage t) = d.stored (storage s) ∧ inside t f.val
  identity : ∀ s, sym.identity s =
    bald_resolve_shards.ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.identity (view s)
  /-- The occurrence read is the unkeyed FileRows entry at the published
  symbol index. No condition on the returned identity or assigned ID. -/
  entry : ∀ {s f a o}, inside s f → sym.identity s a = ok o →
    ∃ u, ∃ i : Std.Usize, ∃ w r, us[f]? = some u ∧ i.val < (rows f).metas.val.length ∧
      (bald_resolve_shards.shared keyOf).next (rows f) i = ok (w,r) ∧
      w.slot = 0#u32 ∧ (view s).occurrences.val[a.val]? = some w.entry ∧
      ∃ occ, (d.entries f)[(d.place (f,a.val)).2]? = some occ ∧ occ.sym = w.entry.sym
  number : ∀ {s f a l t}, inside s f → sym.number s a l = ok t →
    bald_resolve_shards.ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.number (view s) a l =
      ok (view t) ∧ inside t f ∧
    d.stored (storage t) = Function.update (d.stored (storage s)) (f,a.val) (some l.val)
  finds : Finds num table
  room : ∀ xs : List bald_resolve_names.Name, xs.Nodup →
    (∀ x ∈ xs, ∃ p ∈ spots d.span files.val, identityAt us (d.index us) p = some x) →
      keyed.val + xs.length < 2^32
  empty : ∀ x, table initial x = none
  ran : bald_resolve_names.number.number_names sym num start initial files keyed = ok (added,finish,final)
  published : storage finish = d.entries

variable {keyOf : KeyFn K} {rows : Nat → bald_resolve_shards.FileRows (σ := ρ) K}
  {extra : List ReadAt} {q : ReadAt}

/-- Discharge the identity part of Listed with the actual ShardSymbols
read and FileRows.next, including the offset by first_global. -/
theorem Numbering.listed (n : Numbering us d keyOf rows)
    (shard : d.shard.val < 16)
    (scatter : ∀ (f : Nat) (u : BaldStage.Parsed τ), us[f]? = some u → Scatter keyOf d f u (rows f)) :
    Listed n.sym d.span (identityAt us (d.index us)) (fun s => d.stored (n.storage s)) n.inside := by
  refine ⟨?_,?_,fun h ran => (n.number h ran).2⟩
  · intro s f r t call
    obtain ⟨ran,sh,offsets,empty,rest⟩ := n.enter call
    refine ⟨?_,rest⟩
    rcases bald_resolve_shards.enter_reads (by rw [sh]; exact shard) ran with
      ⟨mask,get,off,rfl,_⟩ | ⟨occs,os,l,h,get,lo,hi,zero,len,_⟩
    · rw [sh] at off
      exact Prod.ext rfl (empty mask get off).symm
    · rw [get,Option.map_some] at offsets
      obtain ⟨⟨_,_⟩,at_,rfl⟩ := Option.map_eq_some_iff.mp offsets.symm
      rw [sh] at lo hi
      refine Prod.ext zero ?_
      simp [len,Region.span,Region.bounds,at_,List.getD_eq_getElem?_getD,lo,hi]
  intro s f a o inside ran
  obtain ⟨u,i,w,r,file,lt,next_,zero,at_,occ,there,same⟩ := n.entry inside ran
  have h := scatter f u file
  have few := h.few
  obtain ⟨_,m,get,tells⟩ := bald_resolve_shards.next_tells next_ (by omega) h.lens
  have read := bald_resolve_shards.identity_reads tells at_
  rw [n.identity,read,ite_eq_left zero] at ran
  have eq : some (m.c,m.len) = o := by simpa using ran
  subst o
  rw [h.metadata,List.getElem?_map] at get
  obtain ⟨metaRow,atRow,rfl⟩ := Option.map_eq_some_iff.mp get
  have symbol := tells.sym
  rw [h.first] at symbol
  have idx : d.index us (f,a.val) = i.val := by
    simp [Region.index,file,there,same,symbol]
  simp [identityAt,idx,file,atRow,convertMeta]

theorem lookup (given : Given r us infos) (layouts : Layouts σ)
    (hash : KeysOf (σ := σ) r.storage keys) (n : Numbering us d keyOf rows)
    (shard : d.shard.val < 16)
    (scatter : ∀ (f : Nat) (u : BaldStage.Parsed τ), us[f]? = some u → Scatter keyOf d f u (rows f))
    (pass : DriverProductionNames.check keys us extra = true) (asked : q ∈ us.flatMap reads ++ extra)
    (short : (spelling q).length < 2^32) :
    Answer us infos (d.index us) (spots d.span us.length) (n.table n.final) (d.stored d.entries) keys q := by
  have ans := numbered_lookup layouts hash (parsed given) (n.listed shard scatter) n.finds n.room n.empty n.ran pass asked short
  rw [n.count,n.published] at ans
  exact ans

/-- The only selection data are the input coordinates, the ordinary ELF
row, its spelling and survival. No membership in a shard list is required. -/
def Offer (us : List (BaldStage.Parsed τ)) (infos : Nat → FileInfo) (inputs : Inputs (σ := ω))
    (text : List Nat) (f j : Nat) : Prop :=
  ∃ u s, us[f]? = some u ∧ Definition u (infos f) j s ∧ s.name = text ∧ Survives inputs f s

theorem one (given : Given r us infos) (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Files us infos inputs d keyOf rows) (selected : (lookOf keys).route (spelling q) = d.shard.val)
    {table} (answer : Answer us infos (d.index us) (spots d.span us.length) table (d.stored d.entries) keys q)
    {f j} (offer : Offer us infos inputs (spelling q) f j) :
    ∃ id, table (query keys q) = some id ∧ Located us inputs d.walk id f j ∧ d.Writes f j id := by
  obtain ⟨u,s,file,defn,named,alive⟩ := offer
  obtain ⟨_,_,delivered,_⟩ := given f u file
  have read := delivered.1
  have lt := (List.getElem?_eq_some_iff.mp file).1
  have ordered := files.ordered f lt
  have global : u.file.first_global.val ≤ j := by
    have iff_ := read.globals ordered j s defn.row
    have := defn.global
    omega
  obtain ⟨k,lo,hi,occ,at_,sym⟩ := (files.scattered f u file).selected files.shard defn read ordered
    (route := (lookOf keys).route) (routing layouts hash given file) (by rw [named,selected])
  obtain ⟨p,numbered,eq,visited⟩ := relative lt lo hi
  have pf : p.1 = f := congrArg Prod.fst eq
  have pk : (d.place p).2 = k := congrArg Prod.snd eq
  have idx : d.index us p = j - u.file.first_global.val := by
    simp [Region.index,pf,pk,file,at_,sym]
  have called : nameAt us infos (d.index us) p = some (spelling q) := by
    simp [nameAt,pf,file,idx,globals,List.getElem?_drop,Nat.add_sub_of_le global,
      Array.getElem?_toList,defn.row,named]
  obtain ⟨id,found,assigned⟩ := answer.assigned p numbered called
  have row : (d.entries p.1)[(d.place p).2]? = some occ := by rw [pf,pk]; exact at_
  have ready := files.ready p numbered
  refine ⟨id,found,locate file read defn alive (files.carried f u file) (lt.trans_le files.few)
    ?_ pf ready ⟨occ,row,sym⟩ assigned,?_⟩
  · rw [files.count]; exact visited
  · rw [← pf]
    apply d.writes ready assigned row sym
    rw [pf]
    intro here atFile
    rw [files.first f u file here atFile]
    exact global

/-- Read the query from the first occurrence's own string table. The
finite collision check covers it without any extra external query. -/
theorem all_offers (given : Given r us infos) (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Files us infos inputs d keyOf rows) (n : Numbering us d keyOf rows)
    (pass : DriverProductionNames.check keys us extra = true) {text f j}
    (selected : (lookOf keys).route text = d.shard.val)
    (left : Offer us infos inputs text f j) :
    ∃ q id, spelling q = text ∧ n.table n.final (query keys q) = some id ∧
      ∀ a i, Offer us infos inputs text a i → Located us inputs d.walk id a i ∧ d.Writes a i id := by
  have origin := left
  obtain ⟨u,s,file,defn,named,_⟩ := origin
  obtain ⟨_,_,delivered,_⟩ := given f u file
  have read := delivered.1
  have lt : j < u.file.symbols.val.length := by
    rw [read.symbols.1]; exact (Array.getElem?_eq_some_iff.mp defn.row).1
  have at_ := List.getElem?_eq_getElem lt
  let q : ReadAt := (u.file.strtab,u.file.symbols.val[j].st_name)
  have eq : spelling q = text := (read.symbols.2 j _ _ at_ defn.row).spelling.trans named
  have asked : q ∈ us.flatMap reads ++ extra := List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨u,List.mem_of_getElem? file,List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_of_getElem? at_,rfl⟩)⟩)
  have short : (spelling q).length < 2^32 := by
    obtain ⟨_,_,_,_,_,gnu,cache,scan,size,run,carry,convertMeta,ok_⟩ := parsed given f u file
    have aligned := parsed_rows layouts hash gnu cache scan size run carry convertMeta ok_
    have ordered := files.ordered f (List.getElem?_eq_some_iff.mp file).1
    have first : u.file.first_global.val ≤ j := by
      have iff_ := read.globals ordered j s defn.row
      have := defn.global
      omega
    have inList : (globals u (infos f))[j - u.file.first_global.val]? = some s := by
      rw [globals,List.getElem?_drop,Nat.add_sub_of_le first,Array.getElem?_toList,defn.row]
    have bound := (List.getElem?_eq_some_iff.mp inList).1
    rw [← aligned.length] at bound
    obtain ⟨t,get,_,match_⟩ := aligned.row _ _ (List.getElem?_eq_getElem bound)
    cases Option.some.inj (get.symm.trans inList)
    rw [eq,← named,← (Prod.mk.inj match_).2]
    exact UScalar.hBounds _
  have ans := lookup given layouts hash n files.shard files.scattered pass asked short
  have route : (lookOf keys).route (spelling q) = d.shard.val := by rw [eq,selected]
  rw [← eq] at left
  obtain ⟨id,h,_⟩ := one given layouts hash files route ans left
  refine ⟨q,id,eq,h,?_⟩
  intro a i offer
  rw [← eq] at offer
  obtain ⟨id',h',loc,write⟩ := one given layouts hash files route ans offer
  cases Option.some.inj (h.symm.trans h')
  exact ⟨loc,write⟩

/-- ProductionDuplicate needs coverage of all matching strong offers.
The external correspondence here concerns only ordered reference rows,
their spelling and survival, including any version-name policy. -/
theorem covers (given : Given r us infos) (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Files us infos inputs d keyOf rows) (n : Numbering us d keyOf rows)
    (pass : DriverProductionNames.check keys us extra = true) {text} {f j : Nat} (rs : DriverTwicePair.Rows) (nm : String)
    (selected : (lookOf keys).route text = d.shard.val)
    (origin : ∀ a os, rs[a]? = some os → ∀ i,
      (⟨nm,i,.regular false⟩ : CoreLink.Offer SystemLink.Claim) ∈ os → Offer us infos inputs text a i)
    {os : List (CoreLink.Offer SystemLink.Claim)} (row : rs[f]? = some os) (offered : ⟨nm,j,.regular false⟩ ∈ os) :
    ∃ id, Covers us inputs d.walk id rs nm := by
  obtain ⟨_,id,_,_,all⟩ := all_offers given layouts hash files n pass selected (origin f os row j offered)
  exact ⟨id,fun a l at_ i mem => (all a i (origin a l at_ i mem)).1⟩

theorem twice (given : Given r us infos) (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Files us infos inputs d keyOf rows) (n : Numbering us d keyOf rows)
    (pass : DriverProductionNames.check keys us extra = true) {text f j g k}
    (selected : (lookOf keys).route text = d.shard.val)
    (left : Offer us infos inputs text f j) (right : Offer us infos inputs text g k)
    (different : (f,j) ≠ (g,k)) :
    ∃ q id, spelling q = text ∧ n.table n.final (query keys q) = some id ∧
      Located us inputs d.walk id f j ∧ Located us inputs d.walk id g k ∧
      d.Writes f j id ∧ d.Writes g k id ∧
      (f,j) ∈ strongRows inputs d.walk id ∧ (g,k) ∈ strongRows inputs d.walk id ∧
      2 ≤ (strongRows inputs d.walk id).length := by
  obtain ⟨q,id,eq,h,all⟩ := all_offers given layouts hash files n pass selected left
  obtain ⟨a,wa⟩ := all f j left
  obtain ⟨b,wb⟩ := all g k right
  exact ⟨q,id,eq,h,a,b,wa,wb,a.member,b.member,DriverProductionDuplicate.pair a.member b.member different⟩

/-- Apply the bridge directly to the stamped output of eager expansion.
Both the ELF records and the objects are indexed by the same raw list. -/
theorem batch_twice {cmd i disk x paths raw} (batch : Batch r cmd i disk x paths raw)
    (small : ∀ item ∈ raw, item.bytes.size < 2^32)
    (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Files (raw.map DriverProductionRoot.Raw.object) (decoded raw) inputs d keyOf rows)
    (n : Numbering (raw.map DriverProductionRoot.Raw.object) d keyOf rows)
    (pass : DriverProductionNames.check keys (raw.map DriverProductionRoot.Raw.object) extra = true) {text f j g k}
    (selected : (lookOf keys).route text = d.shard.val)
    (left : Offer (raw.map DriverProductionRoot.Raw.object) (decoded raw) inputs text f j)
    (right : Offer (raw.map DriverProductionRoot.Raw.object) (decoded raw) inputs text g k)
    (different : (f,j) ≠ (g,k)) :
    let objects := raw.map DriverProductionRoot.Raw.object
    ∃ q id, spelling q = text ∧ n.table n.final (query keys q) = some id ∧
      Located objects inputs d.walk id f j ∧ Located objects inputs d.walk id g k ∧
      d.Writes f j id ∧ d.Writes g k id ∧
      (f,j) ∈ strongRows inputs d.walk id ∧ (g,k) ∈ strongRows inputs d.walk id ∧
      2 ≤ (strongRows inputs d.walk id).length :=
  twice (from_batch batch small) layouts hash files n pass selected left right different

#print axioms all_offers
#print axioms covers
#print axioms batch_twice
#print axioms Numbering.listed
#print axioms lookup
#print axioms one
#print axioms twice
end LinkReference.Equivalence.DriverBindOrigins
