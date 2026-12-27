import DriverNumberedOriginsReads
import DriverNumberedOriginsTables
import DriverBindNumberingNames

/-! Use the stamped Batch and the row argument of DriverBindOrigins.twice
on the visit domain of the *reached* cursor. Numbering.identity in the
older interface quantifies even over stale cursors after empty enters.
Here the actual guard is kept and only the writes on visited spots need
to be published. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence DriverBindOrigins DriverReadJoin DriverProductionNames
open DriverProductionDuplicate
open DriverBindNumbering (Occurrences)
open bald_input_parse (Layouts KeysOf lookOf)
open bald_resolve_walk (Inputs Carried)
open bald_resolve_names (spots)
open Relr.Elf.Objects (FileInfo)
namespace DriverNumberedOrigins

variable {σ τ ω ρ K : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  [bald_output_apply_types.Foreign τ] [bald_resolve_walk.Foreign ω] [bald_resolve_shards.Foreign ρ]
  {r : Reader σ τ} {us : List (BaldStage.Parsed τ)} {infos : Nat → FileInfo}
  {inputs : Inputs (σ := ω)} {d : Region ω} {keys : Keys}
  {keyOf : KeyFn K} {source : Nat → bald_resolve_shards.FileRows (σ := ρ) K}
  {occ : Occurrences}

/-- Same files, slots and scatter across the independent catalog roots.
The row metadata come from the parsed objects. No shard assignment,
numbered table, occurrence ID or slot value is a field. -/
structure Aligned (occ : Occurrences) (us : List (BaldStage.Parsed τ)) (infos : Nat → FileInfo)
    (inputs : Inputs (σ := ω)) (d : Region ω) (keyOf : KeyFn K)
    (source : Nat → bald_resolve_shards.FileRows (σ := ρ) K) : Prop where
  storage : Storage occ us d keyOf source
  same : inputs.files = d.names.files
  count : inputs.files.val.length = us.length
  few : us.length ≤ 2^32
  ordered : ∀ f < us.length, LinkObjects.orderedBindings (infos f) = true
  carried : ∀ (f : Nat) u, us[f]? = some u → ∃ v, inputs.files.val[f]? = some v ∧ Carried v u.file
  first : ∀ (f : Nat) u, us[f]? = some u → ∀ here, bald_resolve_walk.hereOf d.names f = some here →
    here.first = u.file.first_global
  metadata : ∀ (f : Nat) u, us[f]? = some u →
    (source f).first = u.file.first_global ∧
    (source f).metas.val = u.file.gsym_meta.val.map convertMeta ∧
    (source f).first.val + (source f).metas.val.length < 2^32 ∧
    ∀ m ∈ (source f).metas.val, m.len.val < 2147483647

theorem Aligned.files (a : Aligned occ us infos inputs d keyOf source)
    (hs : d.shard.val < 16) (ready : ∀ p ∈ spots d.span us.length, d.Ready p) :
    Files us infos inputs d keyOf source := by
  refine ⟨a.same,a.count,a.few,hs,a.ordered,a.carried,a.first,?_,ready⟩
  intro f u file
  obtain ⟨h,m,b,l⟩ := a.metadata f u file
  exact a.storage.scattered file h m b l

/-- Aeneas returns ok () for AtomicU64.store. Require visibility of the
observed high-word stores, without constraining any unvisited slot. -/
def Published (d : Region ω) (count : Nat) (w : DriverBindNumbering.Walk) : Prop :=
  ∀ p ∈ spots d.span count, ∀ k, w.got p = some k → d.stored d.entries p = some k

theorem visible {table q w} (pub : Published d us.length w)
    (ans : Answer us infos (d.index us) (spots d.span us.length) table w.got keys q) :
    Answer us infos (d.index us) (spots d.span us.length) table (d.stored d.entries) keys q := by
  have assigned : ∀ p ∈ spots d.span us.length,
      DriverProductionNames.nameAt us infos (d.index us) p = some (spelling q) →
      ∃ k, table (query keys q) = some k ∧ d.stored d.entries p = some k := by
    intro p mem eq
    obtain ⟨k,get,write⟩ := ans.assigned p mem eq
    exact ⟨k,get,pub p mem k write⟩
  refine ⟨ans.positions,assigned,?_,ans.miss⟩
  intro k
  constructor
  · intro hit
    obtain ⟨p,mem,eq,write⟩ := (ans.hit k).mp hit
    exact ⟨p,mem,eq,pub p mem k write⟩
  · rintro ⟨p,mem,eq,get⟩
    obtain ⟨i,hit,at_⟩ := assigned p mem eq
    cases Option.some.inj (at_.symm.trans get)
    exact hit

/-- Recover the first symbol's own query, as in BindOrigins.all_offers,
before applying the actual serial lookup. -/
theorem asked (given : Given r us infos) (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Files us infos inputs d keyOf source) {text f j}
    (left : Offer us infos inputs text f j) :
    ∃ q ∈ us.flatMap DriverProductionNames.reads, spelling q = text ∧ (spelling q).length < 2^32 := by
  obtain ⟨u,s,file,defn,named,_⟩ := left
  obtain ⟨_,_,delivered,_⟩ := given f u file
  have read := delivered.1
  have lt : j < u.file.symbols.val.length := by
    rw [read.symbols.1]; exact (Array.getElem?_eq_some_iff.mp defn.row).1
  have at_ := List.getElem?_eq_getElem lt
  let q : ReadAt := (u.file.strtab,u.file.symbols.val[j].st_name)
  have eq : spelling q = text := (read.symbols.2 j _ _ at_ defn.row).spelling.trans named
  have asked : q ∈ us.flatMap DriverProductionNames.reads := List.mem_flatMap.mpr
    ⟨u,List.mem_of_getElem? file,List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_of_getElem? at_,rfl⟩)⟩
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
  exact ⟨q,asked,eq,short⟩

open private DriverProductionDuplicate.pair from DriverProductionDuplicate in
theorem both {text f j g k table q}
    (given : Given r us infos) (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Files us infos inputs d keyOf source)
    (selected : (lookOf keys).route text = d.shard.val)
    (eq : spelling q = text)
    (ans : Answer us infos (d.index us) (spots d.span us.length) table (d.stored d.entries) keys q)
    (left : Offer us infos inputs text f j) (right : Offer us infos inputs text g k)
    (different : (f,j) ≠ (g,k)) :
    ∃ id, table (query keys q) = some id ∧
      Located us inputs d.walk id f j ∧ Located us inputs d.walk id g k ∧
      d.Writes f j id ∧ d.Writes g k id ∧
      (f,j) ∈ strongRows inputs d.walk id ∧ (g,k) ∈ strongRows inputs d.walk id ∧
      2 ≤ (strongRows inputs d.walk id).length ∧
      ∀ (rs : DriverTwicePair.Rows) nm,
        (∀ a os, rs[a]? = some os → ∀ i,
          (⟨nm,i,.regular false⟩ : CoreLink.Offer SystemLink.Claim) ∈ os → Offer us infos inputs text a i) →
        Covers us inputs d.walk id rs nm := by
  subst text
  obtain ⟨id,hit,l,lw⟩ := one given layouts hash files selected ans left
  have all : ∀ a i, Offer us infos inputs (spelling q) a i →
      Located us inputs d.walk id a i ∧ d.Writes a i id := by
    intro a i offered
    obtain ⟨z,at_,loc,write⟩ := one given layouts hash files selected ans offered
    cases Option.some.inj (hit.symm.trans at_)
    exact ⟨loc,write⟩
  obtain ⟨b,bw⟩ := all g k right
  exact ⟨id,hit,l,b,lw,bw,l.member,b.member,DriverProductionDuplicate.pair l.member b.member different,
    fun _ _ origin a os row i mem => (all a i (origin a os row i mem)).1⟩

#print axioms Aligned.files
#print axioms visible
#print axioms asked
#print axioms both
end DriverNumberedOrigins
