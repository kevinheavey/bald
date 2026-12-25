import BindObjects

/-! The symbols that Bald visits for a name. The occurrences of a shard list the global symbols whose names belong to it, file
by file. Two of them have one number exactly if they have one name. So the walk sees the global symbols with a name, each once. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open bald_input_types (ObjectFile)
open Relr.Elf.Objects (FileInfo)
open LinkObjects (key)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_output_apply_types.Foreign τ]

/-- The name of the symbol at a place of the walk. `infos` are the files as the reference reads them before its edits. -/
def spelling (infos : Nat → FileInfo) (on : Contents) (p : Place) : List Nat :=
  (((infos p.1).symbols[(on.at_ p.1 p.2).symbol.val]?).map (·.name)).getD []

/-- What the first pass and the numbering of names deliver for one shard. -/
structure Occurs (inputs : Inputs (σ := σ)) (on : Contents) (infos : Nat → FileInfo) (route : List Nat → Nat) (sh : Nat) : Prop where
  sizes : ∀ (a : Nat) v, inputs.files.val[a]? = some v → v.symbols.val.length = (infos a).symbols.size
  bytes : ∀ (a i : Nat) s, a < inputs.files.val.length → (infos a).symbols[i]? = some s → ∀ x ∈ s.name, x < 256
  /-- The occurrences of a file in the shard are its global symbols with a name of the shard, in order. -/
  listed : ∀ a < inputs.files.val.length, ((spots a (on.span a).1 (on.span a).2).map fun p => (on.at_ p.1 p.2).symbol.val) =
    ((infos a).symbols.toList.indexed.filter fun x => x.2.binding != 0 && route x.2.name == sh).map Prod.fst
  /-- `one_global` in NumberedNames.lean, for names that differ in hash or length. -/
  numbers : ∀ p ∈ places on inputs.files.val.length, ∀ q ∈ places on inputs.files.val.length,
    nameAt on p = nameAt on q ↔ spelling infos on p = spelling infos on q

variable {inputs : Inputs (σ := σ)} {on : Contents} {infos : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat}

private theorem in_places {a n : Nat} (lt : a < n) {p : Place} (m : p ∈ spots a (on.span a).1 (on.span a).2) : p ∈ places on n :=
  List.mem_flatMap.mpr ⟨a,List.mem_range.mpr lt,m⟩

private theorem occurrence (h : Occurs inputs on infos route sh) {a : Nat} (lt : a < inputs.files.val.length) {p : Place}
    (m : p ∈ spots a (on.span a).1 (on.span a).2) : p.1 = a ∧ ∃ s, (infos a).symbols[(on.at_ p.1 p.2).symbol.val]? = some s ∧
      s.binding ≠ 0 ∧ route s.name = sh ∧ spelling infos on p = s.name := by
  have file : p.1 = a := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
  have here : (on.at_ p.1 p.2).symbol.val ∈ (spots a (on.span a).1 (on.span a).2).map fun p => (on.at_ p.1 p.2).symbol.val :=
    List.mem_map.mpr ⟨p,m,rfl⟩
  rw [h.listed a lt] at here
  obtain ⟨⟨i,s⟩,mem,eq⟩ := List.mem_map.mp here
  obtain ⟨at_,q⟩ := List.mem_filter.mp mem
  rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at at_
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at q
  dsimp only at eq
  rw [eq] at at_
  exact ⟨file,s,at_,q.1,q.2,by rw [spelling,file,← file,← file] at *; simp_all⟩

/-- The walk visits each global symbol with the name once, in the order of the file. -/
theorem Occurs.visits (h : Occurs inputs on infos route sh) {p : Place} (here : p ∈ places on inputs.files.val.length) {a : Nat} {v}
    (file : inputs.files.val[a]? = some v) :
    visited inputs on (nameAt on p) a = (called (infos a) (key (spelling infos on p))).map fun x => look v (maskOf inputs a) (on.leaves a) a x.1 := by
  have lt := (List.getElem?_eq_some_iff.mp file).1
  obtain ⟨c,inside,mine⟩ := List.mem_flatMap.mp here
  obtain ⟨_,s0,at0,_,route0,name0⟩ := occurrence h (List.mem_range.mp inside) mine
  have small0 := h.bytes c _ s0 (List.mem_range.mp inside) at0
  -- What the walk makes of a place is what `look` says of its symbol.
  have rows : visited inputs on (nameAt on p) a = ((((spots a (on.span a).1 (on.span a).2).filter fun q => nameAt on q == nameAt on p).map
      fun q => (on.at_ q.1 q.2).symbol.val).map fun i => look v (maskOf inputs a) (on.leaves a) a i) := by
    rw [visited,List.map_map,← List.filterMap_eq_map]
    refine List.filterMap_congr fun q m => ?_
    obtain ⟨fq,s,atq,_⟩ := occurrence h lt (List.mem_filter.mp m).1
    have len : (on.at_ q.1 q.2).symbol.val < v.symbols.val.length := by
      rw [h.sizes a v file]; exact (Array.getElem?_eq_some_iff.mp atq).1
    obtain ⟨x,there⟩ : ∃ x, v.symbols.val[(on.at_ q.1 q.2).symbol.val]? = some x := ⟨_,List.getElem?_eq_getElem len⟩
    simp only [bald_resolve_walk.row,look,Function.comp,Option.bind_eq_bind]
    rw [there,show inputs.files.val[q.1]? = some v from fq ▸ file]
    rw [fq] at there
    simp only [Option.bind_some,Option.getD_some,fq,there]
  have named : ((spots a (on.span a).1 (on.span a).2).filter fun q => nameAt on q == nameAt on p).map (fun q => (on.at_ q.1 q.2).symbol.val) =
      (((spots a (on.span a).1 (on.span a).2).map fun q => (on.at_ q.1 q.2).symbol.val).filter
        fun i => (((infos a).symbols[i]?).map (·.name)).getD [] == spelling infos on p) := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun q m => ?_
    obtain ⟨fq,s,atq,_,_,nq⟩ := occurrence h lt m
    have one := h.numbers q (in_places lt m) p here
    simp only [Function.comp,atq,Option.map_some,Option.getD_some,← nq]
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; exact one
  rw [rows,named,h.listed a lt,List.filter_map,List.filter_filter,called,List.map_map]
  congr 1
  refine List.filter_congr fun x m => ?_
  obtain ⟨i,s⟩ := x
  rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at m
  simp only [Function.comp,m,Option.map_some,Option.getD_some]
  by_cases same : s.name = spelling infos on p
  · have : route s.name = sh := by rw [same,name0]; exact route0
    rw [beq_iff_eq.mpr same,beq_iff_eq.mpr this,beq_iff_eq.mpr (congrArg key same),Bool.and_true,Bool.true_and]
  · have : key s.name ≠ key (spelling infos on p) := fun e =>
      same (LinkObjects.key_unique (h.bytes a i s lt m) (by rw [name0]; exact small0) e)
    rw [beq_eq_false_iff_ne.mpr same,beq_eq_false_iff_ne.mpr this,Bool.and_false,Bool.false_and]

#print axioms Occurs.visits

/-! ## All names of a shard -/

/-- The objects of a link. File `a` of Bald is file `slots[a]` of `held`, the files of the request. `infos` and `after` are the
file as the reference reads it before and after its edits, and `symbols` has the new numbers of its symbols. -/
structure Files (τ : Type) [bald_output_apply_types.Foreign τ] (inputs : Inputs (σ := σ)) (on : Contents) (held : List ByteArray) (lost : List Nat)
    (slots : List Nat) (note : Option Nat) (infos after : Nat → FileInfo) (symbols : Nat → Nat → Nat) : Prop where
  length : slots.length = inputs.files.val.length
  few : inputs.files.val.length ≤ 2^32
  once : (slots ++ note.toList).Nodup
  note : ∀ n k, note = some n → reads held k lost n = []
  file : ∀ (a : Nat) n v, slots[a]? = some n → inputs.files.val[a]? = some v → ∃ (u : BaldStage.Parsed τ) (old new : ByteArray) (place : Nat → Nat),
    held[n]? = some new ∧ Relr.Elf.Objects.readInfoAs 8 1 new = .ok (after a) ∧ (infos a).symbols.size ≤ 2^32 ∧
    OneObject v u old new (infos a) (after a) place (symbols a) n lost (maskOf inputs a) (on.leaves a)

variable {held : List ByteArray} {lost_ slots : List Nat} {note : Option Nat} {after : Nat → FileInfo} {symbols : Nat → Nat → Nat}

theorem Files.objects (h : Files τ inputs on held lost_ slots note infos after symbols) (occurs : Occurs inputs on infos route sh)
    {p : Place} (here : p ∈ places on inputs.files.val.length) :
    Objects τ inputs on (nameAt on p) held (key (spelling infos on p)) lost_ slots note after symbols := by
  refine ⟨h.length,h.few,h.once,fun n => h.note n _,fun a n v slot file => ?_⟩
  obtain ⟨u,old,new,place,have_,read,small,one⟩ := h.file a n v slot file
  exact ⟨u,old,new,infos a,place,have_,read,small,one,occurs.visits here file⟩

open LinkObjects in
/-- Every name of a shard gets the definition that the reference picks from the same objects, or is reported if the reference
has two strong ones. `BindObjects` has the statement for one name. -/
theorem Files.winners (h : Files τ inputs on held lost_ slots note infos after symbols) (occurs : Occurs inputs on infos route sh)
    {T R : Type} {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {shows : T → Nat → Option (bald_resolve_types.Global (σ := σ))}
    {Inv : T → Option Nat → List Place → Prop} {Does : Place → bald_resolve_types.Global (σ := σ) → bald_resolve_types.Global (σ := σ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out)
    {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {xs}
    (static : LinkReference.Targets.Static mode) (decoded : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (files : held = reg ++ arc) {more : List Nat} (dropped : lost_ = LinkResolve.discarded i ++ more)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔ n ∈ slots ∨ note = some n)
    (single : ((LinkResolve.select i).map LinkResolve.Object.fileSlot).Nodup)
    (follows : ∀ files : List Nat, (LinkResolve.select i).map LinkResolve.Object.fileSlot = none :: files.map some → ∀ nm, Follows inputs on nm files slots)
    (powers : ∀ nm, ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm, o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k) :
    ∃ ids, Heard hears r ids out.2.2.2 ∧ ∀ p ∈ places on inputs.files.val.length, ∀ n, spelling infos on p = n → n ≠ [] →
      (∀ a ∈ opt.definitions, a.name.bytes ≠ n) →
      (nameAt on p ∈ ids ↔ inputs.policy.allow_multiple_def = false ∧
        2 ≤ (LinkResolve.strong (LinkReference.Selector.rows (LinkResolve.ordinaryDefs (rest i more)) (key n))).length) ∧
      (inputs.policy.allow_multiple_def = true ∨ ¬2 ≤ (LinkResolve.strong (LinkReference.Selector.rows (LinkResolve.ordinaryDefs (rest i more)) (key n))).length →
        ∃ g c, shows out.1 (nameAt on p) = some g ∧ Holds g c ∧
          Agree (rowOf slots after symbols) (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (rest i more) (key n) c
            (LinkResolve.Visit.winnerOf (rest i more) (key n))) := by
  subst files dropped
  obtain ⟨ids,heard,all⟩ := Objects.winner (τ := τ) laws steady plain h.few inv empty ran static decoded selected single follows
  refine ⟨ids,heard,fun p here n is full free => ?_⟩
  subst is
  obtain ⟨a,inside,mine⟩ := List.mem_flatMap.mp here
  obtain ⟨_,s,at_,_,_,spelled⟩ := occurrence occurs (List.mem_range.mp inside) mine
  have small : ∀ x ∈ spelling infos on p, x < 256 := by rw [spelled]; exact occurs.bytes a _ s (List.mem_range.mp inside) at_
  exact all p here _ (external_key small full) (fun a m e => free a m (key_unique a.name.small small e)) (h.objects occurs here) (powers _)

#print axioms Files.winners

open LinkObjects in
/-- The reference refuses a name with a weak and a GNU unique definition in LLD mode. So a link that both linkers accept has the
names that the walk needs (`Plain`). -/
theorem Files.plain (h : Files τ inputs on held lost_ slots note infos after symbols) (occurs : Occurs inputs on infos route sh)
    {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {xs}
    (static : LinkReference.Targets.Static mode) (decoded : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (files : held = reg ++ arc) {more : List Nat} (dropped : lost_ = LinkResolve.discarded i ++ more)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔ n ∈ slots ∨ note = some n)
    (ranked : opt.ranked i = true) (flavor : inputs.policy.lld_duplicates = true → opt.flavor = some .lld)
    (single : inputs.policy.allow_multiple_def = false) (full : ∀ p ∈ places on inputs.files.val.length, spelling infos on p ≠ []) :
    Plain inputs on := by
  subst files dropped
  intro l n o m unique
  refine ⟨single,fun p m' => ?_⟩
  obtain ⟨q,listed,_⟩ := List.mem_filterMap.mp m
  obtain ⟨here,named⟩ := List.mem_filter.mp listed
  obtain rfl : nameAt on q = n := by simpa using named
  obtain ⟨a,inside,mine⟩ := List.mem_flatMap.mp here
  obtain ⟨_,s,at_,_,_,spelled⟩ := occurrence occurs (List.mem_range.mp inside) mine
  have small : ∀ x ∈ spelling infos on q, x < 256 := by rw [spelled]; exact occurs.bytes a _ s (List.mem_range.mp inside) at_
  have name_ := (h.objects occurs here).name
  have has {v} (m : v ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on q)) (live : v.live = true) :=
    name_.has static decoded (external_key small (full q here)) selected m live
  by_contra weak
  have weak : p.weak = true := by simpa using weak
  have live : o.live = true ∧ o.sym.st_info.val / 16 = 10 := by
    simp only [Visit.unique,Visit.strong,Bool.and_eq_true,beq_iff_eq] at unique
    exact ⟨unique.1.1.1,unique.2⟩
  have live' : p.live = true ∧ p.sym.st_info.val / 16 = 2 := by
    simp only [Visit.weak,Bool.and_eq_true,beq_iff_eq] at weak
    exact ⟨weak.1.1,weak.2⟩
  obtain ⟨mo,ko⟩ := has m live.1
  obtain ⟨mp,kp⟩ := has m' live'.1
  have := LinkOptions.ranked_exact.mp ranked (flavor l) _ (List.mem_filter.mp mo).1 _ (List.mem_filter.mp mp).1 (ko.trans kp.symm) ((name_.binding o m).trans live.2)
  rw [LinkResolve.Defn.weak,name_.binding p m',live'.2] at this
  cases this

#print axioms Files.plain
end bald_resolve_walk
