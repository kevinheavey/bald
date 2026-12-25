import BindFinish
import BindDefinition
import LinkReferenceCommanded

/-! From the objects to the finished table, in the form in which stage 81 has to deliver it. -/
open Aeneas Aeneas.Std Result
namespace BindFinish
open bald_resolve_walk (Holds Choice Agree Leaves rest Together Occurs Contents Inputs Place places nameAt symbolsOf rowOf spelling Visit)
open bald_resolve_assign (At Settled Three latest)
open LinkObjects (key decodeWith ReadMode LinkOptions)
open Relr.Elf.Objects (FileInfo)
variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ] [bald_output_apply_types.Foreign α]

/-- A finished definition in the types of the other stages. A static link has no definitions in shared objects. -/
def last : Assign.Definition → bald_output_apply_types.bald_resolve_types.Definition
  | .Section s => .Section ⟨s.file,s.sym⟩
  | .Common size align => .Common size align
  | .Absolute value size kind named => .Absolute value size kind named
  | .LinkerDefined => .LinkerDefined
  | .DeferredUndef => .DeferredUndef
  | .DiscardedCommon size => .DiscardedCommon size
  | _ => .WeakUndef

private theorem Walked.shown {a : Assign.Definition} {b : Walk.Definition} (h : Walked a b)
    (kind : (∃ s, b = .Section s) ∨ ∃ size align, b = .Common size align) : last a = bald_resolve_walk.shown b := by
  cases h with
  | placed one two => simp only [last,bald_resolve_walk.shown,one,two]
  | common => rfl
  | _ => simp at kind

/-- The name ends up without a definition. -/
def Missing (d : Assign.Definition) : Prop := last d = .WeakUndef ∨ last d = .DeferredUndef

variable {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}

/-- A name keeps its number to the end. -/
theorem kept {may must bounds xs shards gs shards' gs'} (s : Settled look spell may must bounds xs shards gs shards' gs') {n : List Nat}
    {g : Assign.Global (σ := σ)} (here : At look shards gs n = some g) : ∃ g', At look shards' gs' n = some g' := by
  unfold At at here ⊢
  cases l : look shards n with
  | none => rw [l] at here; simp at here
  | some i =>
    rw [s.numbers n i l]
    obtain ⟨g',at_,_⟩ := (s.tabled n i).mp (s.numbers n i l)
    exact ⟨g',at_⟩

variable {inputs : Inputs (σ := ρ)} {on : Contents} {us : List (BaldStage.Parsed α)} {m : BaldStage.Match} {held : List ByteArray}
  {lost : List Nat} {infos after : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat}

/-- **The finished global of a name that an object uses has the definition of the reference.** `h` and `c` are what the walk
over the shard made of it (`Files.winners`), and `g` is the same global in the table that `settle` starts with. Left out are
names that --defsym defines, and GNU ld's default bounds. If the program cannot contain that definition, Bald takes one of the
rest. A name stays undefined only if the reference has nothing for it that the program can contain. If the reference has nothing at
all, the linker defines each name of `must`. It defines a name itself only if the program can contain no definition of it. -/
theorem definition (t : Together inputs on us m held lost infos after) (occurs : Occurs inputs on infos route sh)
    {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {ys} {more : List Nat}
    (decoded : decodeWith reg arc opt mode = .ok (i,ps,ys)) {p : Place} (place : p ∈ places on inputs.files.val.length)
    {h : Walk.Global (σ := ρ)} {c : Choice} (holds : Holds h c)
    (agree : Agree (rowOf m.slots after m.symbol) (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (rest i more)
      (key (spelling infos on p)) c (LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p))))
    (left : Leaves i ps more) (has : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.live = true →
      rowOf m.slots after m.symbol o ∈ rest i more ∧ (rowOf m.slots after m.symbol o).key = key (spelling infos on p))
    {may must bounds xs shards gs shards' gs'} (s : Settled look spell may must bounds xs shards gs shards' gs')
    {g : Assign.Global (σ := σ)} (here : At look shards gs (spelling infos on p) = some g) (same : Walked g.def h.def) (rank : g.rank = h.rank)
    (free : bounds = true → ¬ Three (spelling infos on p)) (undefined : latest xs (spelling infos on p) = none) :
    ∃ g', At look shards' gs' (spelling infos on p) = some g' ∧
      (BaldStage.SameDefinition us m i ps (spelling infos on p) (last g'.def) ∨ BaldStage.Passes us m i ps (spelling infos on p) (last g'.def)) ∧
      (Missing g'.def → ∀ t, LinkPlan.oracle i (key (spelling infos on p)) = some t → BaldStage.Unplaced i ps t) ∧
      (LinkPlan.oracle i (key (spelling infos on p)) = none → must (spelling infos on p) → last g'.def = .LinkerDefined) ∧
      (last g'.def = .LinkerDefined → LinkReference.Steady.Vacant i ps (spelling infos on p)) ∧ (Missing g'.def → g'.rank = 0#u8) := by
  have walk := t.definition occurs decoded place holds agree left has
  obtain ⟨g',there⟩ := kept s here
  refine ⟨g',there,?_⟩
  by_cases zero : g.rank = 0#u8
  · -- No object defines the name, so the reference has nothing for it.
    have none_ : LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p)) = none := by
      have r := holds.empty.mp (rank.symm.trans zero)
      generalize LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p)) = w at agree
      cases agree <;> first | rfl | (exfalso; simp at r)
    have open_ : ∀ x, At look shards gs (spelling infos on p) = some x → x.rank = 0#u8 := fun x f => by
      obtain rfl := Option.some.inj (here.symm.trans f); exact zero
    have empty : g.def = .WeakUndef := by
      have d := holds.1
      rw [none_] at agree
      cases agree
      generalize g.def = e at same
      rw [d] at same
      cases same; rfl
    obtain ⟨rank_,def_⟩ := s.rest _ g' free undefined open_ there
    have : g'.def = .WeakUndef ∨ g'.def = .LinkerDefined ∨ g'.def = .DeferredUndef := by
      rcases def_ with ⟨x,f,e⟩ | e | ⟨e,-⟩ | e
      · obtain rfl := Option.some.inj (here.symm.trans f); exact .inl (e.trans empty)
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
    refine ⟨?_,fun _ t win => left.missing none_ win,fun _ sure => by rw [s.sure _ g' free undefined open_ there sure]; rfl,fun _ => left.vacant none_,fun _ => rank_⟩
    cases win : LinkPlan.oracle i (key (spelling infos on p)) with
    | none =>
      left
      rcases this with e | e | e <;> rw [e] <;> intro d some_ <;> rw [win] at some_ <;> cases some_
    | some t =>
      refine .inr ⟨t,win,left.missing none_ win,fun s is => ?_⟩
      rcases this with e | e | e <;> rw [e] at is <;> cases is
  · obtain ⟨x,f,e,-⟩ := s.object _ g free undefined here zero
    obtain rfl := Option.some.inj (there.symm.trans f)
    rw [e]
    have shows : last g.def = bald_resolve_walk.shown h.def := by
      have d := holds.1
      refine same.shown ?_
      rw [d]
      generalize LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p)) = w at agree
      cases agree with
      | none => exact absurd (rank.trans (holds.empty.mpr rfl)) zero
      | weak | strong => exact .inl ⟨_,rfl⟩
      | common => exact .inr ⟨_,_,rfl⟩
    have made : last g.def ≠ .LinkerDefined := by rw [shows]; unfold bald_resolve_walk.shown; split <;> simp
    have solid : ¬Missing g.def := fun gone => by
      have d := holds.1
      generalize g.def = a at same gone
      generalize LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p)) = w at agree
      cases agree with
      | none => exact absurd (rank.trans (holds.empty.mpr rfl)) zero
      | weak | strong | common =>
        rw [d] at same
        cases same
        simp [Missing,last] at gone
    refine ⟨by rw [shows]; exact walk,fun gone => absurd gone solid,fun nothing => ?_,fun own => absurd own made,fun gone => absurd gone solid⟩
    · have none_ := left.unnamed nothing
      rw [none_] at agree
      cases agree
      exact absurd (rank.trans (holds.empty.mpr rfl)) zero

/-- What the reference takes for a name of the command line: a constant outside of all parts. -/
private theorem constant {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {ys}
    (static_ : LinkReference.Targets.Static mode) (decoded : decodeWith reg arc opt mode = .ok (i,ps,ys))
    (simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = []) {a : LinkObjects.Assignment} (mem : a ∈ opt.definitions)
    (once : (opt.definitions.map (·.name.bytes)).Nodup) :
    LinkPlan.oracle i (key a.name.bytes) = some a.defn ∧ ∀ p ∈ ps, p.block.id ≠ a.defn.sectionId :=
  ⟨LinkReference.Targets.commanded static_ decoded simple mem once (LinkObjects.external_key a.name.small a.name.named),
    fun p m eq => ((LinkReference.Targets.read static_ decoded).parts p m).1.1 eq⟩

/-- **The last --defsym of a name counts in both linkers.** The reference refuses a name with several. -/
theorem defsym {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {ys}
    (static_ : LinkReference.Targets.Static mode) (decoded : decodeWith reg arc opt mode = .ok (i,ps,ys))
    (simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = []) (once : (opt.definitions.map (·.name.bytes)).Nodup)
    {may must bounds xs shards gs shards' gs'} (s : Settled look spell may must bounds xs shards gs shards' gs') {n : List Nat} {v : Std.U64}
    (free : bounds = true → ¬ Three n) (given : latest xs n = some v) (same : ∃ a ∈ opt.definitions, a.name.bytes = n ∧ a.value = v.val) :
    ∃ g', At look shards' gs' n = some g' ∧ BaldStage.SameDefinition us m i ps n (last g'.def) ∧ ¬Missing g'.def ∧ LinkPlan.oracle i (key n) ≠ none ∧
      last g'.def ≠ .LinkerDefined := by
  obtain ⟨g,at_,def_,-⟩ := s.defsym n v free given
  obtain ⟨a,mem,rfl,value⟩ := same
  obtain ⟨win,out⟩ := constant static_ decoded simple mem once
  exact ⟨g,at_,by rw [def_]; exact ⟨_,win,value,out⟩,by rw [def_]; simp [Missing,last],by rw [win]; simp,by rw [def_]; simp [last]⟩

/-- **GNU ld's default bounds are the linker's own names.** The reference has no object's definition of them: either it
got the linker's own (`Supplied`), or nothing defines the name. -/
theorem bound {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {ys}
    (static_ : LinkReference.Targets.Static mode) (decoded : decodeWith reg arc opt mode = .ok (i,ps,ys))
    (simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = []) (once : (opt.definitions.map (·.name.bytes)).Nodup)
    {may must xs shards gs shards' gs'} (s : Settled look spell may must true xs shards gs shards' gs') {n : List Nat} (three : Three n)
    (given : (∃ a ∈ opt.definitions, a.name.bytes = n) ∨ LinkPlan.oracle i (key n) = none) :
    ∃ g', At look shards' gs' n = some g' ∧ BaldStage.SameDefinition us m i ps n (last g'.def) ∧ last g'.def = .LinkerDefined := by
  obtain ⟨g,at_,def_,-⟩ := s.own rfl n three
  refine ⟨g,at_,?_,by rw [def_]; rfl⟩
  rw [def_]
  intro t some_
  rcases given with ⟨a,mem,rfl⟩ | none_
  · obtain ⟨win,out⟩ := constant static_ decoded simple mem once
    obtain rfl := Option.some.inj (win.symm.trans some_)
    exact out
  · rw [none_] at some_; cases some_

#print axioms defsym
#print axioms bound
#print axioms kept
#print axioms definition
end BindFinish
