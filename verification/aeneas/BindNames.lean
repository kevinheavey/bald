import BoundOptions
import BindJoined

/-! `Bound.names` and `Interned`: what stage 81 delivers about the names of symbols, in the types of the later stages. -/
open Aeneas Aeneas.Std Result
namespace BindFinish
open bald_resolve_walk (Holds Choice Agree Together Occurs Contents Inputs Place places spots nameAt symbolsOf rowOf spelling Called)
open LinkObjects (key)
open Relr.Elf.Objects (FileInfo Symbol)
variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ] [bald_output_apply_types.Foreign α]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : Inputs (σ := ρ)} {on : Contents} {infos after : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat}

/-- Every global symbol of a file has a place in the walk of its shard. -/
theorem place_of (occurs : Occurs inputs on infos route sh) {a i : Nat} (lt : a < inputs.files.val.length) {s : Symbol}
    (here : (infos a).symbols[i]? = some s) (global : s.binding ≠ 0) (mine : route s.name = sh) :
    ∃ p ∈ places on inputs.files.val.length, p.1 = a ∧ (on.at_ p.1 p.2).symbol.val = i ∧ spelling infos on p = s.name := by
  have mem : i ∈ ((infos a).symbols.toList.indexed.filter fun x => x.2.binding != 0 && route x.2.name == sh).map Prod.fst :=
    List.mem_map.mpr ⟨(i,s),List.mem_filter.mpr ⟨List.mk_mem_indexed_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact here),by simp [global,mine]⟩,rfl⟩
  rw [← occurs.listed a lt] at mem
  obtain ⟨p,m,number⟩ := List.mem_map.mp mem
  have file : p.1 = a := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
  refine ⟨p,List.mem_flatMap.mpr ⟨a,List.mem_range.mpr lt,m⟩,file,number,?_⟩
  rw [spelling,number,file,here]; rfl

/-- The finished table in the types of the later stages. The files have the numbers that the walks gave their symbols. -/
structure Carried (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) (gs : List (Assign.Global (σ := σ)))
    (inputs : Inputs (σ := ρ)) (on : Nat → Contents) (base : Nat → Nat) (us : List (BaldStage.Parsed α)) (b : BaldStage.Binding α) : Prop where
  size : b.globals.length = gs.length
  global : ∀ (i : Nat) g u, gs[i]? = some g → b.globals[i]? = some u → u.def = last g.def ∧ u.rank = g.rank ∧ u.strong = g.strong ∧
    ∃ x, bald_output_apply_types.bald_resolve_types.Global.impl.name u = ok x ∧ x.val.map (·.val) = spell g.name
  number : ∀ sh < 16, ∀ p ∈ places (on sh) inputs.files.val.length, ∀ u, us[p.1]? = some u →
    u.file.first_global.val ≤ ((on sh).at_ p.1 p.2).symbol.val ∧
      ∃ ids id, b.files[p.1]? = some ids ∧ ids[((on sh).at_ p.1 p.2).symbol.val - u.file.first_global.val]? = some id ∧
        (show Std.U32 from id).val = base sh + nameAt (on sh) p

/-- The global of a symbol, by its number. -/
theorem Carried.of {gs : List (Assign.Global (σ := σ))} {on : Nat → Contents} {base us} {b : BaldStage.Binding α}
    (c : Carried spell gs inputs on base us b) (small : sh < 16) {p : Place} (place : p ∈ places (on sh) inputs.files.val.length)
    {u} (file : us[p.1]? = some u) {g} (here : gs[base sh + nameAt (on sh) p]? = some g) :
    ∃ x, b.of us p.1 ((on sh).at_ p.1 p.2).symbol.val = some x ∧ b.globals[base sh + nameAt (on sh) p]? = some x ∧ x.def = last g.def ∧ x.rank = g.rank ∧ x.strong = g.strong ∧
      ∃ n, bald_output_apply_types.bald_resolve_types.Global.impl.name x = ok n ∧ n.val.map (·.val) = spell g.name := by
  obtain ⟨past,ids,id,row,cell,is⟩ := c.number sh small p place u file
  have inside : base sh + nameAt (on sh) p < b.globals.length := by rw [c.size]; exact (List.getElem?_eq_some_iff.mp here).1
  have at_ := List.getElem?_eq_getElem inside
  refine ⟨_,?_,at_,c.global _ _ _ here at_⟩
  unfold BaldStage.Binding.of
  simp only [file,Option.bind_eq_bind,Option.bind_some,Nat.not_lt.mpr past,ite_false,row,cell]
  change b.globals[(show Std.U32 from id).val]? = _
  rw [is]
  exact at_

variable {us : List (BaldStage.Parsed α)} {m : BaldStage.Match} {held raw : List ByteArray} {lost : List Nat}

/-- All that the parts of stage 81 prove or assume about one link. -/
structure Whole (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) (inputs : Inputs (σ := ρ)) (on : Nat → Contents)
    (infos after : Nat → FileInfo) (route : List Nat → Nat) (d : BaldStage.Demand) (raw held : List ByteArray) (us : List (BaldStage.Parsed α))
    (m : BaldStage.Match) (lost : List Nat) (b : BaldStage.Binding α) (i : LinkResolve.Input) (ps : List LinkObjects.Part) (must : List Nat → Prop) : Prop where
  /-- The objects, as Bald and as the reference read them. -/
  together : ∀ sh < 16, Together inputs (on sh) us m held lost infos after
  read : ∀ (a : Nat) old, a < inputs.files.val.length → raw[a]? = some old → Relr.Elf.Objects.readInfoAs 8 1 old = .ok (infos a)
  contents : ∀ files, LinkReference.Equivalence.Contents d files → files = held
  /-- The names of each shard (`occurs` in NamesOccur). -/
  shards : ∀ n, route n < 16
  occurs : ∀ sh < 16, Occurs inputs (on sh) infos route sh
  /-- The finished table (`symbol`). -/
  finished : ∃ (gs : List (Assign.Global (σ := σ))) (base : Nat → Nat), Carried spell gs inputs on base us b ∧
    (∀ sh < 16, ∀ p ∈ places (on sh) inputs.files.val.length, ∃ g, gs[base sh + nameAt (on sh) p]? = some g ∧
      spell g.name = spelling infos (on sh) p ∧ 
      (BaldStage.SameDefinition us m i ps (spelling infos (on sh) p) (last g.def) ∨ BaldStage.Passes us m i ps (spelling infos (on sh) p) (last g.def)) ∧
      (Missing g.def → ∀ t, LinkPlan.oracle i (key (spelling infos (on sh) p)) = some t → BaldStage.Unplaced i ps t) ∧
      -- Bald itself defines the names of `must`.
      (LinkPlan.oracle i (key (spelling infos (on sh) p)) = none → must (spelling infos (on sh) p) → last g.def = .LinkerDefined) ∧
      -- The program can contain no definition of a name that Bald defines itself, except for GNU ld's default bounds.
      (last g.def = .LinkerDefined → bald_resolve_assign.Three (spelling infos (on sh) p) ∨ LinkReference.Steady.Vacant i ps (spelling infos (on sh) p)) ∧
      -- A name that stays undefined has no rank, and in GNU mode a strong reference if a file needs it. No option makes such names weak.
      (Missing g.def → g.rank = 0#u8 ∧ (inputs.policy.lld_duplicates = false →
        (∃ o ∈ symbolsOf inputs (on sh) (places (on sh) inputs.files.val.length) (nameAt (on sh) p), o.wants) → g.strong ≠ 0#u32))) ∧
    -- No two globals share a name (`once`).
    ∀ (j k : Nat) (g h : Assign.Global (σ := σ)), gs[j]? = some g → gs[k]? = some h → spell g.name = spell h.name → j = k

/-- **The names of symbols, as stage 81 has to deliver them.** The global of a symbol has the name of the symbol and the
definition of the reference, or passes over one that the program cannot contain. This is `Bound.names` and `Interned.spelt`. -/
theorem Whole.names {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) {file sym : Nat} {s : Symbol}
    (use : BaldStage.SameUse d raw m file sym s) (global : s.binding ≠ 0) :
    ∃ g, b.of us file sym = some g ∧ (BaldStage.SameDefinition us m i ps s.name g.def ∨ BaldStage.Passes us m i ps s.name g.def) ∧
      ∃ x, bald_output_apply_types.bald_resolve_types.Global.impl.name g = ok x ∧ x.val.map (·.val) = s.name := by
  obtain ⟨files,old,new,f,g,n,con,has,slot,got,readf,readg,inside,row⟩ := use.intro
  obtain rfl := w.contents files con
  have t := w.together 0 (by decide)
  have lt : file < inputs.files.val.length := by rw [← t.length]; exact (List.getElem?_eq_some_iff.mp slot).1
  obtain ⟨u,old',new',parsed,there,read',_,one⟩ := t.file file n _ slot (List.getElem?_eq_getElem lt)
  obtain rfl := Option.some.inj (got.symm.trans there)
  obtain rfl := Except.ok.inj (readg.symm.trans read')
  obtain rfl := Except.ok.inj (readf.symm.trans (w.read file old lt has))
  have before : (infos file).symbols[sym]? = some (infos file).symbols[sym] := Array.getElem?_eq_getElem inside
  generalize (infos file).symbols[sym] = s0 at before
  obtain ⟨now,info,_⟩ := one.renews before
  have same : bald_resolve_walk.renewed (after file) (m.symbol file) sym = s := Option.some.inj (now.symm.trans row)
  rw [same] at info
  have own : s0.binding ≠ 0 := by
    simpa only [Relr.Elf.Objects.Symbol.binding,info] using global
  have name_ : s.name = s0.name := one.keeps.names sym s0 s before own row
  have small := w.shards s0.name
  obtain ⟨p,place,rfl,rfl,spelled⟩ := place_of (w.occurs _ small) lt before own rfl
  obtain ⟨gs,base,carried,all,_⟩ := w.finished
  obtain ⟨g',here,called,def_,-⟩ := all _ small p place
  obtain ⟨x,of,_,is,_,_,x',nx,bytes⟩ := carried.of small place parsed here
  refine ⟨x,of,by rw [is,name_,← spelled]; exact def_,x',nx,?_⟩
  rw [bytes,called,spelled,name_]

/-- **A used name that stays undefined has no rank, and in GNU mode a strong reference if a file needs it.** So Bald refuses the
link if a relocation of it stays (`undefined_refused` in UndefinedRefused.lean). -/
theorem Whole.needed {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) {file sym : Nat} {s : Symbol}
    (use : BaldStage.SameUse d raw m file sym s) (global : s.binding ≠ 0) {g} (of : b.of us file sym = some g)
    (missing : g.def = .WeakUndef ∨ g.def = .DeferredUndef) :
    g.rank = 0#u8 ∧ (inputs.policy.lld_duplicates = false → s.sect = 0 → s.binding ≠ 2 → g.strong ≠ 0#u32) := by
  obtain ⟨files,old,new,f,g₁,n,con,has,slot,got,readf,readg,inside,row⟩ := use.intro
  obtain rfl := w.contents files con
  have t := w.together 0 (by decide)
  have lt : file < inputs.files.val.length := by rw [← t.length]; exact (List.getElem?_eq_some_iff.mp slot).1
  have held_ := List.getElem?_eq_getElem lt
  obtain ⟨u,old',new',parsed,there,read',_,one⟩ := t.file file n _ slot held_
  obtain rfl := Option.some.inj (got.symm.trans there)
  obtain rfl := Except.ok.inj (readg.symm.trans read')
  obtain rfl := Except.ok.inj (readf.symm.trans (w.read file old lt has))
  have before : (infos file).symbols[sym]? = some (infos file).symbols[sym] := Array.getElem?_eq_getElem inside
  generalize (infos file).symbols[sym] = s0 at before
  obtain ⟨now,info,_,_,moved⟩ := one.renews before
  have same : bald_resolve_walk.renewed (after file) (m.symbol file) sym = s := Option.some.inj (now.symm.trans row)
  rw [same] at info moved
  have binds : s.binding = s0.binding := by simp only [Relr.Elf.Objects.Symbol.binding,info]
  have own : s0.binding ≠ 0 := binds ▸ global
  have small := w.shards s0.name
  obtain ⟨p,place,rfl,rfl,spelled⟩ := place_of (w.occurs _ small) lt before own rfl
  obtain ⟨gs,base,carried,all,_⟩ := w.finished
  obtain ⟨g',here,_,_,_,_,_,rest⟩ := all _ small p place
  obtain ⟨x,of',_,is,rank,strong,_⟩ := carried.of small place parsed here
  obtain rfl := Option.some.inj (of'.symm.trans of)
  obtain ⟨zero,wants⟩ := rest (by unfold Missing; rw [← is]; exact missing)
  refine ⟨rank.trans zero,fun gnu undefined weak => ?_⟩
  rw [strong]
  refine wants gnu ⟨bald_resolve_walk.look inputs.files.val[p.1] (bald_resolve_walk.maskOf inputs p.1) ((on (route s0.name)).leaves p.1) p.1
    ((on (route s0.name)).at_ p.1 p.2).symbol.val,?_,?_⟩
  · rw [bald_resolve_walk.by_file,List.mem_flatMap]
    refine ⟨p.1,List.mem_range.mpr lt,?_⟩
    rw [(w.occurs _ small).visits place held_]
    refine List.mem_map.mpr ⟨(((on (route s0.name)).at_ p.1 p.2).symbol.val,s0),?_,rfl⟩
    exact List.mem_filter.mpr ⟨List.mk_mem_indexed_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact before),by simp [own,spelled]⟩
  · obtain ⟨y,at_,like⟩ := bald_resolve_walk.reading one.reads one.carried before
    unfold bald_resolve_walk.Visit.wants bald_resolve_walk.look
    rw [at_]
    simp only [Option.getD_some]
    have zero : s0.sect = 0 := (moved own).2.mpr ((moved own).1.symm.trans undefined)
    refine ⟨?_,?_⟩
    · rcases bald_resolve_walk.placed one.carried at_ like with ⟨long,k,ext,is⟩ | ⟨_,_,_,is | ⟨is,_⟩⟩ | ⟨_,is⟩
      · exact absurd (is.symm.trans zero) (one.long _ _ _ at_ long ext)
      · rw [zero] at is; omega
      · rw [zero] at is; exact absurd is (by decide)
      · exact is.symm.trans zero
    · have := like.info
      rw [show y.st_info.val = s0.info from this]
      exact fun two => weak (binds.trans two)

/-- The bytes of a global's name. -/
def Spells (u : bald_output_apply_types.bald_resolve_types.Global (σ := α)) (n : List Nat) : Prop :=
  ∃ x, bald_output_apply_types.bald_resolve_types.Global.impl.name u = ok x ∧ x.val.map (·.val) = n

/-- The same positions of both tables have a name. -/
theorem Carried.spells {gs : List (Assign.Global (σ := σ))} {on : Nat → Contents} {base us} {b : BaldStage.Binding α}
    (c : Carried spell gs inputs on base us b) (k : Nat) (n : List Nat) :
    (∃ g, gs[k]? = some g ∧ spell g.name = n) ↔ ∃ u, b.globals[k]? = some u ∧ Spells u n := by
  constructor
  · rintro ⟨g,at_,rfl⟩
    have inside : k < b.globals.length := by rw [c.size]; exact (List.getElem?_eq_some_iff.mp at_).1
    have there := List.getElem?_eq_getElem inside
    exact ⟨_,there,(c.global _ _ _ at_ there).2.2.2⟩
  · rintro ⟨u,there,x,named,is⟩
    have inside : k < gs.length := by rw [← c.size]; exact (List.getElem?_eq_some_iff.mp there).1
    have at_ := List.getElem?_eq_getElem inside
    obtain ⟨y,named',is'⟩ := (c.global _ _ _ at_ there).2.2.2
    obtain rfl : x = y := by simpa using named.symm.trans named'
    exact ⟨_,at_,is'.symm.trans is⟩

/-- **A search for a name finds its global**, or no global has the name. `finish` finds the start of the program in this way. -/
theorem Carried.looked_up [bald_resolve_assign.Calls σ] {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)} (finds : bald_resolve_assign.Finds look spell keys)
    {shards : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ)} {gs : List (Assign.Global (σ := σ))}
    (tabled : bald_resolve_assign.Tabled look spell shards gs) {on : Nat → Contents} {base us} {b : BaldStage.Binding α}
    (c : Carried spell gs inputs on base us b) {n : Slice Std.U8} {o : Option bald_resolve_assign.bald_input_types.GlobalId}
    (ran : bald_resolve_assign.bald_resolve_types.lookup_gidx shards keys n = ok o) :
    match o with
    | some id => ∃ u, b.globals[(show Std.U32 from id).val]? = some u ∧ Spells u (NameBytes.bytes n)
    | none => ∀ u ∈ b.globals, ¬ Spells u (NameBytes.bytes n) := by
  have found := bald_resolve_assign.looked_up finds tabled ran
  cases o with
  | some id => exact (c.spells _ _).mp found
  | none =>
    intro u mem spells
    obtain ⟨k,there⟩ := List.getElem?_of_mem mem
    obtain ⟨g,at_,is⟩ := (c.spells _ _).mpr ⟨u,there,spells⟩
    exact found g (List.mem_of_getElem? at_) is

/-- **No two globals share a name.** This is `Interned.once`. -/
theorem Whole.single {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) {j k : Nat} {g h n} (at_ : b.globals[j]? = some g)
    (there : b.globals[k]? = some h) (one : Spells g n) (two : Spells h n) : j = k := by
  obtain ⟨gs,base,carried,_,single⟩ := w.finished
  have get {j : Nat} {g} (at_ : b.globals[j]? = some g) : ∃ g' : Assign.Global (σ := σ), gs[j]? = some g' :=
    ⟨_,List.getElem?_eq_getElem (by rw [← carried.size]; exact (List.getElem?_eq_some_iff.mp at_).1)⟩
  have read {j : Nat} {g} {g' : Assign.Global (σ := σ)} (at_ : b.globals[j]? = some g) (from_ : gs[j]? = some g') (one : Spells g n) : spell g'.name = n := by
    obtain ⟨_,_,_,x,nx,bytes⟩ := carried.global _ _ _ from_ at_
    obtain ⟨y,ny,eq⟩ := one
    obtain rfl : x = y := by simpa using nx.symm.trans ny
    exact bytes.symm.trans eq
  obtain ⟨g',a⟩ := get at_
  obtain ⟨h',c⟩ := get there
  exact single j k g' h' a c ((read at_ a one).trans (read there c two).symm)

/-- **Bald also defines the fixed names that only the command asks for**, such as `-u _end`. -/
theorem Carried.asked {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat} {may must bounds xs}
    {shards shards' : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ)} {gs gs' : List (Assign.Global (σ := σ))} {on : Nat → Contents} {base us}
    {b : BaldStage.Binding α} (c : Carried spell gs' inputs on base us b)
    (s : bald_resolve_assign.Settled look spell may must bounds xs shards gs shards' gs') {n : List Nat}
    (there : ∃ g, bald_resolve_assign.At look shards' gs' n = some g) (sure : must n) (undefined : bald_resolve_assign.latest xs n = none)
    (open_ : ∀ g, bald_resolve_assign.At look shards gs n = some g → g.rank = 0#u8) : b.Own n := by
  obtain ⟨g,at_⟩ := there
  have made : g.def = .LinkerDefined := by
    by_cases three : bounds = true ∧ bald_resolve_assign.Three n
    · obtain ⟨x,f,e,_⟩ := s.own three.1 n three.2
      obtain rfl := Option.some.inj (at_.symm.trans f)
      exact e
    · exact s.sure n g (fun a b => three ⟨a,b⟩) undefined open_ at_ sure
  unfold bald_resolve_assign.At at at_
  cases l : look shards' n with
  | none => rw [l] at at_; simp at at_
  | some i =>
    rw [l] at at_
    obtain ⟨x,xat,named⟩ := (s.tabled n i).mp l
    have here : gs'[i]? = some g := at_
    obtain rfl := Option.some.inj (here.symm.trans xat)
    have inside : i < b.globals.length := by rw [c.size]; exact (List.getElem?_eq_some_iff.mp here).1
    have cell := List.getElem?_eq_getElem inside
    obtain ⟨def_,_,_,y,called,bytes⟩ := c.global _ _ _ here cell
    exact ⟨_,List.mem_of_getElem? cell,by rw [def_,made]; rfl,y,called,(bytes.trans named).symm⟩

open LinkReference.Targets (named) in
/-- A definition of the reference comes from the command or from a symbol of a file that it links. -/
theorem from_ {reg arc : List ByteArray} {opt : LinkObjects.LinkOptions} {mode : LinkObjects.ReadMode} {i : LinkResolve.Input}
    {ps : List LinkObjects.Part} {ys} {k : Nat} {t : LinkResolve.Defn} (static_ : LinkReference.Targets.Static mode)
    (decoded : LinkObjects.decodeWith reg arc opt mode = .ok (i,ps,ys)) (public_ : LinkObjects.external k = true)
    (win : LinkPlan.oracle i k = some t) :
    (∃ a ∈ opt.definitions, key a.name.bytes = k) ∨ ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Symbol),
      some idx ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ∧ (reg ++ arc)[idx]? = some b ∧
        Relr.Elf.Objects.readInfoAs 8 1 b = .ok f ∧ f.symbols[j]? = some s ∧ LinkReference.Targets.Defines s = true ∧ key s.name = k := by
  have some_ : (LinkResolve.unmasked i).filter (fun d => d.key == k) ≠ [] := by
    intro none_
    have empty : LinkResolve.candidates i k = [] := by
      refine List.filter_eq_nil_iff.mpr fun d m => ?_
      have no : ∀ d ∈ LinkResolve.unmasked i, d.key ≠ k := by simpa using none_
      unfold LinkResolve.surviving LinkResolve.normalizeDefs at m
      rcases List.mem_append.mp m with m | m
      · simpa using no d (List.mem_filter.mp m).1
      · obtain ⟨c,live,rfl⟩ := List.mem_map.mp m
        obtain ⟨⟨d,md,kd,_⟩,_⟩ := LinkResolve.allocation_iff.mp live
        simpa [LinkResolve.Common.defn] using fun e : c.key = k => no d md (kd.trans e)
    unfold LinkPlan.oracle at win
    rw [empty] at win
    simp [LinkResolve.strong] at win
  obtain ⟨files,slots,read,rows_⟩ := LinkReference.Targets.name_rows static_ decoded public_
  obtain ⟨t',mem⟩ := List.exists_mem_of_ne_nil _ some_
  rw [rows_] at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨mem,own⟩ := List.mem_filter.mp mem
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    simp only [Bool.and_eq_true,beq_iff_eq] at own
    exact .inl ⟨a,ma,own.1⟩
  · obtain ⟨⟨idx,b,f⟩,mf,mem⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    obtain ⟨⟨j,s⟩,ms,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ms,own⟩ := List.mem_filter.mp ms
    rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at ms
    simp only [Bool.and_eq_true,beq_iff_eq] at own
    obtain ⟨at_,info⟩ := read _ mf
    exact .inr ⟨idx,b,f,j,s,by rw [slots]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mf,rfl⟩),at_,info,ms,own.1,own.2⟩

/-- **If Bald leaves a name undefined, the reference has no definition of it that the program can contain.** This gives `Bound.undefined`, also for names that
only the command uses. `commanded` holds for --defsym by `Settled.defsym`, and for the linker's own names because the
reference gets exactly those (`Supplied`). -/
theorem Whole.undefined {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) {reg arc : List ByteArray} {opt : LinkObjects.LinkOptions}
    {mode : LinkObjects.ReadMode} {ys} (static_ : LinkReference.Targets.Static mode) (decoded : LinkObjects.decodeWith reg arc opt mode = .ok (i,ps,ys))
    (files : reg ++ arc = held)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot → n ∈ m.slots ∨ m.note = some n)
    (note : ∀ (n : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Symbol), m.note = some n → held[n]? = some b → Relr.Elf.Objects.readInfoAs 8 1 b = .ok f → f.symbols[j]? = some s →
      LinkReference.Targets.Defines s = false)
    (commanded : ∀ a ∈ opt.definitions, ∃ (k : Nat) (u : _), b.globals[k]? = some u ∧ Spells u a.name.bytes ∧
      u.def ≠ .WeakUndef ∧ u.def ≠ .DeferredUndef)
    {j : Nat} {g n} (at_ : b.globals[j]? = some g) (called : Spells g n) (full : n ≠ []) (gone : g.def = .WeakUndef ∨ g.def = .DeferredUndef) :
    ∀ t, LinkPlan.oracle i (key n) = some t → BaldStage.Unplaced i ps t := by
    intro t win
    have small : ∀ x ∈ n, x < 256 := by
      obtain ⟨x,_,rfl⟩ := called
      intro y my
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp my
      exact c.hBounds
    rcases from_ static_ decoded (LinkObjects.external_key small full) win with ⟨a,ma,same⟩ | ⟨idx,new,f,k,s,chosen,there,read_,row,defines,same⟩
    · have eq := LinkObjects.key_unique a.name.small small same
      obtain ⟨k,u,here,named,no1,no2⟩ := commanded a ma
      obtain rfl := w.single at_ here called (eq ▸ named)
      obtain rfl := Option.some.inj (at_.symm.trans here)
      exact absurd gone fun gone => gone.elim no1 no2
    · rw [files] at there
      rcases selected idx chosen with slot | is
      case inr => rw [note _ _ _ _ _ is there read_ row] at defines; cases defines
      obtain ⟨a,slot⟩ := List.getElem?_of_mem slot
      have t0 := w.together 0 (by decide)
      have lt : a < inputs.files.val.length := by rw [← t0.length]; exact (List.getElem?_eq_some_iff.mp slot).1
      obtain ⟨u,old',new',parsed,there',read',_,one⟩ := t0.file a idx _ slot (List.getElem?_eq_getElem lt)
      obtain rfl := Option.some.inj (there.symm.trans there')
      obtain rfl := Except.ok.inj (read_.symm.trans read')
      obtain ⟨sym,s0,before,own,rfl⟩ := one.keeps.onto k s row defines
      have name_ : s.name = s0.name := one.keeps.names sym s0 s before own row
      have few := w.shards s0.name
      obtain ⟨p,place,rfl,rfl,spelled⟩ := place_of (w.occurs _ few) lt before own rfl
      obtain ⟨gs,base,carried,all,_⟩ := w.finished
      obtain ⟨g',here,called',_,nothing⟩ := all _ few p place
      obtain ⟨x,_,held_,is,_,_,x',nx,bytes⟩ := carried.of few place parsed here
      have eq : s.name = n := by
        refine LinkObjects.key_unique (fun c mc => ?_) small same
        rw [name_] at mc
        exact (w.occurs _ few).bytes p.1 _ s0 lt before c mc
      obtain rfl := w.single at_ held_ called ⟨x',nx,by rw [bytes,called',spelled,← name_,eq]⟩
      obtain rfl := Option.some.inj (at_.symm.trans held_)
      exact nothing.1 (by unfold Missing; rw [← is]; exact gone) t (by rw [spelled,← name_,eq]; exact win)

/-- **Bald defines no name itself if the program has a definition of it in a section** (`Bound.own`). It does so for a definition in a section that
follows a lost one, since it drops that section. -/
theorem Whole.own {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) {reg arc : List ByteArray} {opt : LinkObjects.LinkOptions}
    {mode : LinkObjects.ReadMode} {ys} (static_ : LinkReference.Targets.Static mode) (decoded : LinkObjects.decodeWith reg arc opt mode = .ok (i,ps,ys))
    (files : reg ++ arc = held) (simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = [])
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot → n ∈ m.slots ∨ m.note = some n)
    (note : ∀ (n : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Symbol), m.note = some n → held[n]? = some b → Relr.Elf.Objects.readInfoAs 8 1 b = .ok f → f.symbols[j]? = some s →
      LinkReference.Targets.Defines s = false)
    (full : ∀ u ∈ b.globals, ¬Spells u []) {n : List Nat} (own : b.Own n) :
    ∀ t, LinkPlan.oracle i (key n) = some t → LinkReference.Spared.Lost i ps t.sectionId ∨ ∀ p ∈ ps, p.block.id ≠ t.sectionId := by
  intro t win
  obtain ⟨g,mem,def_,x,named,letters⟩ := own
  have called : Spells g n := ⟨x,named,letters.symm⟩
  obtain ⟨j,at_⟩ := List.getElem?_of_mem mem
  have nonempty : n ≠ [] := fun e => full g mem (e ▸ called)
  have small : ∀ x ∈ n, x < 256 := by
    rw [letters]
    intro y my
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp my
    exact c.hBounds
  rcases from_ static_ decoded (LinkObjects.external_key small nonempty) win with ⟨a,ma,same⟩ | ⟨idx,new,f,k,s,chosen,there,read_,row,defines,same⟩
  · obtain ⟨c,_,_,found⟩ := LinkReference.Targets.commanded_some static_ decoded simple ma
    rw [same] at found
    obtain rfl := Option.some.inj (win.symm.trans found)
    exact .inr fun p m eq => ((LinkReference.Targets.read static_ decoded).parts p m).1.1 eq
  · rw [files] at there
    rcases selected idx chosen with slot | is
    case inr => rw [note _ _ _ _ _ is there read_ row] at defines; cases defines
    obtain ⟨a,slot⟩ := List.getElem?_of_mem slot
    have t0 := w.together 0 (by decide)
    have lt : a < inputs.files.val.length := by rw [← t0.length]; exact (List.getElem?_eq_some_iff.mp slot).1
    obtain ⟨u,old',new',parsed,there',read',_,one⟩ := t0.file a idx _ slot (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (there.symm.trans there')
    obtain rfl := Except.ok.inj (read_.symm.trans read')
    obtain ⟨sym,s0,before,owner,rfl⟩ := one.keeps.onto k s row defines
    have name_ : s.name = s0.name := one.keeps.names sym s0 s before owner row
    have few := w.shards s0.name
    obtain ⟨p,place,rfl,rfl,spelled⟩ := place_of (w.occurs _ few) lt before owner rfl
    obtain ⟨gs,base,carried,all,_⟩ := w.finished
    obtain ⟨g',here,called',definition,_⟩ := all _ few p place
    obtain ⟨y,_,held_,is,_,_,y',ny,bytes⟩ := carried.of few place parsed here
    have eq : s.name = n := by
      refine LinkObjects.key_unique (fun c mc => ?_) small same
      rw [name_] at mc
      exact (w.occurs _ few).bytes p.1 _ s0 lt before c mc
    obtain rfl := w.single at_ held_ called ⟨y',ny,by rw [bytes,called',spelled,← name_,eq]⟩
    obtain rfl := Option.some.inj (at_.symm.trans held_)
    rw [← is,def_,spelled,← name_,eq] at definition
    rcases definition with same | ⟨t',win',unplaced,_⟩
    · exact .inr (same t win)
    · obtain rfl := Option.some.inj (win.symm.trans win')
      exact unplaced.imp_right fun h => h.2.2

/-- **The program can contain no definition of a name that Bald defines itself**, except for GNU ld's default bounds. -/
theorem Whole.vacant {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) {reg arc : List ByteArray} {opt : LinkObjects.LinkOptions}
    {mode : LinkObjects.ReadMode} {ys} (static_ : LinkReference.Targets.Static mode) (decoded : LinkObjects.decodeWith reg arc opt mode = .ok (i,ps,ys))
    (files : reg ++ arc = held)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot → n ∈ m.slots ∨ m.note = some n)
    (note : ∀ (n : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Symbol), m.note = some n → held[n]? = some b → Relr.Elf.Objects.readInfoAs 8 1 b = .ok f → f.symbols[j]? = some s →
      LinkReference.Targets.Defines s = false)
    (full : ∀ u ∈ b.globals, ¬Spells u []) {n : List Nat} (own : b.Own n) : bald_resolve_assign.Three n ∨ LinkReference.Steady.Vacant i ps n := by
  by_cases three : bald_resolve_assign.Three n
  · exact .inl three
  right
  intro o mo file e me same
  obtain ⟨g,mem,def_,x,named,letters⟩ := own
  have called : Spells g n := ⟨x,named,letters.symm⟩
  obtain ⟨j,at_⟩ := List.getElem?_of_mem mem
  have nonempty : n ≠ [] := fun e => full g mem (e ▸ called)
  have small : ∀ x ∈ n, x < 256 := by
    rw [letters]
    intro y my
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp my
    exact c.hBounds
  obtain ⟨idx,new,f,k,s,chosen,there,read_,row,defines,same'⟩ := LinkReference.Targets.file_defines static_ decoded mo file me
    (by rw [same]; exact LinkObjects.external_key small nonempty)
  rw [files] at there
  rcases selected idx chosen with slot | is
  case inr => rw [note _ _ _ _ _ is there read_ row] at defines; cases defines
  obtain ⟨a,slot⟩ := List.getElem?_of_mem slot
  have t0 := w.together 0 (by decide)
  have lt : a < inputs.files.val.length := by rw [← t0.length]; exact (List.getElem?_eq_some_iff.mp slot).1
  obtain ⟨u,old',new',parsed,there',read',_,one⟩ := t0.file a idx _ slot (List.getElem?_eq_getElem lt)
  obtain rfl := Option.some.inj (there.symm.trans there')
  obtain rfl := Except.ok.inj (read_.symm.trans read')
  obtain ⟨sym,s0,before,owner,rfl⟩ := one.keeps.onto k s row defines
  have name_ : s.name = s0.name := one.keeps.names sym s0 s before owner row
  have few := w.shards s0.name
  obtain ⟨p,place,rfl,rfl,spelled⟩ := place_of (w.occurs _ few) lt before owner rfl
  obtain ⟨gs,base,carried,all,_⟩ := w.finished
  obtain ⟨g',here,called',-,-,-,vacant,-⟩ := all _ few p place
  obtain ⟨y,_,held_,is,_,_,y',ny,bytes⟩ := carried.of few place parsed here
  have eq : s.name = n := by
    refine LinkObjects.key_unique (fun c mc => ?_) small (same'.trans same)
    rw [name_] at mc
    exact (w.occurs _ few).bytes p.1 _ s0 lt before c mc
  obtain rfl := w.single at_ held_ called ⟨y',ny,by rw [bytes,called',spelled,← name_,eq]⟩
  obtain rfl := Option.some.inj (at_.symm.trans held_)
  have vacant := vacant (is ▸ def_)
  rw [spelled,← name_,eq] at vacant
  exact (vacant.resolve_left three) o mo file e me same

/-- **Bald defines a name of `must` itself if the link asks for it and nothing defines it.** `asked` holds by `Carried.asked`, for
the names that the command asks for. The second reading, by `i'`, can have more options. -/
theorem Whole.fixed {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must)
    {reg arc : List ByteArray} {opt : LinkObjects.LinkOptions}
    {mode : LinkObjects.ReadMode} {i' ps' ys} (static_ : LinkReference.Targets.Static mode) (decoded : LinkObjects.decodeWith reg arc opt mode = .ok (i',ps',ys))
    (slots : (LinkResolve.select i').map LinkResolve.Object.fileSlot = (LinkResolve.select i).map LinkResolve.Object.fileSlot) (files : reg ++ arc = held)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot → n ∈ m.slots ∨ m.note = some n)
    (note : ∀ (n : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Symbol), m.note = some n → held[n]? = some b → Relr.Elf.Objects.readInfoAs 8 1 b = .ok f →
      f.symbols[j]? = some s → s.binding = 0)
    {n : List Nat} (mem : must n) (small : ∀ x ∈ n, x < 256)
    (asked : ∀ x ∈ opt.start :: opt.forced, x.bytes = n → LinkPlan.oracle i (key n) = none → b.Own n)
    {r : LinkResolve.Ref} (use : r ∈ (LinkResolve.select i').flatMap LinkResolve.Object.refs) (same : r.key = key n)
    (none_ : LinkPlan.oracle i (key n) = none) : b.Own n := by
  rcases LinkReference.Targets.referred static_ decoded use with ⟨x,mx,eq⟩ | ⟨idx,new,f,k,s,chosen,there,read_,row,global,_,eq⟩
  · exact asked x mx (LinkObjects.key_unique x.small small (eq.symm.trans same)) none_
  · rw [files] at there
    rcases selected idx (slots ▸ chosen) with slot | is
    case inr => exact absurd (note _ _ _ _ _ is there read_ row) global
    obtain ⟨a,slot⟩ := List.getElem?_of_mem slot
    have t0 := w.together 0 (by decide)
    have lt : a < inputs.files.val.length := by rw [← t0.length]; exact (List.getElem?_eq_some_iff.mp slot).1
    obtain ⟨u,old',new',parsed,there',read',_,one⟩ := t0.file a idx _ slot (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (there.symm.trans there')
    obtain rfl := Except.ok.inj (read_.symm.trans read')
    obtain ⟨sym,s0,⟨before,own⟩,rfl⟩ := one.moved.onto_symbols rfl k s ⟨row,global⟩
    have name_ : s.name = s0.name := one.keeps.names sym s0 s before own row
    have few := w.shards s0.name
    obtain ⟨p,place,rfl,rfl,spelled⟩ := place_of (w.occurs _ few) lt before own rfl
    obtain ⟨gs,base,carried,all,_⟩ := w.finished
    obtain ⟨g',here,called',_,_,sure,-⟩ := all _ few p place
    obtain ⟨x,_,held_,is,_,_,x',nx,bytes⟩ := carried.of few place parsed here
    have eq : spelling infos (on (route s0.name)) p = n := by
      rw [spelled]
      refine LinkObjects.key_unique (fun c mc => (w.occurs _ few).bytes p.1 _ s0 lt before c mc) small ?_
      rw [← name_,← eq]; exact same
    rw [eq] at sure
    exact ⟨x,List.mem_of_getElem? held_,is.trans (sure none_ mem),x',nx,by rw [bytes,called',eq]⟩

/-- In GNU mode, the reference offers only fixed names that Bald defines. -/
theorem offered {r : LinkReference.Request} (gnu : r.options.flavor = some .gnu) {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    {s : LinkReference.Boundaries.Symbol} (mem : s ∈ LinkReference.Boundaries.available r i ps) : s.name.bytes ∈ bald_resolve_bind_undefined.gnuImage := by
  unfold LinkReference.Boundaries.available at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨mem,offers⟩ := List.mem_filter.mp mem
    have other : s.name.bytes ≠ LinkReserved.ascii "__dso_handle" := by
      intro eq
      rw [LinkReference.Boundaries.supplies,gnu,eq] at offers
      have first := (Bool.and_eq_true _ _ ▸ offers).1
      revert first
      decide
    have all : ∀ s ∈ LinkReference.Boundaries.names, s.name.bytes = LinkReserved.ascii "__dso_handle" ∨ s.name.bytes ∈ bald_resolve_bind_undefined.gnuImage := by
      decide
    exact (all s mem).resolve_left other
  rcases List.mem_append.mp mem with mem | mem
  · unfold LinkReference.Boundaries.ipltSymbols at mem
    split at mem
    · cases mem
    · simp only [LinkReference.Boundaries.ipltSymbol,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · change LinkReserved.ascii "__rela_iplt_start" ∈ _; decide
      · change LinkReserved.ascii "__rela_iplt_end" ∈ _; decide
  · obtain ⟨z,mem,rfl⟩ := List.mem_map.mp mem
    obtain ⟨family,stop,_,_⟩ := z
    simp only [LinkReference.Boundaries.emptySymbol,LinkReference.EmptyArrays.Spec.name]
    cases family <;> cases stop <;> decide

/-- **Bald defines all names that the reference places** (`BindClaim.owns`). `asked` holds by `Carried.asked`.
`image` and `finds` say what Bald surely defines: the fixed names, and `__start_X` and `__stop_X` for the sections that it finds
(`finished`). The reference has bounds only for sections of the link, so Bald must find each of these. -/
theorem Whole.owns {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) (gnu : d.request.options.flavor = some .gnu)
    {ms ys} (members : d.request.members = .ok ms) (decoded : LinkObjects.decodeWith d.request.regular ms d.request.options .reference = .ok (i,ps,ys))
    (files : d.request.regular ++ ms = held)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot → n ∈ m.slots ∨ m.note = some n)
    (note : ∀ (n : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Symbol), m.note = some n → held[n]? = some b → Relr.Elf.Objects.readInfoAs 8 1 b = .ok f →
      f.symbols[j]? = some s → s.binding = 0)
    (asked : ∀ x ∈ d.request.options.start :: d.request.options.forced, must x.bytes → LinkPlan.oracle i (key x.bytes) = none →
      b.Own x.bytes)
    {c : LinkReference.Named.Choice} {j : LinkObjects.Job} (found : LinkReference.Named.Resolves d.request c j)
    (image : ∀ n ∈ bald_resolve_bind_undefined.gnuImage, must n) (finds : ∀ x ∈ c.bounds, must x.edge.name.bytes) : BaldStage.Backed b.Own c := by
  intro a mem placed
  have undefined := (found.fresh members decoded).1 a mem
  unfold LinkReference.Named.Choice.added at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · split at mem
      · rw [List.mem_singleton.mp mem] at placed; exact absurd rfl placed
      · cases mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
      exact absurd rfl placed
    · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mem
      obtain ⟨members₀,old,_,names,_⟩ := found
      cases members.symm.trans members₀
      cases decoded.symm.trans old
      have edge : x.edge ∈ LinkReference.SectionBounds.requests d.request.options i ps := by
        have m := List.mem_map_of_mem (f := LinkReference.SectionBounds.Binding.edge) mx
        rw [names.1] at m
        unfold LinkReference.SectionBounds.active at m
        split at m
        · exact m
        · exact (List.mem_filter.mp m).1
      unfold LinkReference.SectionBounds.requests at edge
      have wanted := (List.mem_filter.mp edge).2
      simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at wanted
      obtain ⟨⟨r,use,same⟩,_⟩ := wanted
      have must_ := finds x mx
      exact w.fixed (.inl rfl) decoded rfl files selected note must_ x.edge.name.small
        (fun y my eq none_ => eq ▸ asked y my (eq ▸ must_) (eq ▸ none_)) use same undefined
  obtain ⟨s,ms_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨members₀,old,_,_,membersm,mid,slots,_,symbols,_,_⟩ := found
  cases members.symm.trans members₀
  cases members.symm.trans membersm
  cases decoded.symm.trans old
  rw [symbols] at ms_
  obtain ⟨offers,wanted⟩ := List.mem_filter.mp ms_
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at wanted
  obtain ⟨⟨r,use,same⟩,_⟩ := wanted
  have fixed := image _ <| offered (r := c.sections d.request) gnu offers
  exact w.fixed (.inl rfl) mid slots files selected note fixed s.name.small
    (fun x mx eq none_ => eq ▸ asked x mx (eq ▸ fixed) (eq ▸ none_)) use same undefined

/-- **Claim 81 about the result, `Bound`**, for one choice of the reference's own names. What it takes from the untranslated steps
is in `Whole`. `defsym` holds by `Settled.defsym`. `groups` holds by `groups_dropped` in BindLost. -/
theorem Whole.claimed {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) {opt : LinkObjects.LinkOptions} (decoded : BaldStage.Decoded d opt i ps)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot → n ∈ m.slots ∨ m.note = some n)
    (note : ∀ (n : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Symbol), m.note = some n → held[n]? = some b →
      Relr.Elf.Objects.readInfoAs 8 1 b = .ok f → f.symbols[j]? = some s → LinkReference.Targets.Defines s = false)
    (defsym : ∀ a ∈ d.request.options.definitions, ∃ (k : Nat) (u : _), b.globals[k]? = some u ∧ Spells u a.name.bytes ∧
      u.def ≠ .WeakUndef ∧ u.def ≠ .DeferredUndef)
    (full : ∀ u ∈ b.globals, ¬Spells u []) (simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = [])
    (groups : ∀ file sec u, us[file]? = some u → sec < u.file.sections.val.length → (∃ p ∈ ps, p.block.id = m.section file sec) →
      (m.section file sec ∈ LinkResolve.discarded i → b.dropped file sec = true) ∧
      (b.dropped file sec = true → BaldStage.Lost i ps (m.section file sec))) :
    BaldStage.Bound d raw us m b opt i ps where
  names file sym s use global := by
    obtain ⟨g,of,same,_⟩ := w.names use global
    exact ⟨g,of,same⟩
  undefined supplied g mem gone s named t win := by
    obtain ⟨ms,ys,members,ok⟩ := decoded.read
    obtain ⟨j,at_⟩ := List.getElem?_of_mem mem
    have static_ : LinkReference.Targets.Static d.reading := by unfold LinkReference.Equivalence.Demand.reading; cases d.mode <;> simp [LinkReference.Targets.Static]
    exact w.undefined static_ ok (w.contents _ ⟨ms,members,rfl⟩) selected note (fun a ma => by
      obtain ⟨defs,hidden,rfl,_,own⟩ := supplied
      rcases List.mem_append.mp ma with ma | ma
      · exact defsym a ma
      · obtain ⟨u,mu,made,x,nx,eq⟩ := (own a.name.bytes).mpr ⟨a,ma,rfl⟩
        obtain ⟨k,there⟩ := List.getElem?_of_mem mu
        exact ⟨k,u,there,⟨x,nx,eq.symm⟩,by simp [made],by simp [made]⟩) at_ ⟨s,named,rfl⟩ (fun e => full g mem ⟨s,named,e⟩) gone t win
  own n own := by
    obtain ⟨ms,ys,members,ok⟩ := decoded.read
    exact w.own (BaldStage.reading_static d) ok (w.contents _ ⟨ms,members,rfl⟩) simple selected note full own
  groups := groups

/-- What `Bound.offers` asks of the table of globals. -/
theorem Whole.spelt {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) (few : ∀ u ∈ us, u.file.sections.val.length ≤ 2^32)
    (small : ∀ file sec, sec < 2^32 → m.place file sec < 2^32) : BaldStage.Spelt raw us m d b where
  once g mg h mh x y nx ny same := by
    obtain ⟨j,at_⟩ := List.getElem?_of_mem mg
    obtain ⟨k,there⟩ := List.getElem?_of_mem mh
    obtain rfl := w.single at_ there ⟨x,nx,same⟩ ⟨y,ny,rfl⟩
    exact Option.some.inj (at_.symm.trans there)
  spelt file sym s g use global of := by
    obtain ⟨g',of',_,named⟩ := w.names use global
    obtain rfl := Option.some.inj (of'.symm.trans of)
    refine ⟨?_,named⟩
    unfold BaldStage.Binding.of at of
    obtain ⟨u,_,of⟩ := Option.bind_eq_some_iff.mp of
    split at of
    · cases of
    obtain ⟨ids,_,of⟩ := Option.bind_eq_some_iff.mp of
    obtain ⟨id,_,of⟩ := Option.bind_eq_some_iff.mp of
    exact List.mem_of_getElem? of
  few := few
  small := small

/-- **Claim 81 about the result, for all options that the reference can end up with** (`Offers`). `w` is about the options of the
request. The other assumptions are those of `Whole.claimed`, and two that `Asks` makes about the inputs. With them, the names that
Bald supplies change neither the archive members nor their order. -/
theorem Whole.offers {must : List Nat → Prop} {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps must) (decoded : BaldStage.Decoded d d.request.options i ps)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot → n ∈ m.slots ∨ m.note = some n)
    (note : ∀ (n : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Symbol), m.note = some n → held[n]? = some b →
      Relr.Elf.Objects.readInfoAs 8 1 b = .ok f → f.symbols[j]? = some s → LinkReference.Targets.Defines s = false)
    (defsym : ∀ a ∈ d.request.options.definitions, ∃ (k : Nat) (u : _), b.globals[k]? = some u ∧ Spells u a.name.bytes ∧
      u.def ≠ .WeakUndef ∧ u.def ≠ .DeferredUndef)
    (full : ∀ u ∈ b.globals, ¬Spells u [])
    (groups : ∀ file sec u, us[file]? = some u → sec < u.file.sections.val.length → (∃ p ∈ ps, p.block.id = m.section file sec) →
      (m.section file sec ∈ LinkResolve.discarded i → b.dropped file sec = true) ∧
      (b.dropped file sec = true → BaldStage.Lost i ps (m.section file sec)))
    (few : ∀ u ∈ us, u.file.sections.val.length ≤ 2^32) (small : ∀ file sec, sec < 2^32 → m.place file sec < 2^32)
    (simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = [])
    (lasting : LinkReference.Equivalence.Lasting i ps) (unassigned : LinkReference.Equivalence.Unassigned i) :
    ∀ opt i' ps', BaldStage.Offers d b.Own opt → BaldStage.Decoded d opt i' ps' → BaldStage.Bound d raw us m b opt i' ps' := by
  refine BaldStage.Bound.offers decoded (w.claimed decoded selected note defsym full simple groups) (w.spelt few small) simple
    (fun g mem gone s named t win => ?_) fun opt i' ps' supplied second => ?_
  case refine_2 =>
    obtain ⟨ms,ys,members,ok⟩ := decoded.read
    obtain ⟨ms',zs,members',ok'⟩ := second.read
    obtain rfl := Except.ok.inj (members.symm.trans members')
    obtain ⟨defs,hidden,rfl,_,own⟩ := supplied
    exact LinkReference.Steady.supplied (BaldStage.reading_static d) ok ok' rfl rfl rfl rfl lasting unassigned fun a ma =>
      w.vacant (BaldStage.reading_static d) ok (w.contents _ ⟨ms,members,rfl⟩) selected note full ((own _).mpr ⟨a,ma,rfl⟩)
  obtain ⟨ms,ys,members,ok⟩ := decoded.read
  obtain ⟨j,at_⟩ := List.getElem?_of_mem mem
  exact w.undefined (BaldStage.reading_static d) ok (w.contents _ ⟨ms,members,rfl⟩) selected note defsym at_ ⟨s,named,rfl⟩
    (fun e => full g mem ⟨s,named,e⟩) gone t win

#print axioms place_of
#print axioms Carried.of
#print axioms Carried.looked_up
#print axioms Whole.names
#print axioms Whole.needed
#print axioms Whole.single
#print axioms from_
#print axioms Whole.undefined
#print axioms Whole.claimed
#print axioms Whole.offers
#print axioms Whole.fixed
#print axioms offered
#print axioms Whole.owns
#print axioms Whole.own
#print axioms Whole.vacant
#print axioms Carried.asked
end BindFinish
