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
  global : ∀ (i : Nat) g u, gs[i]? = some g → b.globals[i]? = some u → u.def = last g.def ∧
    ∃ x, bald_output_apply_types.bald_resolve_types.Global.impl.name u = ok x ∧ x.val.map (·.val) = spell g.name
  number : ∀ sh < 16, ∀ p ∈ places (on sh) inputs.files.val.length, ∀ u, us[p.1]? = some u →
    u.file.first_global.val ≤ ((on sh).at_ p.1 p.2).symbol.val ∧
      ∃ ids id, b.files[p.1]? = some ids ∧ ids[((on sh).at_ p.1 p.2).symbol.val - u.file.first_global.val]? = some id ∧
        (show Std.U32 from id).val = base sh + nameAt (on sh) p

/-- The global of a symbol, by its number. -/
theorem Carried.of {gs : List (Assign.Global (σ := σ))} {on : Nat → Contents} {base us} {b : BaldStage.Binding α}
    (c : Carried spell gs inputs on base us b) (small : sh < 16) {p : Place} (place : p ∈ places (on sh) inputs.files.val.length)
    {u} (file : us[p.1]? = some u) {g} (here : gs[base sh + nameAt (on sh) p]? = some g) :
    ∃ x, b.of us p.1 ((on sh).at_ p.1 p.2).symbol.val = some x ∧ x.def = last g.def ∧
      ∃ n, bald_output_apply_types.bald_resolve_types.Global.impl.name x = ok n ∧ n.val.map (·.val) = spell g.name := by
  obtain ⟨past,ids,id,row,cell,is⟩ := c.number sh small p place u file
  have inside : base sh + nameAt (on sh) p < b.globals.length := by rw [c.size]; exact (List.getElem?_eq_some_iff.mp here).1
  have at_ := List.getElem?_eq_getElem inside
  refine ⟨_,?_,c.global _ _ _ here at_⟩
  unfold BaldStage.Binding.of
  simp only [file,Option.bind_eq_bind,Option.bind_some,Nat.not_lt.mpr past,ite_false,row,cell]
  change b.globals[(show Std.U32 from id).val]? = _
  rw [is]
  exact at_

variable {us : List (BaldStage.Parsed α)} {m : BaldStage.Match} {held raw : List ByteArray} {lost : List Nat}

/-- All that the parts of stage 81 prove or assume about one link. -/
structure Whole (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) (inputs : Inputs (σ := ρ)) (on : Nat → Contents)
    (infos after : Nat → FileInfo) (route : List Nat → Nat) (d : BaldStage.Demand) (raw held : List ByteArray) (us : List (BaldStage.Parsed α))
    (m : BaldStage.Match) (lost : List Nat) (b : BaldStage.Binding α) (i : LinkResolve.Input) (ps : List LinkObjects.Part) : Prop where
  /-- The objects, as Bald and as the reference read them. -/
  together : ∀ sh < 16, Together inputs (on sh) us m held lost infos after
  read : ∀ (a : Nat) old, a < inputs.files.val.length → raw[a]? = some old → Relr.Elf.Objects.readInfoAs 8 1 old = .ok (infos a)
  contents : ∀ files, LinkReference.Equivalence.Contents d files → files = held
  /-- The names of each shard (`occurs` in NamesOccur). -/
  shards : ∀ n, route n < 16
  occurs : ∀ sh < 16, Occurs inputs (on sh) infos route sh
  /-- The finished table (`symbol`). -/
  finished : ∃ (gs : List (Assign.Global (σ := σ))) (base : Nat → Nat), Carried spell gs inputs on base us b ∧
    ∀ sh < 16, ∀ p ∈ places (on sh) inputs.files.val.length, ∃ g, gs[base sh + nameAt (on sh) p]? = some g ∧
      spell g.name = spelling infos (on sh) p ∧ BaldStage.SameDefinition us m i ps (spelling infos (on sh) p) (last g.def)

/-- **The names of symbols, as stage 81 has to deliver them.** The global of a symbol has the name of the symbol and the
definition of the reference. This is `Bound.names` and `Interned.spelt`. -/
theorem Whole.names {on : Nat → Contents} {d : BaldStage.Demand} {b : BaldStage.Binding α} {i : LinkResolve.Input} {ps : List LinkObjects.Part}
    (w : Whole spell inputs on infos after route d raw held us m lost b i ps) {file sym : Nat} {s : Symbol}
    (use : BaldStage.SameUse d raw m file sym s) (global : s.binding ≠ 0) :
    ∃ g, b.of us file sym = some g ∧ BaldStage.SameDefinition us m i ps s.name g.def ∧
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
  obtain ⟨gs,base,carried,all⟩ := w.finished
  obtain ⟨g',here,called,def_⟩ := all _ small p place
  obtain ⟨x,of,is,x',nx,bytes⟩ := carried.of small place parsed here
  refine ⟨x,of,by rw [is,name_,← spelled]; exact def_,x',nx,?_⟩
  rw [bytes,called,spelled,name_]

#print axioms place_of
#print axioms Carried.of
#print axioms Whole.names
end BindFinish
