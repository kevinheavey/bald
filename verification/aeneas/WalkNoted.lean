import WalkVisible
import BindVisits
import ShortSeenProofs
import SystemLinkReadSeen

/-! Bald and the Lean linker give a name the same visibility: the strictest that any object asks for. The Lean linker notes what each
symbol of a chosen object asks for (`Resolved.notes`), and `noted` is the strictest of these. This is about names without a version, and
links without --wrap, --exclude-libs and --allow-multiple-definition. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open bald_input_types (ObjectFile)
open Relr.Elf.Objects (FileInfo)
open LinkObjects (key)
open CoreLink (letters ofLetters)
open SystemLink (Choosing Loaded Resolved noted)
open Short (Strictest strictest_fold strictest_none noted_strictest noted_seen Mentioned)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_output_apply_types.Foreign τ]

private theorem stricter_strict (a b : Nat) : stricter a b = SystemLink.strict a b := by
  unfold stricter SystemLink.strict
  by_cases x : a = 0 <;> by_cases y : b = 0 <;> simp [x,y]

/-- If the linker listens to every symbol, the visibility is the strictest of all. -/
theorem visible_strictest {policy : bald_resolve_binding.DefinitionPolicy} (all : policy.lld_duplicates = true ∨ policy.allow_multiple_def = false)
    (os : List (Visit σ × Bool)) : Strictest (fun w => ∃ o ∈ os, spoken policy o.2 o.1.sym = w) (visible policy os) := by
  have plain : ∀ (os : List (Visit σ × Bool)) (s : Nat × Bool), (os.foldl (hear policy) s).1 =
      os.foldl (fun v o => SystemLink.strict v (spoken policy o.2 o.1.sym)) s.1 := by
    intro os
    induction os with
    | nil => intro _; rfl
    | cons o os ih =>
      intro s
      rw [List.foldl_cons,List.foldl_cons,ih]
      congr 1
      rcases all with h | h <;> simp [hear,h,stricter_strict]
  rw [visible,plain]
  refine (strictest_fold (asks := fun (o : Visit σ × Bool) w => spoken policy o.2 o.1.sym = w) (fun o h => ?_) _ strictest_none).congr fun w _ => ?_
  · exact (h.add (spoken policy o.2 o.1.sym)).congr fun u _ => by rw [eq_comm (a := u)]
  · simp

/-- File `f` of the Lean linker is this object. -/
def ReadAs (ch : Choosing) (f : Nat) (i : FileInfo) : Prop :=
  ∃ bytes path o, SystemLink.ObjectFile.read path bytes = .ok o ∧ o.machine = .x86 ∧ Relr.Elf.Objects.readInfoAs 8 1 bytes = .ok i ∧
    ch.files[f]!.symbols = o.symbols

/-- Both linkers have the same objects, in any order. The Lean linker can have more that name nothing. -/
structure SameObjects (inputs : Inputs (σ := σ)) (infos : Nat → FileInfo) (ch : Choosing) : Prop where
  /-- Bald's parser reads the visibility (`SameSymbol.other` in BaldStage). -/
  others : ∀ (a i : Nat) v x z, inputs.files.val[a]? = some v → v.symbols.val[i]? = some x → (infos a).symbols[i]? = some z → x.st_other.val = z.other
  there : ∀ a < inputs.files.val.length, ∃ f, Loaded.object f ∈ ch.order ∧ ReadAs ch f (infos a)
  back : ∀ f, Loaded.object f ∈ ch.order → (∃ a < inputs.files.val.length, ReadAs ch f (infos a)) ∨ ∀ s ∈ ch.files[f]!.symbols, s.binding = 0
  /-- Every table of symbols starts with an empty row. -/
  first : ∀ (a : Nat) z, (infos a).symbols[0]? = some z → z.binding = 0
  bytes : ∀ (a i : Nat) z, a < inputs.files.val.length → (infos a).symbols[i]? = some z → ∀ x ∈ z.name, x < 256
  /-- No option hides the names of an archive or keeps the first of several definitions. -/
  shown : ∀ f ∈ ch.files, f.withheld = false
  one : ch.multiple = false
  plain : ∀ f ∈ ch.files, ∀ s ∈ f.symbols, s.name.splitOn "@" = [s.name]
  order : ∀ f, Loaded.object f ∈ ch.order → f < ch.files.size

/-- A symbol in both linkers. -/
private theorem ReadAs.symbol {ch : Choosing} {f : Nat} {i : FileInfo} (h : ReadAs ch f i) {j : Nat} {z} (at_ : i.symbols[j]? = some z) (nz : j ≠ 0) :
    j < ch.files[f]!.symbols.size ∧ ch.files[f]!.symbols[j]!.name = ofLetters z.name ∧ ch.files[f]!.symbols[j]!.binding = z.binding ∧
      ch.files[f]!.symbols[j]!.visibility = z.other % 4 := by
  obtain ⟨bytes,path,o,read,x86,old,eq⟩ := h
  have d := (SystemLink.Reader.retained read x86 old).decoded
  obtain ⟨spell,bind_,_⟩ := d.symbols j z at_ nz
  rw [eq]
  exact ⟨by rw [d.count]; exact (Array.getElem?_eq_some_iff.mp at_).1,spell,bind_,SystemLink.Reader.seen read x86 old at_⟩

private theorem ReadAs.count {ch : Choosing} {f : Nat} {i : FileInfo} (h : ReadAs ch f i) : ch.files[f]!.symbols.size = i.symbols.size := by
  obtain ⟨bytes,path,o,read,x86,old,eq⟩ := h
  rw [eq]; exact (SystemLink.Reader.retained read x86 old).decoded.count

variable {inputs : Inputs (σ := σ)} {on : Contents} {infos : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat} {ch : Choosing}

/-- **The visibility of a name is the one that the Lean linker notes for it.** -/
theorem noted_exact (occurs : Occurs inputs on infos route sh) (same : SameObjects inputs infos ch)
    (all : inputs.policy.lld_duplicates = true ∨ inputs.policy.allow_multiple_def = false)
    (unwrapped : ∀ p ∈ places on inputs.files.val.length, (on.at_ p.1 p.2).wrapped = false)
    (roots : List String) {p : Place} (here : p ∈ places on inputs.files.val.length) :
    visible inputs.policy (mentions inputs on (places on inputs.files.val.length) (nameAt on p)) =
      noted (Resolved.notes ch roots) (ofLetters (spelling infos on p)) := by
  -- The bytes of the spell.
  have small : ∀ x ∈ spelling infos on p, x < 256 := by
    obtain ⟨a,inside,mine⟩ := List.mem_flatMap.mp here
    have file : p.1 = a := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp mine; rfl
    intro x m
    unfold spelling at m
    cases at_ : (infos p.1).symbols[(on.at_ p.1 p.2).symbol.val]? with
    | none => rw [at_] at m; cases m
    | some z => rw [at_] at m; exact same.bytes _ _ z (file ▸ List.mem_range.mp inside) at_ x m
  refine (visible_strictest all _).unique ((noted_strictest _ _).congr fun w some_ => ?_)
  rw [noted_seen some_ same.one same.shown same.plain same.order]
  constructor
  · rintro ⟨f,i,there,spell,v⟩
    have ms : ch.files[f]!.symbols[i]! ∈ ch.files[f]!.symbols := by rw [getElem!_pos _ i there.symbol.2]; exact Array.getElem_mem _
    obtain ⟨a,lt,reads⟩ := (same.back f there.file).resolve_right fun none_ => there.global (none_ _ ms)
    have li : i < (infos a).symbols.size := by rw [← reads.count]; exact there.symbol.2
    have at_ := Array.getElem?_eq_getElem li
    obtain ⟨_,spell_,bind_,seen⟩ := reads.symbol at_ (by have := there.symbol; omega)
    have spelt : (infos a).symbols[i].name = spelling infos on p := by
      rw [← CoreLink.letters_exact (same.bytes a i _ lt at_),← spell_,spell]
      exact CoreLink.letters_exact small
    have file := List.getElem?_eq_getElem (l := inputs.files.val) lt
    have visits := occurs.visits here file
    have mem : look inputs.files.val[a] (maskOf inputs a) (on.leaves a) a i ∈ visited inputs on (nameAt on p) a := by
      rw [visits]
      refine List.mem_map.mpr ⟨(i,(infos a).symbols[i]),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
      · rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList]; exact at_
      · simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,spelt,and_true]
        rw [← bind_]; exact there.global
    have mem : look inputs.files.val[a] (maskOf inputs a) (on.leaves a) a i ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p) := by
      rw [by_file]; exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr lt,mem⟩
    rw [← mentions_symbols] at mem
    obtain ⟨⟨o,wrapped⟩,mo,eq⟩ := List.mem_map.mp mem
    refine ⟨_,mo,?_⟩
    have unw : wrapped = false := by
      obtain ⟨q,mq,made⟩ := List.mem_filterMap.mp mo
      obtain ⟨_,_,made⟩ := Option.map_eq_some_iff.mp made
      cases made; exact unwrapped q (List.mem_filter.mp mq).1
    dsimp only at eq
    subst eq unw
    obtain ⟨x,there'⟩ : ∃ x, inputs.files.val[a].symbols.val[i]? = some x := ⟨_,List.getElem?_eq_getElem (by rw [occurs.sizes a _ file]; exact li)⟩
    rw [← v,seen,← same.others a i _ x _ file there' at_]
    simp [spoken,look,there']
  · rintro ⟨⟨o,wrapped⟩,mo,v⟩
    have unw : wrapped = false := by
      obtain ⟨q,mq,made⟩ := List.mem_filterMap.mp mo
      obtain ⟨_,_,made⟩ := Option.map_eq_some_iff.mp made
      cases made; exact unwrapped q (List.mem_filter.mp mq).1
    subst unw
    have mem : o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p) := by
      rw [← mentions_symbols]; exact List.mem_map.mpr ⟨_,mo,rfl⟩
    rw [by_file] at mem
    obtain ⟨a,ma,mem⟩ := List.mem_flatMap.mp mem
    have lt := List.mem_range.mp ma
    have file := List.getElem?_eq_getElem (l := inputs.files.val) lt
    rw [occurs.visits here file] at mem
    obtain ⟨⟨i,z⟩,listed,rfl⟩ := List.mem_map.mp mem
    clear mem
    obtain ⟨mem,q⟩ := List.mem_filter.mp listed
    rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at mem
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at q
    have spelt := LinkObjects.key_unique (same.bytes a i z lt mem) small q.2
    have nz : i ≠ 0 := by rintro rfl; exact q.1 (same.first a z mem)
    obtain ⟨f,mf,reads⟩ := same.there a lt
    obtain ⟨inside,spell,bind_,seen⟩ := reads.symbol mem nz
    refine ⟨f,i,⟨mf,⟨by omega,inside⟩,by rw [bind_]; exact q.1⟩,by rw [spell,spelt],?_⟩
    obtain ⟨x,there'⟩ : ∃ x, inputs.files.val[a].symbols.val[i]? = some x :=
      ⟨_,List.getElem?_eq_getElem (by rw [occurs.sizes a _ file]; exact (Array.getElem?_eq_some_iff.mp mem).1)⟩
    rw [← v,seen,← same.others a i _ x z file there' mem]
    simp [spoken,look,there']

#print axioms noted_exact
end bald_resolve_walk
