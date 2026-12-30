import ShortCompleteProofs
import ShortSectionAgreeProofs
import ShortHaveProofs

/-! The layout that the detailed description gives a file with a loader has all that the exported rows rest on (`Laidout`). -/
namespace Short
open SystemLink (Key Place)
open SystemLink.Meaning
open CoreLink (letters)
open Relr

variable {x : Inputs} {c : Case} {moves : Bool} {r : Request}

/-- The layout that the detailed description gives a file. -/
noncomputable abbrev laidOf (y : Inputs) (c : Case) : Layout := layoutOf y c (storageOf c.link y.size) fun _ _ _ => none

/-- What the detailed description says about the sections, and the test about how both read them. -/
structure LaidCase (y : Inputs) (c : Case) : Prop where
  sections : c.sections = true
  listed : c.listed = true
  apart : c.apart = true
  stems : c.stems = true
  sources : ∀ t ∈ Agree.sources y c (dropped y), t.2 = true
  addresses : ∀ t ∈ Agree.addresses y c, t.2 = true

namespace LaidCase
variable {y : Inputs} (a : LaidCase y c)
include a

theorem parts : Parts y c (storageOf c.link y.size) := Agree.sources_sound a.sources

theorem known : Agree.Addresses y c := Agree.addresses_sound a.addresses

theorem placed : Placed y (laidOf y c) c (originOf c (storageOf c.link y.size)) := places a.parts a.known.complete a.listed a.sections a.stems

theorem addressed : Addressed y (laidOf y c) c (storageOf c.link y.size) := Agree.addressed_ a.parts a.known a.listed _

theorem plain {q : Nat × Nat} (mq : q ∈ (laidOf y c).kept) (some_ : (y.at_ q).writes = true ∨ (y.at_ q).threads = true ∨ (y.at_ q).code = true) :
    (y.at_ q).merges = false ∧ (y.at_ q).frames = false := by
  obtain ⟨h1,h2,h3,_⟩ := mem_kept.mp mq
  exact a.known.kinds q h1 h2 h3 some_

end LaidCase

theorem target_common {o : Nat} {s : Symbol} {n : Name} (e : s.target o = .common n) : s.common = true ∧ n = s.name := by
  unfold Symbol.target at e
  repeat' split at e
  all_goals first | (cases e; done) | (cases e; exact ⟨by assumption,rfl⟩)

/-- **The exported rows have a layout to rest on.** -/
theorem LaidCase.laidout (a : LaidCase (objects x) c) (h : Loaded c moves) : Laidout (r := r) x (laidOf (objects x) c) c (storageOf c.link (objects x).size) where
  addressed := a.addressed
  kept := by
    intro q mem
    obtain ⟨_,_,_,_,why⟩ := mem_kept.mp mem
    unfold Agree.present
    simp only [Bool.or_eq_true]
    rcases why with e | e | e <;> simp [e]
  block := a.known.block
  flat := a.known.threads
  edge := by
    intro n p v small right is
    unfold Agree.edge at right
    have spelt : ∀ {ms : List String}, ms.contains (CoreLink.ofLetters n) = true → ∃ m ∈ ms, n = ascii m := fun has =>
      ⟨_,List.contains_iff_mem.mp has,(CoreLink.letters_exact small).symm⟩
    split at right
    · rename_i has
      obtain ⟨m,mem,rfl⟩ := spelt has
      have : p = .codeEnd := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl <;> exact (Option.some.inj is).symm
      subst this
      exact serves_code a.placed right fun q mq yes => a.plain mq (.inr (.inr yes))
    split at right
    · rename_i has
      obtain ⟨m,mem,rfl⟩ := spelt has
      have : p = .dataEnd := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl <;> exact (Option.some.inj is).symm
      subst this
      exact serves_data a.placed right fun q mq yes => a.plain mq (.inl yes)
    · simp only [Bool.and_eq_true] at right
      obtain ⟨m,mem,rfl⟩ := spelt right.1
      have : p = .end_ := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl <;> exact (Option.some.inj is).symm
      subst this
      exact serves_end a.placed right.2
  resolver := by
    intro o i k row ten at_ shows d
    have holds := d.resolver ten
    unfold Agree.resolver at holds
    split at holds
    · rename_i g n off place
      simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,Option.isNone_iff_eq_none,at_,Option.all_some,bne_iff_ne] at holds
      obtain ⟨⟨⟨some_,tls⟩,merges⟩,lone⟩ := holds
      obtain ⟨f,home⟩ := Option.isSome_iff_exists.mp some_
      obtain ⟨key,file,sym⟩ := d.key
      have kind := d.plan_kind.trans ten
      have own : storageOf c.link (objects x).size (g,n) = none := by
        have meets := d.meets
        rw [place] at meets
        generalize e : (objects x)[o]!.symbols[i]!.target o = t at meets
        cases meets with
        | inside own => exact own
        | common own =>
          -- COMMON storage is for variables.
          obtain ⟨_,y,_,_,_,size⟩ := d.row
          have yes := (target_common e).1
          dsimp only at size
          rw [ite_eq_left yes] at size
          have := size.2.1
          omega
      exact ⟨g,n,off,f,{
        place, own, home
        code := ⟨tls,merges⟩
        kind
        stub := by rw [key] at kind place; exact a.addressed.stub o i g n off f file sym kind place home
        lone := fun is => lone.resolve_right fun no => no is }⟩
    · cases holds
  alone := by
    intro o i k row s yes shows d e mem
    obtain ⟨f,y,def_,_,kind,size⟩ := d.row
    dsimp only at size
    rw [ite_eq_left yes] at size
    obtain ⟨solid,one,some_,large,_⟩ := size
    have target : s.target o = .common s.name := by
      have := d.same
      unfold Symbol.target
      rw [show s.same = none from d.same]
      simp [show s.common = true from yes,show s.absolute = false from solid]
    -- The storage is in the program, with the size of the row.
    have meets := d.meets
    rw [show (objects x)[o]!.symbols[i]!.target o = .common s.name from target] at meets
    generalize place : c.place k = p at meets
    cases meets with
    | @common g n _ own =>
      have direct : c.indirect k = false := by
        unfold Case.indirect
        rw [d.plan_kind,one]
        rfl
      obtain ⟨e_,_⟩ := h.exported_row shows
      have extent : (nameRow c.bytes row).size = y.size := by
        have facts : (Loaded.defined c k).2 = (y.binding,y.kind,y.size) := by unfold Loaded.defined; rw [def_]
        rcases e_.size with no | same | ⟨⟨m,at_⟩,_⟩ | ⟨_,zero,_⟩
        · rw [direct] at no; cases no
        · rw [facts] at same; exact same
        · exact absurd at_ (d.solid.1 m)
        · rw [facts] at zero
          dsimp only at zero
          omega
      -- The row leads to the storage.
      have base : c.places.base[(g,n)]? = some (nameRow c.bytes row).value := by
        have leads := e_.leads
        unfold Loaded.Leads at leads
        rw [place] at leads
        have tls : c.link.source.files[g]!.sections[n]!.tls = false := by
          rw [Bool.eq_false_iff]
          intro yes
          have := (a.known.threads (g,n) yes).2
          rw [own] at this
          cases this
        have whole : Case.mergeable c.link.source.files[g]!.sections[n]! = false := a.parts.unmerged _ _ own
        simp only [direct,tls,whole,Bool.false_eq_true,false_and,ite_false,or_self] at leads
        obtain ⟨b,at_,value⟩ := Option.map_eq_some_iff.mp leads
        rw [at_,← value]
        rfl
      obtain ⟨here,there⟩ := common_at (changed := fun _ _ _ => none) a.parts a.known.complete a.listed own base
      have name : s.name = (objects x)[o]!.symbols[i]!.name := rfl
      rw [target,extent]
      show e.1 = (laidOf (objects x) c).common s.name ∨ e.1+e.2.1 ≤ (laidOf (objects x) c).common s.name ∨ (laidOf (objects x) c).common s.name+y.size ≤ e.1
      have mine : ((laidOf (objects x) c).common s.name,(commonSize (objects x) s.name).1,true) ∈ (laidOf (objects x) c).data (objects x) := by
        unfold Layout.data
        refine List.mem_append_right _ (List.mem_map.mpr ⟨s.name,List.mem_filter.mpr ⟨there,?_⟩,rfl⟩)
        rw [name,large]
        simpa using some_
      have apart := List.pairwise_iff_getElem.mp (a.placed.apart a.apart)
      obtain ⟨p,lp,hp⟩ := List.getElem_of_mem mem
      obtain ⟨q,lq,hq⟩ := List.getElem_of_mem mine
      rcases Nat.lt_trichotomy p q with less | same | less
      · have := apart p q lp lq less
        rw [hp,hq] at this
        dsimp only at this
        rw [name,large] at this
        rcases this with t | t
        · exact .inr (.inl t)
        · exact .inr (.inr t)
      · subst same
        rw [← hp,hq]
        exact .inl rfl
      · have := apart q p lq lp less
        rw [hp,hq] at this
        dsimp only at this
        rw [name,large] at this
        rcases this with t | t
        · exact .inr (.inr t)
        · exact .inr (.inl t)

/-- **Others find the right names in the file**: all of `Exports`, from the detailed description and from what a checker tests on the file. -/
theorem Loaded.exports_checked (h : Loaded c moves) (o : OrderedCase c) (t : PlainTables c) (ok : c.exports = true) (a : LaidCase (objects x) c) (shared : c.shared = r.shared)
    (wanted : Agree.exported (Agree.exporting x r c) c (storageOf c.link (objects x).size) = true)
    (honest : Agree.honest (Agree.exporting x r c) c (storageOf c.link (objects x).size) = true) : Exports x r c.bytes (laidOf (objects x) c) :=
  h.exports_ o t ok (linked_versions h.mappable h.read t.close) t.named shared (a.laidout h) wanted honest

end Short
