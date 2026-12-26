import DriverBindingOffersRows
import BoundOptions

/-! Read homes from the translated resolution and parsed objects. File labels
are supplied in Bald order. No System global, winner or place participates
in the lookup. -/
namespace DriverBindingOffers
open SystemLink SystemLink.Meaning SystemLink.Stages
open BaldStage bald_output_apply_types
open Relr.Elf.Objects LinkObjects
variable {α : Type} [Foreign α] {us : List (Parsed α)} {b : Binding α}
  {raw : List ByteArray} {d : Demand} {m : Match} {opt : LinkOptions}
  {i : LinkResolve.Input} {ps : List LinkObjects.Part} {p : Selection} {k : Key} {f j : Nat} {z : Symbol}

abbrev Labels := Nat → SystemLink.Stages.Unit

/-- Only section definitions have a home in this fragment. In particular
there is no fallback to the file and row of the use. -/
def readHome (labels : Labels) (us : List (Parsed α)) (defn : bald_resolve_types.Definition) :
    Option Home := do
  let .Section s := defn | none
  let u ← us[s.file.val]?
  let x ← u.file.symbols.val[s.sym.val]?
  let v := Aeneas.Std.Usize.ofNatCore (show Aeneas.Std.U32 from s.sym).val (by scalar_tac)
  match (u.file.sym_shndx v).match with
  | .ok sec => some (.inside (labels s.file.val) (index x sec.val) x.st_value.val)
  | _ => none

def entry (labels : Labels) (us : List (Parsed α)) (g : bald_resolve_types.Global (σ := α)) :
    Option (String × Home) :=
  match (bald_resolve_types.Global.impl.name g).match with
  | .ok x => (readHome labels us g.def).map fun h => (CoreLink.ofLetters (x.val.map (·.val)),h)
  | _ => none

def table (xs : List (String × Home)) : Std.HashMap String Home :=
  xs.foldr (fun e acc => acc.insert e.1 e.2) {}

def homes (labels : Labels) (us : List (Parsed α)) (b : Binding α) : Std.HashMap String Home :=
  table (b.globals.filterMap (entry labels us))

private theorem hit {xs : List (String × Home)} {n : String} {h : Home}
    (mem : (n,h) ∈ xs) (one : ∀ y, (n,y) ∈ xs → y = h) : (table xs)[n]? = some h := by
  induction xs with
  | nil => cases mem
  | cons e xs ih =>
    change ((table xs).insert e.1 e.2)[n]? = _
    by_cases eq : e.1 = n
    · have same := one e.2 (by rw [← eq]; exact .head _)
      simp [eq,same]
    · have tail := (List.mem_cons.mp mem).resolve_left (fun is => eq (congrArg Prod.fst is.symm))
      simp [Std.HashMap.getElem?_insert,eq,ih tail (fun y hy => one y (.tail _ hy))]

/-- The translated name operation returns bytes, so converting to a System
string cannot merge two different spellings. -/
theorem home_spelt (sp : Spelt raw us m d b) {g n labels h}
    (mem : g ∈ b.globals) (spell : ∃ x, bald_resolve_types.Global.impl.name g = .ok x ∧ x.val.map (·.val) = n)
    (atHome : readHome labels us g.def = some h) :
    (homes labels us b)[CoreLink.ofLetters n]? = some h := by
  obtain ⟨x,nx,rfl⟩ := spell
  refine hit (List.mem_filterMap.mpr ⟨g,mem,by simp [entry,nx,atHome]⟩) ?_
  intro y hy
  obtain ⟨g',mg',found⟩ := List.mem_filterMap.mp hy
  unfold entry at found
  split at found
  · rename_i x' nx'
    obtain ⟨h',read,eq⟩ := Option.map_eq_some_iff.mp found
    have bytes (a : Aeneas.Std.Slice Aeneas.Std.U8) :
        CoreLink.letters (CoreLink.ofLetters (a.val.map (·.val))) = a.val.map (·.val) := by
      apply CoreLink.letters_exact
      intro c mc
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp mc
      exact v.hBounds
    have same := congrArg CoreLink.letters (congrArg Prod.fst eq)
    dsimp only at same
    rw [bytes,bytes] at same
    have is := sp.once g' mg' g mem x' x (Aeneas.Std.Result.match.isOk.mp nx') nx same
    rw [is,atHome] at read
    exact (congrArg Prod.snd eq).symm.trans (Option.some.inj read).symm
  · cases found

/-- Decode the physical part of the old agreement. Inverting the file stride
recovers the actual provider even if a different file uses the name. -/
theorem section_home {s : bald_input_types.InputSymbolId} {labels : Labels}
    (direct : m.slots = List.range us.length) (place : ∀ a n, m.place a n = n)
    (small : z.sect < 0xff00) (stands : StandsFor us m s (fromSymbol f j z)) :
    s.file.val = f ∧ readHome labels us (.Section s) = some (.inside (labels f) z.sect z.value) := by
  obtain ⟨u,x,v,sec,file,row,num,ran,value,loc⟩ := stands
  have lt := (List.getElem?_eq_some_iff.mp file).1
  have low : z.sect < LinkIndex.stride := by unfold LinkIndex.stride; omega
  have bound : sec.val < 2^32 := by scalar_tac
  have lim : index x sec.val < LinkIndex.stride := by
    unfold index LinkIndex.stride
    split <;> omega
  rcases loc with ⟨same,_⟩ | ⟨_,abs⟩
  · change z.sect + LinkIndex.stride * f = m.section _ _ at same
    rw [Match.section,place,direct,List.getD_eq_getElem?_getD,List.getElem?_range lt] at same
    obtain ⟨eq,part⟩ := (LinkIndex.unique low lim).mp same
    have pos : Aeneas.Std.Usize.ofNatCore (show Aeneas.Std.U32 from s.sym).val (by scalar_tac) = v :=
      Aeneas.Std.UScalar.eq_of_val_eq num.symm
    change z.value = x.st_value.val at value
    refine ⟨eq.symm,?_⟩
    simp [readHome,file,row,pos,ran,eq,part,value]
  · change (z.sect + LinkIndex.stride * f) % LinkIndex.stride = LinkIndex.inputAbs at abs
    rw [(LinkIndex.split low).2] at abs
    unfold LinkIndex.inputAbs at abs
    omega

/-- A surviving physical strong winner excludes passing over the winner,
COMMON allocation, linker definitions and all undefined cases. -/
theorem Regular.section (r : Regular p k raw i ps f j z)
    {defn : bald_resolve_types.Definition}
    (agree : SameDefinition us m i ps z.name defn ∨ Passes us m i ps z.name defn) :
    ∃ s, defn = .Section s ∧ StandsFor us m s (fromSymbol f j z) := by
  obtain ⟨q,mem,id⟩ := r.part
  have win := r.sole.wins
  have low : z.sect < LinkIndex.stride := by have := r.sole.2.2.1; unfold LinkIndex.stride; omega
  have physical : (fromSymbol f j z).sectionId % LinkIndex.stride = z.sect :=
    (LinkIndex.split low).2
  rcases agree with same | ⟨t,w,unplaced,_⟩
  · cases defn with
    | Section s =>
      obtain ⟨t,w,stands⟩ := same
      cases Option.some.inj (w.symm.trans win)
      exact ⟨s,rfl,stands⟩
    | Common size align =>
      obtain ⟨t,w,_,_,common,_⟩ := same
      cases Option.some.inj (w.symm.trans win)
      rw [common,(LinkIndex.split (by decide : LinkIndex.inputCommon < LinkIndex.stride)).2] at physical
      have := r.sole.2.2.1
      unfold LinkIndex.inputCommon at physical
      omega
    | Absolute _ _ _ _ =>
      obtain ⟨t,w,_,abs⟩ := same
      cases Option.some.inj (w.symm.trans win)
      exact absurd id (abs q mem)
    | LinkerDefined => exact absurd id (same _ win q mem)
    | _ => exact absurd id ((same _ win).2 q mem)
  · cases Option.some.inj (w.symm.trans win)
    exact absurd id ((unplaced.resolve_left r.kept).2.2 q mem)

#print axioms home_spelt
#print axioms section_home
#print axioms Regular.section

/-- Direct objects, without edits, have the same numbering in both reads. -/
structure Direct (d : Demand) (raw : List ByteArray) (us : List (Parsed α)) (m : Match) : Prop where
  contents : LinkReference.Equivalence.Contents d raw
  slots : m.slots = List.range us.length
  length : raw.length = us.length
  place : ∀ a n, m.place a n = n
  symbol : ∀ a n, m.symbol a n = n

theorem Regular.use (r : Regular p k raw i ps f j z) (a : Direct d raw us m) :
    SameUse d raw m f j z := by
  obtain ⟨bytes,_,_,info,atFile,_,_,old,row,_⟩ := r.read
  have lt := (List.getElem?_eq_some_iff.mp atFile).1
  rw [a.length] at lt
  exact ⟨⟨raw,bytes,bytes,info,info,f,a.contents,atFile,by rw [a.slots,List.getElem?_range lt],
    atFile,old,old,(Array.getElem?_eq_some_iff.mp row).choose,by rw [a.symbol]; exact row⟩⟩

/-- The same table supplies both facts. A regular provider cannot have
been taken over by an image bound, even if the command asked for it. -/
theorem regular_home (a : Direct d raw us m) (bound : Bound d raw us m b opt i ps)
    (sp : Spelt raw us m d b) (r : Regular p k raw i ps f j z)
    (global : p.link.isGlobal k = true) {labels : Labels} (label : labels f = Chosen.called p f) :
    ¬ b.Own (CoreLink.letters (p.link.name k)) ∧
    (homes labels us b)[p.link.name k]? = some (Chosen.home p k) := by
  have use := r.use a
  have nonlocal : z.binding ≠ 0 := by rw [r.sole.1]; decide
  obtain ⟨g,atG,agree⟩ := bound.names f j z use nonlocal
  obtain ⟨mem,x,nx,bytes⟩ := sp.spelt f j z g use nonlocal atG
  obtain ⟨s,defn,stands⟩ := r.section agree
  have decoded := (section_home (labels := labels) a.slots a.place r.sole.2.2.1 stands).2
  rw [r.row.2.1]
  constructor
  · have small : ∀ c ∈ z.name, c < 256 := by
      rw [← bytes]
      intro c mc
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp mc
      exact v.hBounds
    rw [CoreLink.letters_exact small]
    intro own
    obtain ⟨q,mq,id⟩ := r.part
    exact ((bound.own _ own _ r.sole.wins).resolve_left r.kept) q mq id
  · rw [r.home global,← label]
    exact home_spelt sp mem ⟨x,nx,bytes⟩ (by rw [defn]; exact decoded)

/-- The actual definitions condition of Chosen.Fits, including both roots
and relocation uses. Other fields of the report are left alone. -/
theorem definitions (a : Direct d raw us m) (bound : Bound d raw us m b opt i ps)
    (sp : Spelt raw us m d b) {labels : Labels} {c : Chosen} (report : c.homes = homes labels us b)
    (all : ∀ k ∈ c.used p, ∃ f j z, Regular p k raw i ps f j z ∧ labels f = Chosen.called p f) :
    (∀ k ∈ c.used p, ¬ b.Own (CoreLink.letters (p.link.name k))) ∧
    c.moved p = [] ∧ (c.conditions p)[2]? = some ("definitions",true) := by
  have every (k : Key) (used : k ∈ c.used p) :
      ¬ b.Own (CoreLink.letters (p.link.name k)) ∧
      (homes labels us b)[p.link.name k]? = some (Chosen.home p k) := by
    obtain ⟨f,j,z,r,label⟩ := all k used
    exact regular_home a bound sp r (List.mem_filter.mp used).2 label
  have empty : c.moved p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k used
    have eq := (every k used).2
    unfold Chosen.home at eq
    simp [report,eq]
  exact ⟨fun k hk => (every k hk).1,empty,by simp [Chosen.conditions,empty]⟩

#print axioms Regular.use
#print axioms regular_home
#print axioms definitions
end DriverBindingOffers
