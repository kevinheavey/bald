import LiveExtra
import BaldStageUses

/-! Section GC also marks the globals whose section it dropped (`gc_dead_globals`), and layout then gives them no value. No name that
the program needs is among them. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf Relr.Elf.Objects
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- What GC says about globals: it sweeps one only if its definition lies in a section that GC dropped. This holds for any kind of output. -/
def SweepsGlobals (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (live : Nat → Nat → Bool) (swept : Nat → Bool) : Prop :=
  ∀ (k : Nat) g, b.globals[k]? = some g → swept k = true → ∃ s u x v sec, g.def = .Section s ∧ us[s.file.val]? = some u ∧
    u.file.symbols.val[s.sym.val]? = some x ∧ v.val = s.sym.val ∧ u.file.sym_shndx v = .ok sec ∧ Solid raw (s.file.val,index x sec.val) ∧
    live s.file.val (index x sec.val) = false

/-- So a symbol that leads only to sections that stay has a global that stays. A field of a section that stays, the entry point and an
exported name are of this kind. -/
theorem SweepsGlobals.stays {raw : List ByteArray} {us : List (Parsed σ)} {b : Binding σ} {live : Nat → Nat → Bool} {swept : Nat → Bool}
    (h : SweepsGlobals raw us b live swept) {file sym k : Nat} {g} (found : b.of us file sym = some g) (at_ : b.globals[k]? = some g)
    (kept : ∀ n : Place, Leads us b file sym n → live n.1 n.2 = true) : swept k = false := by
  cases gone : swept k with
  | false => rfl
  | true =>
    obtain ⟨s,u,x,v,sec,def_,parsed,row,is,ran,_,dead⟩ := h k g at_ gone
    rw [kept _ (.global found def_ parsed row is ran)] at dead
    cases dead

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt : LinkOptions}
  {i : Input} {ps : List Part}

/-- The number of such a section in the reference. -/
theorem Linking.solid_section (h : Linking x d raw us m b opt i ps) {n : Place} (solid : Solid raw n) : n.1 < m.slots.length ∧ n.2 < 2^32 ∧
    ∃ e slot, m.section n.1 n.2 = e + LinkIndex.stride * slot ∧ e ≠ 0 ∧ e < 2^32 := by
  obtain ⟨ms,xs,members,made⟩ := h.decoded.read
  obtain ⟨old,f,s,holds,mem,is,lasts⟩ := solid
  obtain ⟨idx,new,g,u,_,c,_⟩ := h.file members made holds
  have low : s.index < 2^32 := (numbered holds.2 mem).1.trans (numbered holds.2 mem).2.2
  obtain ⟨t,_,_,index,eq,_⟩ := c.new mem lasts
  refine ⟨(List.getElem?_eq_some_iff.mp c.slot).choose,is ▸ low,t.index,idx,is ▸ eq,?_,index ▸ c.moved.small _ low⟩
  intro none_
  have := c.moved.own s mem lasts 0 (by rw [c.moved.fixed.1,← index,none_])
  unfold Edited.lasting at lasts
  simp [← this] at lasts

/-- Section GC sweeps no global of a name that the program uses. -/
theorem Linking.unswept (h : Linking x d raw us m b opt i ps) {live : Nat → Nat → Bool} (lives : Live d us opt m live i ps) {swept : Nat → Bool}
    (sweeps : SweepsGlobals raw us b live swept) {start : Defn} (win : (winners i).find (key opt.start.bytes) = some start)
    (owned : Owned d.request.gc opt i ps start) {t : Target} (selects : Selects d t) (input : t.job.source.input = i)
    (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ alive d.request.gc opt i ps start ∧ p.block.unwind = false) {file sym : Nat} {s : Objects.Symbol}
    (use : SameUse d raw m file sym s) (global : s.binding ≠ 0) {c : Defn} (named : oracle i (key s.name) = some c) (has_ : t.Has c)
    {k : Nat} {g} (found : b.of us file sym = some g) (at_ : b.globals[k]? = some g) : swept k = false := by
  cases gone : swept k with
  | false => rfl
  | true =>
    obtain ⟨r,u,y,v,sec,def_,parsed,row,is,ran,solid,dead⟩ := sweeps k g at_ gone
    obtain ⟨short,low,e,slot,number_,some_,small⟩ := h.solid_section solid
    obtain ⟨g',found',same⟩ := h.bound.names file sym s use global
    obtain rfl := Option.some.inj (found.symm.trans found')
    rw [def_] at same
    rcases same with ⟨c',win',stands⟩ | ⟨c',win',lost,_⟩
    · obtain rfl := Option.some.inj (named.symm.trans win')
      obtain ⟨u',y',v',sec',parsed',row',is',ran',_,where_⟩ := stands
      obtain rfl := Option.some.inj (parsed.symm.trans parsed')
      obtain rfl := Option.some.inj (row.symm.trans row')
      obtain rfl : v = v' := Aeneas.Std.UScalar.eq_of_val_eq (is.trans is'.symm)
      obtain rfl : sec = sec' := by simpa using ran.symm.trans ran'
      dsimp only at low number_ short
      rcases where_ with ⟨eq,_⟩ | ⟨abs,_⟩
      · rcases has_ with ⟨p,mp,own⟩ | constant
        · have := lives.kept start win owned p (inside p mp).1 (inside p mp).2 _ _ short (own.trans eq)
          rw [dead] at this
          cases this
        · have := constant_ids selects _ constant
          rw [eq,number_] at this
          unfold LinkIndex.stride inputAbs at this
          omega
      · unfold inputAbs at abs; omega
    · obtain rfl := Option.some.inj (named.symm.trans win')
      exact absurd lost (has_place selects h.decoded input (fun p mp => (List.mem_filter.mp (List.mem_filter.mp (inside p mp).1).1).1) has_ named)

/-- The same for each name in a field of the program. -/
theorem Linking.unswept_uses (h : Linking x d raw us m b opt i ps) {live : Nat → Nat → Bool} (lives : Live d us opt m live i ps) {swept : Nat → Bool}
    (sweeps : SweepsGlobals raw us b live swept) {start : Defn} (win : (winners i).find (key opt.start.bytes) = some start)
    (owned : Owned d.request.gc opt i ps start) {t : Target} (selects : Selects d t) (scanned : Scanned t) (input : t.job.source.input = i)
    (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ alive d.request.gc opt i ps start ∧ p.block.unwind = false) {file sym : Nat} {s : Objects.Symbol}
    (use : SameUse d raw m file sym s) (global : s.binding ≠ 0) (uses : t.Uses s.name)
    {k : Nat} {g} (found : b.of us file sym = some g) (at_ : b.globals[k]? = some g) : swept k = false := by
  cases gone : swept k with
  | false => rfl
  | true =>
    -- Bald takes the global from a file, so the reference has a definition of the name.
    obtain ⟨r,_,_,_,_,def_,_⟩ := sweeps k g at_ gone
    obtain ⟨c,named⟩ : ∃ c, oracle i (key s.name) = some c := by
      obtain ⟨g',found',same⟩ := h.bound.names file sym s use global
      obtain rfl := Option.some.inj (found.symm.trans found')
      rw [def_] at same
      rcases same with ⟨c,win,_⟩ | ⟨c,win,_⟩ <;> exact ⟨c,win⟩
    have := h.unswept lives sweeps win owned selects input inside use global named (scanned.placed (sited selects) uses (input ▸ named)) found at_
    rw [gone] at this
    cases this

#print axioms SweepsGlobals.stays
#print axioms Linking.unswept_uses
end BaldStage
