import DriverImageSectionsRead
import DriverPositiveExampleCommand

/-! Contents.sections for the stripped pair. Only the input program's
atom array is evaluated. All four file offsets come from the dispatched
jobs and all virtual addresses from the supplied placements. -/
namespace DriverImageSections
open SystemLink SystemLink.Meaning LinkReference.Equivalence.DriverPositiveExample
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev audit (w : Places) (f : File) : Case := ⟨PC.program,w,f⟩

structure Sites (J : Type) where
  caller : J
  firstData : J
  provider : J
  secondData : J
  src : Nat
  dst : Nat
  first : Nat
  second : Nat

variable {J : Type} (x : Batch J) (s : Sites J) (w : Places) (f : File)

structure Mapped (c : Case) (a p n flags : Nat) : Prop where
  offset : c.near a n = some p
  access : c.view.allows flags a n = true
  code : flags = 5 → c.writable a n = false

/-- Native mapping obligations only. There are no byte comparisons here. -/
structure Located : Prop where
  src : w.base[(0,1)]? = some s.src
  dst : w.base[(1,1)]? = some s.dst
  first : w.base[(0,3)]? = some s.first
  second : w.base[(1,2)]? = some s.second
  caller : Mapped (audit w f) s.src (x.start s.caller) 8 5
  firstData : Mapped (audit w f) s.first (x.start s.firstData) 1 6
  provider : Mapped (audit w f) s.dst (x.start s.provider) 1 5
  secondData : Mapped (audit w f) s.second (x.start s.secondData) 1 6

/-- Local results at the serial caller boundary, before the jobs are
joined. A successful PC32 run supplies a four-byte edit at offset three. -/
structure Copies : Prop where
  small : s.dst < 2^64
  patched : ∃ u v, Returned x s.caller u ∧
    CoreLink.Patch.put (PC.first.extract 64 72) 3 (encoded v) = .ok u ∧
    v = (s.dst : Int) - 4 - (s.src+3 : Nat) ∧ -2^31 ≤ v ∧ v < 2^31
  firstData : Returned x s.firstData (PC.first.extract 72 73)
  provider : Returned x s.provider (LinkShared.second.extract 496 497)
  secondData : Returned x s.secondData (LinkShared.second.extract 497 498)

private def row : Reloc := ⟨3,2,2,-4,none,none⟩

private theorem grown : PC.program.grown [] = PC.program := by kernel_rfl

variable {x s w f}

/-- Instantiate with the second result of serialPublication. The edit
uses the singleton puts equation of Apply.Stores.puts, before dispatch. -/
theorem fromSlices {out : J → ByteArray}
    (returned : ∀ j ∈ x.checked, Returned x j (out j))
    (members : s.caller ∈ x.checked ∧ s.firstData ∈ x.checked ∧
      s.provider ∈ x.checked ∧ s.secondData ∈ x.checked)
    (small : s.dst < 2^64)
    {v : Int} (delta : v = (s.dst : Int) - 4 - (s.src+3 : Nat))
    (fits : -2^31 ≤ v ∧ v < 2^31)
    (patch : CoreLink.Patch.puts (PC.first.extract 64 72) [(3,encoded v)] = .ok (out s.caller))
    (first : out s.firstData = PC.first.extract 72 73)
    (provider : out s.provider = LinkShared.second.extract 496 497)
    (second : out s.secondData = LinkShared.second.extract 497 498) : Copies x s := by
  obtain ⟨m,n,p,q⟩ := members
  refine ⟨small,⟨_,v,returned _ m,?_,delta,fits⟩,first ▸ returned _ n,
    provider ▸ returned _ p,second ▸ returned _ q⟩
  simp only [CoreLink.Patch.puts,List.foldlM_cons,List.foldlM_nil] at patch
  cases h : CoreLink.Patch.put (PC.first.extract 64 72) 3 (encoded v) <;>
    rw [h] at patch
  · contradiction
  · exact patch

/-- Close the input-only part of Case.data for kernel evaluation.
Neither the opened file nor the placement participates in this lookup. -/
private def input (i : Nat) : Contribution :=
  let a := PC.program.atoms[i]!
  if !a.data.code then a.data else
    let d := PC.program.link.source.files[a.file]!.sections[a.data.index]!
    if d.size == a.data.size && d.name == a.data.name then d else a.data

private theorem data (i : Nat) : (audit w f).data i = input i := rfl

private def shape (i n flags : Nat) : Bool :=
  let d := input i
  d.align == 1 && d.kind == 1 && !d.tls && d.size == n &&
    (4 ||| (if d.writes then 2 else 0) ||| if d.code then 1 else 0) == flags &&
    (d.writes || flags == 5)

private theorem placed {a p i n flags : Nat} (m : Mapped (audit w f) a p n flags)
    (ok : shape i n flags = true) :
    SectionMeans.Placed (audit w f) ((audit w f).data i) a p := by
  simp only [shape,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨align,kind⟩,tls⟩,size⟩,mode⟩,access⟩ := ok
  rw [data]
  refine ⟨by rw [align,Nat.mod_one],by simp [Contribution.zero,kind],by rw [size]; exact m.offset,
    by simp [Case.noted,kind],by simp [tls],by rw [mode,size]; exact m.access,?_⟩
  rw [size]
  exact access.imp_right fun eq => .inl (m.code eq)

private theorem target {t : Nat} (dst : w.base[(1,1)]? = some t) :
    FieldMeans.Reaches (audit w f) 0 ((audit w f).data 0) row t := by
  let c := audit w f
  let k := c.link.key 0 2
  have place : c.place k = .inside 1 1 0 := by rfl
  have dyn : c.dynamic k = false := by
    rw [Case.dynamic,show c.plan.dynamic k = false by rfl,Bool.false_and]
  have normal : c.indirect k = false := by
    rw [Case.indirect,show (c.plan.kind k == 10) = false by rfl,Bool.false_and]
  have ordinary : Case.mergeable (c.link.source.files[1]!.sections[1]!) = false := by
    change Case.mergeable (PC.program.link.source.files[1]!.sections[1]!) = false
    kernel_rfl
  have home : c.home (1,1) 0 = some t := by
    change Option.map (·+0) w.base[(1,1)]? = _
    rw [dst]; rfl
  unfold FieldMeans.Reaches
  split
  · rename_i call
    have no : [0xe8,0xe9].contains (Relr.Elf.bytes ((audit w f).data 0).data (row.offset-1)) = false := by
      rw [data]
      kernel_rfl
    rw [no,Bool.and_false,Bool.false_and] at call
    contradiction
  change c.immobile k = false ∧ c.stands k t _ _ = true
  constructor
  · rw [Case.immobile,place,Bool.and_false]
  · simp only [Case.stands,place,dyn,normal,ordinary,Bool.false_eq_true,ite_false,home,beq_self_eq_true]

private theorem empty {i a : Nat} (zero : ((audit w f).data i).size = 0)
    (align : ((audit w f).data i).align = 1) : (audit w f).holds i a = true := by
  simp [Case.holds,zero,align,Nat.mod_one]

theorem sections {b : ByteArray} {point : Nat}
    (run : Published x b) (startup : w.startup = some (point,point))
    (opened : File.open b w.startup = .ok f)
    (loc : Located x s w f) (jobs : Copies x s) :
    (Case.mk (PC.program.grown []) w f).sections = true := by
  rw [grown]
  rw [startup] at opened
  let c := audit w f
  have opened' : File.open b (some (point,point)) = .ok c.file := opened
  have count : c.program.atoms.size = 6 := by rfl
  change c.sections = true
  apply List.all_eq_true.mpr
  rintro ⟨i,a⟩ mem
  simp only [Case.present,List.mem_filterMap,List.mem_range,Option.map_eq_some_iff,
    Prod.mk.injEq] at mem
  obtain ⟨k,lt,y,lookup,rfl,rfl⟩ := mem
  apply Bool.or_eq_true_iff.mpr
  right
  change c.holds k y = true
  have clean (n : Nat) (base : Nat) (j : J)
      (placed : SectionMeans.Placed c (c.data n) base (x.start j))
      (job : Returned x j (c.data n).data)
      (full : (c.data n).data.size = (c.data n).size) (none_ : (c.data n).relocs = #[]) :
      c.holds n base = true := plain run opened' placed job full none_
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · have same : y = s.src := Option.some.inj (lookup.symm.trans loc.src)
    subst y
    obtain ⟨u,v,job,patch,delta,fits⟩ := jobs.patched
    have src : (c.data 0).data = PC.first.extract 64 72 := by rw [data]; kernel_rfl
    rw [← src] at patch
    refine caller (r := row) run opened' (placed loc.caller (by kernel_rfl)) job ?_ ?_ rfl patch jobs.small ?_ fits ?_
    · rw [data]; kernel_rfl
    · rw [data]; kernel_rfl
    · exact delta
    · rw [show c.program.atoms[0]!.file = 0 by rfl]
      exact target loc.dst
  · have same : y = s.first := Option.some.inj (lookup.symm.trans loc.first)
    subst y
    refine clean 1 _ _ (placed loc.firstData (by kernel_rfl)) ?_ ?_ ?_
    · rw [show (c.data 1).data = PC.first.extract 72 73 by rw [data]; kernel_rfl]
      exact jobs.firstData
    all_goals rw [data]; kernel_rfl
  · apply empty <;> rw [data] <;> kernel_rfl
  · have same : y = s.dst := Option.some.inj (lookup.symm.trans loc.dst)
    subst y
    refine clean 3 _ _ (placed loc.provider (by kernel_rfl)) ?_ ?_ ?_
    · rw [show (c.data 3).data = LinkShared.second.extract 496 497 by rw [data]; kernel_rfl]
      exact jobs.provider
    all_goals rw [data]; kernel_rfl
  · have same : y = s.second := Option.some.inj (lookup.symm.trans loc.second)
    subst y
    refine clean 4 _ _ (placed loc.secondData (by kernel_rfl)) ?_ ?_ ?_
    · rw [show (c.data 4).data = LinkShared.second.extract 497 498 by rw [data]; kernel_rfl]
      exact jobs.secondData
    all_goals rw [data]; kernel_rfl
  · apply empty <;> rw [data] <;> kernel_rfl

#print axioms fromSlices
#print axioms sections
end
end DriverImageSections
