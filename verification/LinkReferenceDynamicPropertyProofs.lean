import LinkReferenceDynamicTlsCallProofs
import LinkReferenceDynamicIbt
import LinkReferenceDynamicGcRuntime
import LinkReferencePropertyProofs

/-! The property words come from the selected files, even if their
last code and frame are collected. The IBT bit controls both branch
targets in the actual TLS resolver PLT. -/
namespace LinkReference.Dynamic.Properties
open LinkProperty
open Relr.Elf Relr.Dynamic.PltX86

private theorem mergedWord (i : LinkResolve.Input) {k : Nat} (kind : k ∈ kinds) :
    ((merged i).lookup k).getD 0 = value k (files i) := by
  cases h : (merged i).lookup k with
  | none =>
    have zero : value k (files i) = 0 := by
      apply Classical.byContradiction
      intro nz
      have mem := (listed i k _).mpr ⟨kind,rfl,keep_nonzero k (files i) nz⟩
      have ne := List.lookup_eq_none_iff.mp h _ mem
      simp at ne
    exact zero.symm
  | some bits =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have mem : (k,bits) ∈ merged i := by simp [eq]
    exact ((listed i k bits).mp mem).2.1.symm

private theorem lookupFilter (rows : Rows) (k : Nat) (test : Nat → Bool) :
    (rows.filter (test ·.1)).lookup k = if test k then rows.lookup k else none := by
  induction rows with
  | nil => simp
  | cons p rows ih =>
    obtain ⟨n,v⟩ := p
    by_cases eq : k = n
    · subst n
      cases h : test k <;> simp [h,ih]
    have ne := beq_eq_false_iff_ne.mpr eq
    cases h : test n <;> simp [List.lookup_cons,ne,h,ih]

/-- The entry object's optional baseline ISA request cannot change
any other property, including a marker or an explicit zero size. -/
theorem baselineOther (rows : Rows) {k : Nat} (other : k ≠ isaNeeded) :
    (Ibt.baseline rows).lookup k = rows.lookup k := by
  have ne := beq_eq_false_iff_ne.mpr other
  unfold Ibt.baseline
  dsimp only
  rw [List.lookup_append,List.lookup_append,List.lookup_cons,ne,
    lookupFilter rows k (fun n => decide (n < isaNeeded)),
    lookupFilter rows k (fun n => decide (n > isaNeeded))]
  rcases Nat.lt_or_gt_of_ne other with lt | gt
  · simp [lt,Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · simp [gt,Nat.not_lt_of_ge (Nat.le_of_lt gt)]

/-- The candidate's stack size is the maximum request over the
selected files. The startup stub contributes neither a request
nor a NO_COPY_ON_PROTECTED marker. -/
theorem runtimeLimits {j : Job} {b : ByteArray} {os : List LinkResolve.Object} {startup : Bool}
    (mergeRows : j.properties = merge os startup) (ok : Ibt.Notes j b) :
    ∃ rows, (PropertyAudit.program rows b).toOption.isSome = true ∧
      (∀ n, (rows.lookup stackSize).getD 0 ≤ n ↔
        ∀ o ∈ os, o.fileSlot.isSome = true → word stackSize o ≤ n) ∧
      ∀ k, (k = stackSize ∨ k = noCopy) →
        ((rows.lookup k).isSome = true ↔
          ∃ o ∈ os, o.fileSlot.isSome = true ∧ (o.properties.lookup k).isSome = true) := by
  have fixed : ∃ rows, (PropertyAudit.program rows b).toOption.isSome = true ∧
      ∀ k, k ≠ isaNeeded → rows.lookup k = j.properties.lookup k := by
    rcases ok with exactRows | ⟨_,base⟩
    · exact ⟨_,exactRows,fun _ _ => rfl⟩
    · exact ⟨_,base,fun _ ne => baselineOther _ ne⟩
  obtain ⟨rows,read,same⟩ := fixed
  refine ⟨rows,read,?_,?_⟩
  · intro n
    rw [same stackSize (by decide),mergeRows,merge,mergedWord _ (by decide : stackSize ∈ kinds),
      stack_limit]
    cases startup <;> simp [files,inputs,LinkResolve.select,LinkResolve.drain,LinkProperty.word,stub]
  · intro k tag
    have ne : k ≠ isaNeeded := by rcases tag with rfl | rfl <;> decide
    have present (cells : Rows) : (cells.lookup k).isSome = true ↔ ∃ v, (k,v) ∈ cells := by
      simp [List.lookup_isSome_iff,Prod.exists]
    rw [same k ne,mergeRows,merge,present,requested _ tag]
    cases startup <;> simp [files,inputs,LinkResolve.select,LinkResolve.drain,stub,and_assoc]

/-- USED requires a descriptor in every selected object. The
synthesized glibc entry has none, including for the legacy ISA keys. -/
theorem startupUsed {j : Job} {os : List LinkResolve.Object}
    (mergeRows : j.properties = merge os true) {k : Nat} (kind : k ∈ usedKinds) :
    j.properties.lookup k = none := by
  have distinct : ∀ n ∈ usedKinds, n ≠ stackSize ∧ n ≠ noCopy ∧ n ∉ featureKinds := by decide
  obtain ⟨size,marker,feature⟩ := distinct k kind
  rw [mergeRows,merge,List.lookup_eq_none_iff]
  rintro ⟨key,v⟩ mem
  apply bne_iff_ne.mpr
  intro eq
  dsimp at eq
  subst key
  obtain ⟨_,rfl,keep⟩ := (listed ..).mp mem
  simp [retain,value,size,marker,feature,kind,files,inputs,LinkResolve.select,
    LinkResolve.drain,stub] at keep

theorem enabled {j : Job} {os : List LinkResolve.Object} {startup : Bool}
    (mergeRows : j.properties = merge os startup) :
    let selected := files (inputs os startup)
    j.ibt = true ↔ selected ≠ [] ∧
      ∀ o ∈ selected, (word feature1 o).testBit 0 = true := by
  unfold Job.ibt
  rw [mergeRows,merge,mergedWord _ (by decide : feature1 ∈ kinds)]
  exact feature _ 0 (by decide)

theorem unmarked {j : Job} {os : List LinkResolve.Object}
    (mergeRows : j.properties = merge os true) : j.ibt = false := by
  have first : stub os.length ∈ files (inputs os true) := by
    simp [files,inputs,LinkResolve.select,LinkResolve.drain,stub]
  apply Bool.eq_false_iff.mpr
  intro set
  have on := ((enabled mergeRows).mp set).2 _ first
  simp [LinkProperty.word,stub] at on

theorem collected {p q : Libc.Program} {g : Relr.Dynamic.Gc.Graph}
    (done : GcRuntime.collect p g = .ok q) (startup : Bool) :
    merge (q.files.map Batch.ObjectFile.owner) startup =
      merge (p.files.map Batch.ObjectFile.owner) startup := by
  unfold GcRuntime.collect at done
  obtain ⟨_,_,done⟩ := LinkObjects.bind_read done
  obtain ⟨_,_,done⟩ := LinkObjects.bind_read done
  cases done
  simp only [List.map_map,Function.comp_def,GcRuntime.keep,Batch.Common.sweep]

theorem published {j : Job} {m : Map} {b : ByteArray}
    (ok : Protection.Matches j m b) (nonempty : j.properties ≠ []) :
    ∃ p, (loads b).filter PropertyAudit.property = [p] ∧ PropertyAudit.Valid b p ∧
      decode b p.segment.offset p.segment.filesz = .ok j.properties ∧
      PropertyAudit.directoryRow b (some p.segment) 3 11 = .ok () := by
  obtain ⟨s,read,has,sectionRow⟩ := ok.1
  have yes : s.isSome = true := by
    rw [has]
    cases h : j.properties with
    | nil => exact False.elim (nonempty h)
    | cons => rfl
  specialize sectionRow yes
  obtain ⟨h,rfl⟩ := Option.isSome_iff_exists.mp yes
  have parse : PropertyAudit.program j.properties b = .ok (some h) := by
    cases eq : PropertyAudit.program j.properties b <;> simp [eq,Except.toOption] at read
    exact congrArg Except.ok read
  obtain ⟨p,single,rfl,valid,rows⟩ := PropertyAudit.observed parse
  refine ⟨p,single,valid,rows,?_⟩
  cases eq : PropertyAudit.directoryRow b (some p.segment) 3 11 <;> simp [eq,Except.toOption] at sectionRow ⊢

theorem dispatchTls {x : TlsUse.Image} {b : ByteArray} (c : TlsUse.Certificate x b)
    {r : Reference} (member : r ∈ x.job.calls) (bias : Nat) (mem : Nat → Nat) (stack : List Nat) :
    let j := x.job
    let v := bases x.layout.spots
    let k := j.jumps.idxOf r.sym
    let pc := rip (bias+nextPC x.layout.spots r)
      (number b (addr x.layout.spots ".text"+r.offset) 4)
    let target := mem (bias+slot v k)
    dispatch (atFile v (bytes b) k j.ibt) bias pc j.ibt mem stack =
      if target == bias+landing v k j.ibt then
        some (mem (bias+v.got+16),mem (bias+v.got+8)::k::stack)
      else some (target,stack) := by
  have named : r.sym ∈ x.job.jumps := List.mem_eraseDups.mpr (List.mem_map_of_mem member)
  have lt := List.idxOf_lt_length_iff.mpr named
  have row := List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩
  have layout := c.calls.1 (List.ne_nil_of_mem named)
  dsimp only
  rw [(TlsUse.pltTarget c member bias).1]
  exact (dispatch_exact layout c.calls.2.1 row bias mem stack).2

end LinkReference.Dynamic.Properties
