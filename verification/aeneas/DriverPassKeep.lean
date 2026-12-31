import DriverPassKeepComdat
import BindLeaves

/-! Publish the translated mask results to the symbol walk. Neither the
per-section drop test nor the list of omitted definitions is an input. -/
namespace DriverPassKeep
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_resolve_comdat (LostGroup Cursors maskResult)
open alloc.vec (Vec)
open BindLeaves (omitted)
variable {σ ρ : Type} [bald_resolve_comdat.Foreign σ] [Foreign ρ]
  {files : Slice (bald_resolve_comdat.bald_input_types.ObjectFile (σ := σ))}
  {inputs : Inputs (σ := ρ)} {rows : Slice (Vec LostGroup)}

/-- Direct order, with the same section counts in the two translations. The
mask field is the first projection of file_mask's successful per-file
result, for a fresh search or the position after the preceding file.
This transfer excludes intervening legacy linkonce changes. -/
structure Published (files : Slice (bald_resolve_comdat.bald_input_types.ObjectFile (σ := σ)))
    (rows : Slice (Vec LostGroup)) (inputs : Inputs (σ := ρ)) : Prop where
  count : inputs.files.val.length = files.val.length
  size : inputs.discarded.val.length = files.val.length
  calls : ∀ (a : Nat) f v mask, files.val[a]? = some f → inputs.files.val[a]? = some v →
    inputs.discarded.val[a]? = some mask →
    f.sections.val.length = v.sections.val.length ∧ ∃ bytes starts restart,
      Cursors rows (⟨BitVec.ofNat 32 a⟩ : Std.U32).val starts 0 restart ∧
      maskResult rows ⟨BitVec.ofNat 32 a⟩ f.comdat_groups (Slice.len f.sections) starts restart = ok (some (mask,bytes))

/-- The all-None vector constructed by dedup_comdats on the ungrouped branch. -/
def fast (input : Inputs (σ := ρ)) : Inputs (σ := ρ) :=
  { input with discarded := Slice.from (List.replicate input.files.val.length none) (by rw [List.length_replicate]; exact input.files.property) }

theorem Ungrouped.fastPath (h : Ungrouped files) (count : inputs.files.val.length = files.val.length)
    (same : ∀ (a : Nat) f v, files.val[a]? = some f → inputs.files.val[a]? = some v →
      f.sections.val.length = v.sections.val.length) : Published files initial (fast inputs) := by
  refine ⟨count,by simp [fast,count],?_⟩
  intro a f v mask atF atV atM
  have mem := List.mem_of_getElem? atM
  simp only [fast,Slice.from_val] at mem
  have eq : mask = none := (List.mem_replicate.mp mem).2
  subst mask
  let starts := Slice.from (List.replicate 16 0#usize) (by simp; scalar_tac)
  have ready : Cursors initial (⟨BitVec.ofNat 32 a⟩ : Std.U32).val starts 0 true := by
    simp [Cursors,initial,starts]
  exact ⟨same a f v atF atV,_,starts,true,ready,h.fill h.collect _ _ _ _ _ ready⟩

theorem Ungrouped.noMask (h : Ungrouped files) (runs : Collected files rows)
    (pub : Published files rows inputs) (a : Nat) : maskOf inputs a = none := by
  unfold maskOf
  cases m : inputs.discarded.val[a]? with
  | none => rfl
  | some mask =>
    have lt := (List.getElem?_eq_some_iff.mp m).1
    rw [pub.size] at lt
    obtain ⟨bytes,starts,restart,ready,ran⟩ := (pub.calls a _ _ mask (List.getElem?_eq_getElem lt)
      (List.getElem?_eq_getElem (pub.count.symm ▸ lt)) m).2
    rw [h.fill runs _ _ _ _ _ ready] at ran
    have eq : mask = none := by simp at ran; exact ran.1.symm
    rw [eq]

/-- Stage 81 records the bit read from the walk input. -/
def binding {τ : Type} [bald_output_apply_types.Foreign τ] (b : BaldStage.Binding τ)
    (inputs : Inputs (σ := ρ)) : BaldStage.Binding τ :=
  { b with dropped := fun a k => (maskOf inputs a).any (·.val.getD k false) }

theorem Ungrouped.noDrops (h : Ungrouped files) (runs : Collected files rows)
    (pub : Published files rows inputs) {τ : Type} [bald_output_apply_types.Foreign τ]
    (b : BaldStage.Binding τ) : ∀ a k, (binding b inputs).dropped a k = false := by
  intro a k
  simp [binding,h.noMask runs pub]

/-- Test the physical headers. Even a conservative positive feature summary
is allowed on these files. -/
def Clear (inputs : Inputs (σ := ρ)) : Prop :=
  ∀ v ∈ inputs.files.val, ∀ s ∈ v.sections.val, s.sh_flags.val.testBit 31 = false

theorem Clear.omissions (clear : Clear inputs) (on : Contents) :
    omitted (exclusions inputs on) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  rintro ⟨a,bits⟩ mem
  have at_ := List.mk_mem_indexed_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  simp only [exclusions,List.length_map,List.indexed_length] at lt
  have file := List.getElem?_eq_getElem lt
  obtain rfl := Option.some.inj (at_.symm.trans (file_bits file))
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro id found
  obtain ⟨⟨k,bit⟩,here,eq⟩ := List.mem_filterMap.mp found
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? (List.mk_mem_indexed_iff_getElem?.mp here))
  simp [clear _ (List.getElem_mem lt) s m] at eq

theorem Ungrouped.visit (h : Ungrouped files) (runs : Collected files rows)
    (pub : Published files rows inputs) (clear : Clear inputs) (on : Contents)
    {a : Nat} {v} (file : inputs.files.val[a]? = some v) (j : Nat) :
    (look v (maskOf inputs a) (on.leaves a) a j).gone = false := by
  change lost v _ _ j = false
  rw [lost,h.noMask runs pub]
  cases home : sectionOf v j with
  | none => rfl
  | some k =>
    cases e : v.sections.val[k]? with
    | none => simp [e]
    | some s => simp [e,clear v (List.mem_of_getElem? file) s (List.mem_of_getElem? e)]

/-- Every visit to a defined symbol contributes to the winner walk.
Undefined uses still have live = false. -/
theorem Ungrouped.liveRows (h : Ungrouped files) (runs : Collected files rows)
    (pub : Published files rows inputs) (clear : Clear inputs) (on : Contents)
    (done : List Place) (nm : Nat) (o : Visit ρ) (mem : o ∈ symbolsOf inputs on done nm) :
    o.live = (o.sym.st_shndx.val != 0) := by
  obtain ⟨p,_,at_⟩ := List.mem_filterMap.mp mem
  unfold row at at_
  cases file : inputs.files.val[p.1]? with
  | none => simp [file] at at_
  | some v =>
    let j := (on.at_ p.1 p.2).symbol.val
    have kept : lost v (maskOf inputs p.1) (on.leaves p.1) j = false := h.visit runs pub clear on file j
    cases sym : v.symbols.val[(on.at_ p.1 p.2).symbol.val]? with
    | none => simp [file,sym] at at_
    | some x =>
      simp [file,sym] at at_
      subst o
      simp [Visit.live,kept,j]

/-- A successful GNU resolve_symbol on the first ordinary definition
actually installs this file and symbol, even for a weak definition. -/
theorem Ungrouped.firstDefinition (h : Ungrouped files) (runs : Collected files rows)
    (pub : Published files rows inputs) (clear : Clear inputs) (on : Contents)
    (gnu : inputs.policy.lld_duplicates = false)
    {fi j : Std.Usize} {v x} (file : inputs.files.val[fi.val]? = some v)
    (sym : v.symbols.val[j.val]? = some x) (defined : x.st_shndx.val ≠ 0)
    (regular : x.st_shndx.val ≠ 0xfff2) (small : j.val < 2^32)
    {g : bald_resolve_types.Global (σ := ρ)} (fresh : Holds g start)
    {wrapped id_ sections notes out}
    (ran : resolve_symbol inputs.files inputs.policy (fi,v) j (maskOf inputs fi.val)
      (on.leaves fi.val) wrapped g id_ sections notes = ok out) :
    ∃ src, out.2.1.def = .Section src ∧ (show Std.U32 from src.file).val = fi.val ∧
      (show Std.U32 from src.sym).val = j.val ∧ out.1.isSome = false := by
  have low := (List.getElem?_eq_some_iff.mp file).1
  rw [pub.count] at low
  have few := h.few
  rw [U32.max_eq] at few
  have unique : g.unique = 0#u8 := by
    rcases fresh.2 with r | r
    · exact r.2
    · cases r.1
  obtain ⟨y,next,hit,at_,⟨held,_⟩,step,collision⟩ :=
    step_exact _ _ _ _ _ _ _ _ _ fresh (by simp [Valid,start]) _
      (by intros; simp [Alone,gnu,unique]) ⟨by omega,small⟩ _ _ _ _ ran
  obtain rfl := Option.some.inj (at_.symm.trans sym)
  have kept : lost v (maskOf inputs fi.val) (on.leaves fi.val) j.val = false :=
    h.visit runs pub clear on file j.val
  rw [kept] at step
  cases step with
  | keep why => simp [defined] at why
  | tentative common _ _ => exact absurd common regular
  | definition _ _ _ srcFile srcSym _ => exact ⟨_,held.1,srcFile,srcSym,collision⟩

/-- With GC off, use the complement of the published mask at the resolution
boundary. This says nothing about later edits or folding. -/
theorem Ungrouped.noGC (h : Ungrouped files) (runs : Collected files rows)
    (pub : Published files rows inputs) {τ : Type} [bald_output_apply_types.Foreign τ]
    (b : BaldStage.Binding τ) (d : BaldStage.Demand) (gc : d.request.gc = false)
    (us : List (BaldStage.Parsed τ)) (opt : LinkObjects.LinkOptions) (m : BaldStage.Match)
    (i : LinkResolve.Input) (ps : List LinkObjects.Part) :
    BaldStage.Live d us opt m (fun a k => !(binding b inputs).dropped a k) i ps := by
  constructor
  · intro _ _ _ _ _ _ a k _ _
    rw [h.noDrops runs pub b a k]
    rfl
  · intro enabled
    rw [gc] at enabled
    cases enabled

variable {i : LinkResolve.Input} {ps : List LinkObjects.Part}

/-- Shape of selected objects, including the separate legacy keys. -/
def Simple (i : LinkResolve.Input) : Prop :=
  ∀ o ∈ LinkResolve.select i, o.groups = [] ∧ o.linkonce.entries = []

theorem Simple.noGroups (simple : Simple i) : LinkResolve.discarded i = [] := by
  have nil : LinkResolve.competing (LinkResolve.select i) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro o m
    simp [(simple o m).1,(simple o m).2]
  rw [LinkResolve.discarded,nil,LinkResolve.losers]

/-- Both mask fields of OneObject in direct numbering, even for reserved indices. -/
theorem Ungrouped.masks (h : Ungrouped files) (runs : Collected files rows)
    (pub : Published files rows inputs) (clear : Clear inputs) (simple : Simple i) (on : Contents)
    {a : Nat} {v} (file : inputs.files.val[a]? = some v) :
    (∀ k < 2^32, ((on.leaves a && (v.sections.val[k]?).any fun s => s.sh_flags.val.testBit 31) ||
      (maskOf inputs a).any (·.val.getD k false)) = ([] : List Nat).contains (k + LinkIndex.stride * a)) ∧
    ∀ k, 2^32 ≤ k → k < LinkIndex.stride → ([] : List Nat).contains (k + LinkIndex.stride * a) = false := by
  have both := walk_mask (on := on) (i := i) file
    (by simp [simple.noGroups,h.noMask runs pub]) (by simp [simple.noGroups])
  simpa only [simple.noGroups,clear.omissions on,List.nil_append] using both

/-- No omitted definition, including local and COMMON rows. The reference
must have ordinary homes and no orphan link-order sections. -/
theorem Clear.definitions (clear : Clear inputs) {on : Contents} {reg opt mode xs}
    (headers : DirectHeaders inputs on reg) (static : LinkReference.Targets.Static mode)
    (decoded : LinkObjects.decodeWith reg [] opt mode = .ok (i,ps,xs)) (plain : opt.definitions = [])
    (simple : Simple i) (owners : ∀ p ∈ ps, ∀ id, p.block.linkOrder = some id → ∃ q ∈ ps, q.block.id = id) :
    Leaves i ps [] ∧ ∀ d ∈ (LinkResolve.select i).flatMap LinkResolve.Object.defs, ¬BaldStage.Unplaced i ps d := by
  have order : BindLeaves.Owners i ps := fun p m id link =>
    ⟨by simp [simple.noGroups],owners p m id link⟩
  have leaves := headers.leaves static decoded plain order
  rw [clear.omissions] at leaves
  refine ⟨leaves,fun d mem absent => ?_⟩
  have kept : d ∈ LinkResolve.unmasked i := by simp [LinkResolve.unmasked,simple.noGroups,mem]
  cases (leaves.exact_ d kept).mpr absent

#print axioms Ungrouped.fastPath
#print axioms Ungrouped.noMask
#print axioms Ungrouped.noDrops
#print axioms Clear.omissions
#print axioms Ungrouped.visit
#print axioms Ungrouped.liveRows
#print axioms Ungrouped.firstDefinition
#print axioms Ungrouped.noGC
#print axioms Simple.noGroups
#print axioms Ungrouped.masks
#print axioms Clear.definitions
end DriverPassKeep
