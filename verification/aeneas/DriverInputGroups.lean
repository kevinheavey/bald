import DriverInputGroupsPlace
import DriverInputGroupsTarget

/-! Handoff for unmarked positional GNU objects. The translation of the
command must supply the actual borrowed input slice. The success type A
is the payload of One(Object, bytes); E preserves the original error.
The worker is deliberately parametric in the parser and the origin write.
See DriverInputGroupsOperands for the corresponding ULLBC operands.

The control cut uses after=None, no mode events, initial target=None,
no script memory and an empty earlier script-directory prefix. In this
cut input_target on One gives None, Err skips the update, and neither
arm observes memory. Registry::new sees matching lengths and no literal
or registration. The last cut precedes finish_debug and aggregation. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups
open Aeneas Aeneas.Std Result bald_input_rank DriverGnuDomain
open DirectInputOrder (Index)
open Scheduler
open Aeneas.Control (Returns)
open Control_bald_input (fn_groups)

variable {σ E A : Type} [Foreign σ] {disk : CoreLink.Files} {paths : List String} {strip : Bool}

def ordinary (a : bald_args_common.Input (σ := σ)) (p : String) : Prop :=
  (∃ h, a.kind = .File (.Borrowed (toStr p h))) ∧
  a.direct = true ∧ a.binary = false ∧ a.lazy = false ∧ a.script_applied = false ∧
  a.group = 0#u32

/-- Retain the rank read before place overwrites the slot with out.len().
The same i indexes both operands; no lookup by spelling. -/
def indexed (xs : InputsOf σ) (len : xs.val.length = paths.length)
    (rs : List Std.U32) (size : rs.length = paths.length)
    (call : Index paths → bald_args_common.Input (σ := σ) → Std.U32 → Except E A)
    (i : Index paths) : Except E A :=
  call i (xs.val[i.val]'(by rw [len]; exact i.isLt)) (rs[i.val]'(by rw [size]; exact i.isLt))

theorem handoff (raw : Domain disk (argv strip paths)) (xs : InputsOf σ)
    (args : List.Forall₂ ordinary xs.val paths)
    (call : Index paths → bald_args_common.Input (σ := σ) → Std.U32 → Except E A)
    {early : List (Index paths)} {writes n panic}
    (run : Run (jobs early) writes n panic) (join : Joined (jobs early).length n panic)
    (rhs : Nat → String → Except E A) :
    ∃ v, scan_ranks xs 0#u32 = ok v ∧ ∃ size : v.val.length = paths.length,
      let w := indexed xs args.length_eq v.val size call
      ∃ gs : List (Except E A),
        drain (fun i => some (w i)) writes = some (gs.map some) ∧
        gs.length = xs.val.length ∧
        (∀ i : Index paths, ∃ a r, xs.val[i.val]? = some a ∧ ordinary a (paths.get i) ∧
          v.val[i.val]? = some r ∧ r.val = 1024 * (i.val + 1) ∧ r.val ≤ 65536 ∧
          gs[i.val]? = some (call i a r)) ∧
        (∃ words, List.Forall₂ (fun g word => Returns fn_groups (row (isOne g)) word) gs words ∧
          ∀ ws, List.Forall₂ (fun g word => Returns fn_groups (row (isOne g)) word) gs ws →
            ws = words ∧ (gs.zip ws).zipIdx.map (fun ((g,word),i) => replay (rhs i) g word) = gs) ∧
        ∀ k, k ≤ gs.length → ∃ t,
          (v.val.take k).foldlM record (⟨0#u32,0#u32,none⟩,[]) =
            ok (t,List.replicate k (some 0#u32)) ∧ t.shift = 0#u32 ∧
            t.next.val ≤ 1024 * (k+1) := by
  obtain ⟨len,each⟩ := List.forall₂_iff_get.mp args
  have plain : ∀ a ∈ xs.val, a.group = 0#u32 := by
    intro a m
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem m
    exact (each i h (by omega)).2.2.2.2.2
  obtain ⟨v,scanCall,size,rankAt⟩ := ranks raw xs len plain
  let w := indexed xs len v.val size call
  let gs := (List.finRange paths.length).map w
  have count : gs.length = paths.length := by simp [gs]
  refine ⟨v,scanCall,size,gs,?_,count.trans len.symm,?_,preserved gs rhs,?_⟩
  · rw [drained _ (covered run join)]
    simp [gs,w,List.map_map,Function.comp_def]
  · intro i
    have h : i.val < xs.val.length := by omega
    obtain ⟨r,atR,eq,small⟩ := rankAt i
    refine ⟨_,r,List.getElem?_eq_getElem h,each i.val h i.isLt,atR,eq,small,?_⟩
    rw [List.getElem?_eq_getElem (show i.val < v.val.length by omega)] at atR
    rw [← Option.some.inj atR]
    rw [List.getElem?_eq_getElem (show i.val < gs.length by omega)]
    simp [gs,w,indexed]
  · intro k hk
    apply unshifted _ _ k (by omega)
    intro j hj
    obtain ⟨r,atR,eq,small⟩ := rankAt ⟨j,by omega⟩
    rw [List.getElem?_eq_getElem hj] at atR
    cases atR
    exact ⟨eq,small⟩

/-- The only additional parser obligation for the existing Front is
pointwise, including an Err projection of none. No successful open,
selection, binding or output is assumed. -/
theorem toRoot {T : LinkRoutes.Types} (front : Front T) (tail : LinkRoutes.Calls T)
    {x : Settings T} {args : List String} (cmd : front.command disk args = some (x,paths))
    (gs : List (Except E (Raw (Object T)))) (len : gs.length = paths.length)
    (localCall : ∀ i : Index paths, (gs[i.val]'(by omega)).toOption =
      worker front disk x paths i) :
    (calls front tail).openInputs disk args = (gs.mapM Except.toOption).map (x,·) := by
  have eq : gs.map Except.toOption = (List.finRange paths.length).map (worker front disk x paths) := by
    apply List.ext_getElem
    · simp [len]
    · intro i h h'
      rw [List.getElem_map,List.getElem_map,List.getElem_finRange]
      exact localCall ⟨i,by simp at h'; exact h'⟩
  rw [opened front tail cmd]
  unfold expand
  have collapse {B C : Type} (f : B → Option C) (ys : List B) :
      (ys.map f).mapM id = ys.mapM f := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [List.mapM_cons,ih]
  rw [← collapse (worker front disk x paths),← eq,collapse]

/-- The worker projection concerns one call at the corresponding
translated rank. The ordered batch equality follows from handoff. -/
theorem driver {T : LinkRoutes.Types} (front : Front T) (tail : LinkRoutes.Calls T)
    (raw : Domain disk (argv strip paths)) {x : Settings T}
    (cmd : front.command disk (argv strip paths) = some (x,paths))
    (xs : InputsOf σ) (args : List.Forall₂ ordinary xs.val paths)
    (call : Index paths → bald_args_common.Input (σ := σ) → Std.U32 →
      Except E (Raw (Object T)))
    (localCall : ∀ i a (r : Std.U32), ordinary a (paths.get i) → r.val = 1024 * (i.val+1) →
      (call i a r).toOption = worker front disk x paths i)
    (serial : Bool) (bytes : Index paths → Nat) {writes n panic}
    (run : Run (jobs (priority serial bytes)) writes n panic)
    (join : Joined (jobs (priority serial bytes)).length n panic)
    (rhs : Nat → String → Except E (Raw (Object T))) :
    writes.Nodup ∧ (∀ i : Index paths, i ∈ writes) ∧
    ∃ v, scan_ranks xs 0#u32 = ok v ∧ ∃ size : v.val.length = paths.length,
      ∃ gs : List (Except E (Raw (Object T))),
        drain (fun i => some (indexed xs args.length_eq v.val size call i)) writes =
          some (gs.map some) ∧
        ∃ words, List.Forall₂ (fun g word => Returns fn_groups (row (isOne g)) word) gs words ∧
          (∀ k, (words.take k).foldlM update none = some none) ∧
          (calls front tail).openInputs disk (argv strip paths) =
            (((gs.zip words).zipIdx.map (fun ((g,word),i) => replay (rhs i) g word)).mapM
              Except.toOption).map (x,·) := by
  obtain ⟨v,rank,size,gs,slots,len,byIndex,⟨words,normal,same⟩,_⟩ :=
    handoff raw xs args call run join rhs
  refine ⟨once serial bytes run join,covered run join,v,rank,size,gs,slots,words,normal,throughout normal,?_⟩
  rw [(same words normal).2]
  apply toRoot front tail cmd gs (len.trans args.length_eq)
  intro i
  obtain ⟨a,r,_,plain,_,eq,_,got⟩ := byIndex i
  rw [List.getElem?_eq_getElem (show i.val < gs.length by rw [len,args.length_eq]; exact i.isLt)] at got
  rw [Option.some.inj got]
  exact localCall i a r plain eq

/-- The slice premise is constructible for every raw invocation. This
does not assert that the command parser produced it. -/
theorem representable (raw : Domain disk (argv strip paths)) :
    ∃ xs : InputsOf σ, List.Forall₂ ordinary xs.val paths := by
  obtain ⟨_,few,direct⟩ := limit raw
  have build : ∀ ps : List String, (∀ p ∈ ps, Direct disk p) →
      ∃ as_ : List (bald_args_common.Input (σ := σ)), List.Forall₂ ordinary as_ ps := by
    intro ps
    induction ps with
    | nil => exact fun _ => ⟨[],.nil⟩
    | cons p ps ih =>
      intro h
      obtain ⟨as_,more⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
      have pathOK := (h p (by simp)).1
      have room : p.toByteArray.size ≤ Std.U32.max := by
        simp only [DriverGnuDomain.path,Bool.and_eq_true,decide_eq_true_eq] at pathOK
        rw [String.size_toByteArray,U32.max_eq]
        omega
      exact ⟨⟨.File (.Borrowed (toStr p room)),true,false,false,false,false,false,false,false,
        true,0#u32⟩ :: as_,.cons ⟨⟨room,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩ more⟩
  obtain ⟨ys,h⟩ := build paths direct
  refine ⟨Slice.from ys (by rw [h.length_eq]; scalar_tac),?_⟩
  rw [Slice.from_val]
  exact h

#print axioms handoff
#print axioms toRoot
#print axioms driver
#print axioms representable
end LinkReference.Equivalence.DriverProductionRoot.Groups
