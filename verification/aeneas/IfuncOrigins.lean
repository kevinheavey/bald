import LayoutIfuncAliases
import AllPaths
import ParseLoops
/-! The place of a resolver: aliases of the linker lead to the input symbol that defines it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases
namespace IfuncOrigins
open AllPaths
open bald_input_types (GlobalId InputSymbolId)
variable {σ : Type} [Foreign σ]

/-- The input symbol that a name stands for: the one that defines it, or that of the name it is an alias of. -/
inductive Leads (r : bald_resolve_types.Resolution) : GlobalId → InputSymbolId → Prop
  | defined {id g o} : r.globals.val[id.val]? = some g → g.def = .Section o → Leads r id o
  | step {id g s t o} : r.globals.val[id.val]? = some g → (∀ o, g.def ≠ .Section o) →
      bald_resolve_types.Resolution.script_symbol r id = ok (some s) → s.alias = some t → Leads r t o → Leads r id o

/-- A name stands for one input symbol at most. -/
theorem Leads.one {r : bald_resolve_types.Resolution} {id a b} (x : Leads r id a) (y : Leads r id b) : a = b := by
  induction x with
  | defined at_ is => cases y with
    | defined at' is' => rw [at_] at at'; cases at'; rw [is] at is'; cases is'; rfl
    | step at' no => rw [at_] at at'; cases at'; exact (no _ is).elim
  | step at_ no script goal _ ih => cases y with
    | defined at' is' => rw [at_] at at'; cases at'; exact (no _ is').elim
    | step at' no' script' goal' rest =>
      rw [script] at script'; cases ParseRun.same script'
      rw [goal] at goal'; cases goal'
      exact ih rest

private theorem index_ok {α : Type} {l : Slice α} {i : Std.Usize} {x} (h : Slice.index_usize l i = ok x) : l.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i eq
    cases ParseRun.same h
    simpa using eq

private theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

/-- `definition` finds the defining symbol, or the name that this one is an alias of. -/
theorem definition_ok (r : bald_resolve_types.Resolution) (id : GlobalId) : Every (lld.definition r id) fun
    | .Ok o => Leads r id o
    | .Err (some t) => ∀ o, Leads r t o → Leads r id o
    | .Err none => True := by
  unfold lld.definition
  refine Every.step fun i index => Every.step fun g at_ => Every.step fun o sec => ?_
  have at_ : r.globals.val[id.val]? = some g := by
    cases ParseRun.same index
    exact wide id ▸ index_ok at_
  cases o with
  | some o =>
    refine Every.value (.defined at_ ?_)
    unfold bald_resolve_types.Definition.section at sec
    split at sec <;> cases ParseRun.same sec
    assumption
  | none =>
    refine Every.step fun s script => Every.step fun t goal => Every.value ?_
    cases t with
    | none => trivial
    | some t =>
      cases s with
      | none => cases ParseRun.same goal
      | some s =>
        refine fun o rest => .step at_ (fun o is => ?_) script (Option.some.inj (ParseRun.same goal ▸ rfl)) rest
        rw [is] at sec
        cases ParseRun.same sec

/-- How many numbers a closed range has left. -/
private def left (r : core.ops.range.RangeInclusive Std.Usize) : Nat := if r.exhausted then 0 else r.end.val + 1 - r.start.val

private theorem next_less {it it' : core.ops.range.RangeInclusive Std.Usize} {x}
    (h : core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize it = ok (some x,it')) : left it' < left it := by
  obtain ⟨a,b,e⟩ := it
  unfold core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.ops.range.RangeInclusive.is_empty at h
  have le_ : core.iter.range.StepUsize.partialOrdInst.le a b = ok (decide (a.val ≤ b.val)) := rfl
  have lt_ : core.iter.range.StepUsize.partialOrdInst.lt a b = ok (decide (a.val < b.val)) := rfl
  have clone_ : core.iter.range.StepUsize.cloneInst.clone a = ok a := rfl
  simp only [le_,lt_,clone_,pure] at h
  cases e with
  | true => simp at h
  | false =>
    by_cases le : a.val ≤ b.val
    · by_cases lt : a.val < b.val
      · have room : a.val + 1 ≤ UScalar.max .Usize := by scalar_tac
        have next : core.iter.range.StepUsize.forward_checked a 1#usize = ok (some (UScalar.ofNatCore (a.val + 1) (by scalar_tac))) := by
          show core.iter.range.UScalarStep.forward_checked a 1#usize = _
          unfold core.iter.range.UScalarStep.forward_checked
          exact dite_eq_left room
        simp [le,lt] at h
        obtain ⟨n,forward,h⟩ := ParseRun.bind_ok.1 h
        cases ParseRun.same (next.symm.trans forward)
        cases ParseRun.same h
        simp [left]
        omega
      · simp [le,lt] at h
        rw [← h.2]
        simp [left]
        omega
    · simp [le] at h

/-- `origin` returns the input symbol that the name stands for. -/
theorem origin_ok (r : bald_resolve_types.Resolution) (id : GlobalId) : Every (lld.origin r id) fun o => ∀ s, o = some s → Leads r id s := by
  unfold lld.origin
  refine Every.step fun iter _ => ?_
  unfold lld.origin_loop
  refine fun z run => ParseRun.loop_ok (fun x => ∀ o, Leads r x.2 o → Leads r id o) (fun x => left x.1) (fun o => ∀ s, o = some s → Leads r id s) ?_ ?_ (iter,id) z (fun _ x => x) run
  · intro x y own run
    unfold lld.origin_loop.body at run
    obtain ⟨⟨o,after⟩,next,run⟩ := ParseRun.bind_ok.1 run
    cases o with
    | none => cases ParseRun.same run
    | some n =>
      obtain ⟨d,def_,run⟩ := ParseRun.bind_ok.1 run
      have good := definition_ok r x.2 d def_
      cases d with
      | Ok o => cases ParseRun.same run
      | Err t => cases t with
        | none => cases ParseRun.same run
        | some t =>
          cases ParseRun.same run
          exact ⟨fun o rest => own o (good o rest),next_less next⟩
  · intro x z own run
    unfold lld.origin_loop.body at run
    obtain ⟨⟨o,after⟩,next,run⟩ := ParseRun.bind_ok.1 run
    cases o with
    | none => cases ParseRun.same run; simp
    | some n =>
      obtain ⟨d,def_,run⟩ := ParseRun.bind_ok.1 run
      have good := definition_ok r x.2 d def_
      cases d with
      | Ok o =>
        cases ParseRun.same run
        intro s e
        cases e
        exact own _ good
      | Err t => cases t with
        | none => cases ParseRun.same run; simp
        | some t => cases ParseRun.same run

/-- The place of a resolver is the file, section and value of the input symbol that the name stands for. -/
theorem place_ok (files : Slice bald_input_types.ObjectFile) (r : bald_resolve_types.Resolution) (k : bald_got_key.GotTarget) :
    Every (resolver_place files r k) fun p => ∀ f sec v, p = some (f,sec,v) → ∃ id s file sym, k = .Global id ∧ Leads r id s ∧ f = s.file ∧
      files.val[s.file.val]? = some file ∧ file.symbols.val[s.sym.val]? = some sym ∧ v = sym.st_value ∧
      ∀ i : Std.Usize, i.val = s.sym.val → bald_input_types.ObjectFile.sym_real_section file i = ok sec := by
  unfold resolver_place
  cases k with
  | Local a b => exact Every.value (by simp)
  | Global id =>
    refine Every.step fun o at_ => ?_
    have good := origin_ok r id o at_
    cases o with
    | none => exact Every.known rfl (Every.value (by simp))
    | some s =>
      refine Every.known rfl ?_
      refine Every.step fun i file_ => Every.step fun file at_ => Every.step fun j sym_ => Every.step fun sec real => Every.step fun sym get => Every.value ?_
      cases ParseRun.same file_
      cases ParseRun.same sym_
      rintro f sec' v e
      cases e
      exact ⟨id,s,file,sym,rfl,good s rfl,rfl,wide s.file ▸ index_ok at_,wide s.sym ▸ index_ok get,rfl,fun i same => by rw [← real]; congr 1; exact UScalar.eq_of_val_eq (same.trans (wide s.sym).symm)⟩

#print axioms definition_ok
#print axioms place_ok
end IfuncOrigins
