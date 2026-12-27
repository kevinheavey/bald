import DriverPrepareLoadedMir

/-!
Dispatch at the final raw scan of prepare_link_expanded, before the
cross_ref_indices rewrite. The premise is about the vector *here*, after
any earlier additions and LTO processing. The loaded arm exposes calls
and their continuations, so no callee success or output is postulated.
-/
namespace DriverPrepareLoaded

variable {H A B P : Type}

theorem objects (xs : List A) :
    scan (xs.map RawInput.Object) = some (0, false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons]
    exact ih

theorem production (n : Nat) (lto : Bool) :
    direct_raw_members n lto = true ↔ 8192 ≤ n ∧ lto = false := by
  simp [direct_raw_members, direct_raw_min_members]

theorem ordinary (f : Frame H) (xs : List A) :
    prepare_link_expanded (B := B) (P := P) f (xs.map RawInput.Object) =
      some (.materialize_partial f.par (.storage f.input_context) (xs.map RawInput.Object)
        f.ld_lld (decide (f.output_kind = .Relocatable)) fun response =>
          match response with
          | none => .residual
          | some (loaded, ir) =>
            .phase f.timer "parse" <|
            .prepare_loaded f.par (.storage f.input_context) (.cache_recorder f.input_context)
              f.output_transaction f.archive_options f.timer loaded f.lto f.excluded_lto_symbols
              f.layout_prepopulate (fun result => result.map fun p => { p with unclaimed_ir := ir })) := by
  have kind : is_relocatable f.output_kind = decide (f.output_kind = .Relocatable) := by
    cases f.output_kind <;> rfl
  unfold prepare_link_expanded
  rw [objects, kind]
  simp [direct_raw_members, direct_raw_min_members]
  congr 2
  funext response
  rcases response with _ | ⟨loaded, ir⟩
  · rfl
  dsimp only
  congr 2
  funext result
  cases result <;> rfl

/-- Inspect both continuations of the extracted dispatch, projecting away
the call arguments (retained in ordinary). -/
def atJoin (d : Option (Dispatch H A B P)) (materialized : Option (List B × Unclaimed))
    (prepared : Option (PreparedLink P)) : Option (PreparedLink P) :=
  match d with
  | some (.materialize_partial _ _ _ _ _ resume) =>
    match resume materialized with
    | .phase _ _ (.prepare_loaded _ _ _ _ _ _ _ _ _ _ finish) => finish prepared
    | _ => none
  | _ => none

theorem assignment (f : Frame H) (xs : List A) (materialized : Option (List B × Unclaimed))
    (prepared : Option (PreparedLink P)) :
    atJoin (prepare_link_expanded f (xs.map RawInput.Object)) materialized prepared =
      (materialized.bind fun pair => prepared.map fun p => { p with unclaimed_ir := pair.2 }) := by
  rw [ordinary]
  cases materialized <;> rfl

#print axioms objects
#print axioms production
#print axioms ordinary
#print axioms assignment

end DriverPrepareLoaded
