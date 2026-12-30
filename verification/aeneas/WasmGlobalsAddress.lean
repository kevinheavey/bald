import WasmExportList

/-! The globals that hold addresses for position-independent code. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList
namespace WasmGlobalsAddress
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the global for symbol `r` starts with, and whether it changes later. -/
def Address (p : bald_wasm_patch.Patcher) (a : exports.Addresses) (r : Ref) (g : Global) : Prop :=
  ∃ value mutable, globals.address r p = ok (.Ok (value,mutable)) ∧ Holds a value.val mutable g

/-- The global at each place holds the address of the symbol at that place. -/
theorem addresses_exact {symbols : Slice Ref} {a p} {gs gs' : alloc.vec.Vec Global}
    (run : bald_wasm_image_sections.globals.addresses symbols a p gs = ok (.Ok (),gs')) :
    ∃ new, gs'.val = gs.val ++ new ∧ List.Forall₂ (Address p a) symbols.val new := by
  unfold bald_wasm_image_sections.globals.addresses at run
  obtain ⟨j,begin,run⟩ := bind_ok.mp run
  cases same begin
  unfold bald_wasm_image_sections.globals.addresses_loop at run
  refine walk (view := fun v : core.slice.iter.Iter Ref => v.slice.val.drop v.i)
    (fun rs (b : alloc.vec.Vec Global) (x : core.result.Result Unit anyhow.Error × alloc.vec.Vec Global) =>
      x.1 = .Ok () → ∃ new, x.2.val = b.val ++ new ∧ List.Forall₂ (Address p a) rs new)
    ?_ ?_ _ _ _ _ rfl run rfl
  · intro j b x here go
    obtain ⟨_,next⟩ := slice_nil here
    unfold bald_wasm_image_sections.globals.addresses_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    cases same go
    exact ⟨_,rfl,fun _ => ⟨[],by simp,.nil⟩⟩
  · intro j b x r ts here go
    obtain ⟨_,next,left⟩ := slice_cons here
    unfold bald_wasm_image_sections.globals.addresses_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    obtain ⟨r1,found_,go⟩ := bind_ok.mp go
    cases r1 with
    | Err =>
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      obtain ⟨_,rfl⟩ := refused e
      cases same go
      exact .inl ⟨_,rfl,by simp⟩
    | Ok v =>
      obtain ⟨value,mutable⟩ := v
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      obtain ⟨⟨r2,w⟩,pushed,go⟩ := bind_ok.mp go
      cases r2 with
      | Err =>
        obtain ⟨_,e,go⟩ := bind_ok.mp go
        cases same e
        obtain ⟨_,e,go⟩ := bind_ok.mp go
        obtain ⟨_,rfl⟩ := refused e
        cases same go
        exact .inl ⟨_,rfl,by simp⟩
      | Ok =>
        obtain ⟨_,e,go⟩ := bind_ok.mp go
        cases same e
        cases same go
        obtain ⟨n,grown,holds⟩ := push_exact pushed
        refine .inr ⟨_,_,rfl,left,fun x rest ok_ => ?_⟩
        obtain ⟨new,all,each⟩ := rest ok_
        exact ⟨n :: new,by rw [all,grown]; simp,.cons ⟨value,mutable,found_,holds⟩ each⟩

#print axioms addresses_exact
end WasmGlobalsAddress
