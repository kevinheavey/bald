import WasmExportList

/-! The globals that hold addresses for position-independent code. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList
namespace WasmGlobalsAddress
variable {σ : Type} [Foreign σ] [Calls σ]

/-- One row for each global. Undefined references to one symbol share it, and come one after another. -/
def firsts : Option Std.U32 → List (Std.U32 × Ref) → List (Std.U32 × Ref)
  | _,[] => []
  | last,row :: rest => if last = some row.1 then firsts last rest else row :: firsts (some row.1) rest

/-- What the global for symbol `r` starts with, and whether it changes later. -/
def Address (p : bald_wasm_patch.Patcher) (a : exports.Addresses) (row : Std.U32 × Ref) (g : Global) : Prop :=
  ∃ value mutable, globals.address row.2 p = ok (.Ok (value,mutable)) ∧ Holds a value.val mutable g

theorem next_nil {T : Type} {i : alloc.vec.into_iter.IntoIter T} (h : i.val = []) : ∃ j, alloc.vec.into_iter.IteratorIntoIter.next i = ok (none,j) := by
  have := core.iter.traits.iterator.Iterator.Yields.ofVec i
  rw [h] at this
  cases this with
  | nil e => exact ⟨_,e⟩

theorem next_cons {T : Type} {i : alloc.vec.into_iter.IntoIter T} {t ts} (h : i.val = t :: ts) :
    ∃ j, alloc.vec.into_iter.IteratorIntoIter.next i = ok (some t,j) ∧ j.val = ts := by
  have := core.iter.traits.iterator.Iterator.Yields.ofVec i
  rw [h] at this
  cases this with
  | @cons _ j _ _ step rest =>
    refine ⟨j,step,?_⟩
    change alloc.vec.into_iter.IteratorIntoIter.next i = _ at step
    unfold alloc.vec.into_iter.IteratorIntoIter.next at step
    split at step
    · cases same step
    · cases same step
      simp_all

theorem addresses_exact {a p} {gs gs' : alloc.vec.Vec Global} (run : bald_wasm_image_sections.globals.addresses a p gs = ok (.Ok (),gs')) :
    ∃ rows new, globals.address_rows p = ok rows ∧ gs'.val = gs.val ++ new ∧ List.Forall₂ (Address p a) (firsts none rows.val) new := by
  unfold bald_wasm_image_sections.globals.addresses at run
  obtain ⟨rows,hrows,run⟩ := bind_ok.mp run
  obtain ⟨j,begin,run⟩ := bind_ok.mp run
  cases same begin
  unfold bald_wasm_image_sections.globals.addresses_loop at run
  suffices h : ∃ new, gs'.val = gs.val ++ new ∧ List.Forall₂ (Address p a) (firsts none rows.val) new from
    let ⟨new,x,y⟩ := h; ⟨rows,new,hrows,x,y⟩
  refine walk (view := fun v : alloc.vec.into_iter.IntoIter (Std.U32 × Ref) => v.val)
    (fun rows (b : alloc.vec.Vec Global × Option Std.U32) (x : core.result.Result Unit anyhow.Error × alloc.vec.Vec Global) =>
      x.1 = .Ok () → ∃ new, x.2.val = b.1.val ++ new ∧ List.Forall₂ (Address p a) (firsts b.2 rows) new)
    ?_ ?_ _ _ _ _ rfl run rfl
  · rintro j ⟨b,last⟩ x here go
    obtain ⟨_,next⟩ := next_nil here
    unfold bald_wasm_image_sections.globals.addresses_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    cases same go
    exact ⟨_,rfl,fun _ => ⟨[],by simp,.nil⟩⟩
  · rintro j ⟨b,last⟩ x ⟨index,r⟩ ts here go
    obtain ⟨_,next,left⟩ := next_cons here
    unfold bald_wasm_image_sections.globals.addresses_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    obtain ⟨again,compared,go⟩ := bind_ok.mp go
    have compared : again = decide (last = some index) := by
      cases last with
      | none => cases same compared; rfl
      | some k => cases same compared; simp
    split at go
    · rename_i yes
      cases same go
      refine .inr ⟨_,_,rfl,left,fun x rest ok_ => ?_⟩
      have := rest ok_
      simpa [firsts,show last = some index by simpa [compared] using yes] using this
    · rename_i no
      have no : last ≠ some index := by simpa [compared] using no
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
          refine ⟨n :: new,by rw [all,grown]; simp,?_⟩
          simp only [firsts,no,ite_false]
          exact .cons ⟨value,mutable,found_,holds⟩ each

#print axioms addresses_exact
end WasmGlobalsAddress
