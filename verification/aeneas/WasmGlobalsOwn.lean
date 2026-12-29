import WasmExportList

/-! What the linker's own globals start with. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList
open bald_wasm_options (SyntheticGlobal)
namespace WasmGlobalsOwn
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Whether each global is mutable, and its value. The options ask for `asked`. -/
def start (i : globals.Initial) (asked : Bool) : SyntheticGlobal → Bool × Nat
  | .StackPointer => (true,i.stack_top.val)
  | .InitStackPointer => (false,i.stack_top.val)
  | .TlsBase => (asked,if i.late_tls_base then 0 else i.tls_base.val)
  | .InitTlsBase => (true,if i.tls_size.val = 0 ∨ i.pic = true then 0 else i.tls_base.val)
  | .TlsSize => (false,i.tls_size.val)
  | .TlsAlign => (false,match i.tls_alignment with | none => 0 | some log2 => 2^(log2.val%64))
  | .MemoryBase => (asked,0)
  | .TableBase => (asked,i.table_base.val)

theorem of_exact {i : globals.Initial} {g asked m v} (run : globals.Initial.of i g asked = ok (m,v)) : (m,v.val) = start i asked g := by
  unfold globals.Initial.of at run
  cases g <;> simp only [start] at run ⊢
  case TlsBase => split at run <;> rename_i h <;> cases same run <;> simp [h]
  case InitTlsBase =>
    split at run
    · rename_i h; cases same run; simp [h]
    · rename_i h
      have h : i.tls_size.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
      split at run <;> rename_i p <;> cases same run <;> simp [h,p]
  case TlsAlign =>
    obtain ⟨n,go,run⟩ := bind_ok.mp run
    cases same run
    cases h : i.tls_alignment with
    | none => rw [h] at go; cases same go; rfl
    | some k =>
      rw [h] at go
      have go : 1#u64 <<< k = ok v ∨ lift (Std.U64.wrapping_shl 1#u64 k) = ok v := by first | exact .inl go | exact .inr go
      have value : v.bv = (1#64) <<< (k.val%64) := by
        rcases go with go | go
        · change UScalar.shiftLeft_UScalar 1#u64 k = ok v at go
          simp only [UScalar.shiftLeft_UScalar,UScalar.shiftLeft] at go
          split at go
          · rename_i small
            cases same go
            have small : k.val < 64 := small
            simp [Nat.mod_eq_of_lt small]
          · simp at go
        · rw [← same go]
          rfl
      have : v.val = 2^(k.val%64) := by
        change v.bv.toNat = _
        rw [value,BitVec.toNat_shiftLeft]
        have : 2^(k.val%64) < 2^64 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
        simp only [Nat.shiftLeft_eq,BitVec.toNat_ofNat,Nat.one_mod_two_pow (n := 64) (by decide),Nat.one_mul,Nat.mod_eq_of_lt this]
      simp [this]
  all_goals cases same run; rfl

theorem slice_nil {T : Type} {i : core.slice.iter.Iter T} (h : i.slice.val.drop i.i = []) :
    ∃ j, core.slice.iter.IteratorSliceIter.next i = ok (none,j) := by
  have := core.iter.traits.iterator.Iterator.Yields.ofSlice i.slice i.i
  rw [h] at this
  cases this with
  | nil e => exact ⟨_,e⟩

theorem slice_cons {T : Type} {i : core.slice.iter.Iter T} {t ts} (h : i.slice.val.drop i.i = t :: ts) :
    ∃ j, core.slice.iter.IteratorSliceIter.next i = ok (some t,j) ∧ j.slice.val.drop j.i = ts := by
  have lt : i.i < i.slice.val.length := by
    have := congrArg List.length h
    simp at this
    omega
  rw [List.drop_eq_getElem_cons lt] at h
  cases h
  refine ⟨⟨i.slice,i.i+1⟩,?_,rfl⟩
  unfold core.slice.iter.IteratorSliceIter.next
  simp [lt]
  rfl

theorem own_exact {own : Slice (SyntheticGlobal × Bool)} {i : globals.Initial} {a : exports.Addresses}
    {gs gs' : alloc.vec.Vec Global} (run : bald_wasm_image_sections.globals.own own i a gs = ok (.Ok (),gs')) :
    ∃ new, gs'.val = gs.val ++ new ∧
      List.Forall₂ (fun o g => Holds a (start i o.2 o.1).2 (start i o.2 o.1).1 g) own.val new := by
  unfold bald_wasm_image_sections.globals.own at run
  obtain ⟨j,begin,run⟩ := bind_ok.mp run
  cases same begin
  unfold bald_wasm_image_sections.globals.own_loop at run
  refine walk (view := fun v : core.slice.iter.Iter (SyntheticGlobal × Bool) => v.slice.val.drop v.i)
    (fun own (b : alloc.vec.Vec Global) (x : core.result.Result Unit anyhow.Error × alloc.vec.Vec Global) =>
      x.1 = .Ok () → ∃ new, x.2.val = b.val ++ new ∧
        List.Forall₂ (fun o g => Holds a (start i o.2 o.1).2 (start i o.2 o.1).1 g) own new)
    ?_ ?_ _ _ _ _ rfl run rfl
  · intro j b x here go
    obtain ⟨_,next⟩ := slice_nil here
    unfold bald_wasm_image_sections.globals.own_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    cases same go
    exact ⟨_,rfl,fun _ => ⟨[],by simp,.nil⟩⟩
  · rintro j b x ⟨g,asked⟩ ts here go
    obtain ⟨_,next,left⟩ := slice_cons here
    unfold bald_wasm_image_sections.globals.own_loop.body at go
    simp only at go
    rw [next] at go
    obtain ⟨_,e,go⟩ := bind_ok.mp go
    cases same e
    obtain ⟨⟨m,v⟩,value,go⟩ := bind_ok.mp go
    have value := of_exact value
    obtain ⟨⟨r,w⟩,pushed,go⟩ := bind_ok.mp go
    cases r with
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
      exact ⟨n :: new,by rw [all,grown]; simp,.cons (by rw [← value]; exact holds) each⟩

#print axioms of_exact
#print axioms own_exact
end WasmGlobalsOwn
