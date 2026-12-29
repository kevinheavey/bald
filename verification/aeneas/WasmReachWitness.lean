import WasmReachBegin
import WasmReachCases

/-! The theorems about the ordered walk on the small links of `WasmReachCases`. All that they assume holds there. That the functions return is
observed: the checker runs them. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach.Example
open WasmReachCases

private theorem vec_val {α : Type} (l : List α) (h) : (vec l h).val = l := Slice.from_val l h

private theorem nothing {q : Ref} : ¬held (marks 0#u64 0#u64).symbols q ∧ ¬held (marks 0#u64 0#u64).code q ∧ ¬held (marks 0#u64 0#u64).data q := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rintro ⟨n, w, _, hw, on⟩
    have : w = 0#u64 := by
      have := List.mem_of_getElem? hw
      simpa [marks, bits, vec_val] using this
    rw [this] at on
    exact absurd (show (0#64).getLsbD (n%64) = true from on) (by simp)

/-- The relocations of `main`. -/
private def names : List WasmReach.Reloc := [⟨0#u8, 0#usize, 1#u32, 0#i64⟩, ⟨6#u8, 0#usize, 3#u32, 0#i64⟩, ⟨9#u8, 0#usize, 3#u32, 0#i64⟩,
  ⟨5#u8, 0#usize, 2#u32, 0#i64⟩, ⟨10#u8, 0#usize, 4#u32, 0#i64⟩]

/-- The call from `main` marks the function in the member, and with it the member's constructor. -/
theorem walked {q' : Queue} {m' : Marks} {a b : reach.Members} (before : reach.members (marks 0#u64 0#u64) objects pending = ok a)
    (run : reach.reach resolve kept queue (marks 0#u64 0#u64) a objects () () = ok (.Ok (), q', m', b)) :
    held m'.symbols (1#usize, 0#usize) ∧ held m'.symbols (1#usize, 1#usize) := by
  have inv : Inv objects.val target queue.val (marks 0#u64 0#u64) := by
    refine ⟨⟨?_, ?_, ?_⟩, fun r _ _ h => (nothing.1 h).elim, fun r _ _ h => (nothing.2.1 h).elim, fun r _ _ h => (nothing.2.2 h).elim⟩ <;>
    · refine ⟨?_, ?_⟩ <;> simp [vec_val, Rows.Good, Rows.Fits]
  have numbered : ∀ o ∈ objects.val, Numbered o := by
    intro o mem s _ _
    simp only [objects, slice, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩⟩
  obtain ⟨closed, _, queued, rooted, members, _⟩ := walk_exact (find := fun _ => none) numbered
    (fun r r' h => (ok_inj h).symm) (fun _ r h => (ok_inj h).symm) inv before run
  have done : ∀ {r}, Covered target [] m' r → held m'.symbols (target r) := fun h => h.resolve_left (by simp)
  have entry : held m'.symbols (0#usize, 0#usize) := queued (0#usize, 0#usize) (by simp [queue, vec_val])
  -- The function of `main`, and what it names.
  obtain ⟨c, hc, code⟩ : ∃ c : Std.Usize, 0+c.val = 0 ∧ held m'.code (0#usize, c) :=
    (closed.defined (0#usize, 0#usize) main { symbol with kind := 0#u8 } entry rfl rfl (by simp [Undefined, symbol])).resolve_left
      (by simp [Loose, symbol])
  have : c = 0#usize := UScalar.eq_of_val_eq (by simpa using hc)
  subst this
  have callee : held m'.symbols (1#usize, 0#usize) := by
    refine done (r := (0#usize, 1#usize)) (closed.code (0#usize, 0#usize) main _ code rfl rfl 1#usize ?_)
    have cut : bald_wasm_object.object.Object.relocs main { chunk with relocs := ⟨0#usize, 4#usize⟩ } =
        ok (.Wide (slice (names.take 4) (by simp [names]; scalar_tac))) := by
      obtain ⟨s, run, val, _⟩ := Straight.result (alloc.vec.Vec.index_Range_spec (vec names (by simp [names]; scalar_tac)) ⟨0#usize, 4#usize⟩
        (by simp) (by simp [vec_val, names]))
      have same : s = slice (names.take 4) (by simp [names]; scalar_tac) := (Slice.eq_iff _ _).mpr (by
        rw [val]; simp [slice, vec_val, List.slice, names])
      rw [← same]
      have copied : ∀ r : core.ops.range.Range Std.Usize, core.ops.range.CloneRange.clone core.clone.CloneUsize r = ok r := fun r => by
        simp [core.ops.range.CloneRange.clone]
      unfold bald_wasm_object.object.Object.relocs
      rw [copied]
      simp only [bind_ok]
      have wide : bald_wasm_object.object.relocations.Relocations.slice main.relocations ⟨0#usize, 4#usize⟩ =
          (do let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) (vec names (by simp [names]; scalar_tac)) ⟨0#usize, 4#usize⟩
              ok (bald_wasm_object.object.relocations.Records.Wide r)) := by
        unfold bald_wasm_object.object.relocations.Relocations.slice
        rfl
      rw [wide, run]; simp only [bind_ok]
    have number : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by simp)
    simp [relocsOf, cut, records, slice, names, named, number]
  refine ⟨callee, ?_⟩
  have promoted := (members 1#usize (by simp [pending, slice])).resolve_right fun no =>
    no ⟨(1#usize, 0#usize), member, { symbol with kind := 0#u8 }, rfl, callee, rfl, rfl, by simp [Undefined, symbol]⟩
  have root := (rooted 1#usize member promoted rfl).constructors (0#u32, 1#usize) (by simp [member, vec_val]) _ rfl
  exact done (root.1 fun dropped => dropped.1 rfl)

/-- What `names` answers. -/
private def follow (r : WasmReach.Ref) : WasmReach.Ref := if r = (0#usize, 3#usize) then (0#usize, 2#usize) else r

private def follows : core.ops.function.Fn Unit WasmReach.Ref WasmReach.Ref :=
  { FnMutInst := { FnOnceInst := { call_once := fun _ r => ok (follow r) }, call_mut := fun _ r => ok (follow r, ()) }, call := fun _ r => ok (follow r) }

/-- **From the options on.** The function with the export flag is marked. The member stays out, since nothing leads to it. -/
theorem begun {q1 q3 q5 : Queue} {m1 m2 : Marks} {a b : reach.Members} {out : alloc.vec.Vec (WasmReach.Ref × WasmReach.Ref)} {pending : alloc.vec.Vec Std.Usize}
    (asks : roots.symbols WasmReachCases.names (.new _) () ⟨true, false, false⟩ (slice [eager, later]) (slice [true, true]) = ok (out, q1))
    (keeps : roots.files kept every q1 none_ true (slice [eager, later]) (slice [true, true]) () () = ok (.Ok pending, q3, m1))
    (before : reach.members m1 (slice [eager, later]) pending.slice = ok a)
    (run : reach.reach follows kept q3 m1 a (slice [eager, later]) () () = ok (.Ok (), q5, m2, b)) :
    held m2.symbols (0#usize, 0#usize) ∧ Rooted eager 0#usize (fun _ => none) (fun r => held m2.symbols (follow r)) m2.data := by
  have empty : ∀ {rows : List WasmReach.Ref} {words : List Std.U64} {h h'}, (∀ w ∈ words, w = 0#u64) → ∀ q, ¬held (bits rows words h h') q := by
    rintro rows words h h' zero q ⟨n, w, _, hw, on⟩
    have : w = 0#u64 := zero w (by simpa [bits, vec_val] using List.mem_of_getElem? hw)
    rw [this] at on
    exact absurd (show (0#64).getLsbD (n%64) = true from on) (by simp)
  have fresh : Fresh none_ := by
    refine ⟨⟨?_, ?_, ?_⟩, empty (by simp), empty (by simp), empty (by simp),
      fun r ⟨_, h, _⟩ => (List.not_mem_nil h).elim, fun r ⟨_, h, _⟩ => (List.not_mem_nil h).elim⟩ <;>
    · refine ⟨?_, ?_⟩ <;> simp [vec_val, Rows.Good, Rows.Fits]
  have numbered : ∀ o ∈ (slice [eager, later]).val, Numbered o := by
    intro o mem s _ _
    simp only [slice, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩⟩
  have answers : Answers WasmReachCases.names () follow (fun _ => none) := ⟨fun _ _ h => (ok_inj h).symm, fun _ _ h => (ok_inj h).symm⟩
  obtain ⟨_, _, files, asked⟩ := begin_exact (find := fun _ => none) numbered answers (fun _ _ h => (ok_inj h).symm) (fun _ _ h => (ok_inj h).symm)
    (fun _ _ h => (ok_inj h).symm) fresh asks (fun _ h => h) keeps (fun _ h => h) before run
  have not : ¬Dropped eager { symbol with kind := 0#u8, flags := 32#u32 } := fun h => h.1 rfl
  refine ⟨(asked (0#usize, 0#usize) eager { symbol with kind := 0#u8, flags := 32#u32 } rfl rfl rfl (by simp) (by simp [Undefined]) not (by simp)
    (by simp [WasmReachCases.names]) (by simp [WasmReachCases.names]) (by simp [WasmReachCases.names]) (.inr (.inl ⟨by simp, .inr rfl⟩)) ?_).2, ?_⟩
  · intro o t ho ht
    cases ho
    cases ht
    simp [Undefined]
  · exact ((files 0#usize eager rfl rfl).resolve_right fun h => by cases h.2.1).1

#print axioms walked
#print axioms begun
end WasmReach.Example
