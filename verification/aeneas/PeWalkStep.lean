import PeWalkVisit
import PeWalkMarks

/-! What a worker does for one relocation. It tries a mark for whatever the relocation leads to, and queues each section that it is the first
to reach. The marks are any that keep a record of what was asked and answered, so other workers may set some at any time. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc
open PartialLoop (bound)
namespace PeWalkStep
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum or a difference.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Ref := bald_pe_write_types.InputSectionRef
abbrev Stack := alloc.vec.Vec Ref

/-- What stands for a name: its ID, or the first symbol that has it, by object and number. -/
inductive Key where
  | id (n : Std.U32)
  | symbol (object index : Std.Usize)

abbrev Asked := List (PeWalkMarks.Mark Ref Key × Bool)

/-- A record of all marks that a section of the object `here` asks for, and of the symbols that it refers to, by object. -/
structure Logged {S : Type} (marks : walk.Marks S) (here : Std.Usize) (log : S → Asked) (noted : S → List (Std.Usize × Std.Usize)) : Prop where
  reach : ∀ s n b s', marks.reach s n = ok (b, s') → log s' = log s ++ [(.node n, b)] ∧ noted s' = noted s
  «name» : ∀ s k b s', marks.name s k = ok (b, s') → log s' = log s ++ [(.name (.id k), b)] ∧ noted s' = noted s
  symbol : ∀ s i b s', marks.symbol s i = ok (b, s') → log s' = log s ++ [(.name (.symbol here i), b)] ∧ noted s' = noted s
  note : ∀ s i s', marks.note s i = ok s' → log s' = log s ∧ noted s' = noted s ++ [(here, i)]
  note_loose : ∀ s s', marks.note_loose s = ok s' → log s' = log s ∧ noted s' = noted s

/-- The sections that a worker is the first to reach. -/
def fresh (asked : Asked) : List Ref := asked.filterMap fun
  | (.node n, true) => some n
  | _ => none

/-- The IDs of an object's symbols, if it has them. -/
def idsOf (g : walk.Graph (σ := σ)) (oi : Std.Usize) : Option (Slice Std.U32) := (g.bindings.symbol_ids.val[oi.val]?).join

/-- Where each name leads. All symbols with an ID have the same name, and so has each symbol by itself. -/
structure Leads (g : walk.Graph (σ := σ)) (leads : Key → Option Ref) : Prop where
  by_id : ∀ (oi : Std.Usize) object ids index k r, g.objects.val[oi.val]? = some object → idsOf g oi = ids →
    walk.id ids index = ok (some k) → walk.by_id g.bindings k object index = ok r → leads (.id k) = r
  by_symbol : ∀ (oi : Std.Usize) object index y n r, g.objects.val[oi.val]? = some object → walk.symbol object index = ok (some y) →
    bald_coff.CoffObject.symbol_name object y = ok n → bald_pe_gc_bindings.Bindings.resolve g.bindings n = ok r → leads (.symbol oi index) = r

/-- What some of the turn did. -/
structure Did (leads : Key → Option Ref) (asked : Asked) (stack stack' : Stack) : Prop where
  stack : stack'.val = stack.val ++ fresh asked
  /-- The first to refer to a name follows it. -/
  follows : ∀ k, (.name k, true) ∈ asked → ∀ n, leads k = some n → ∃ new, (.node n, new) ∈ asked

omit [Foreign σ] [Calls σ] in
theorem Did.nil {leads : Key → Option Ref} {stack : Stack} : Did leads [] stack stack := ⟨by simp [fresh], by simp⟩

theorem Did.trans {leads : Key → Option Ref} {a b : Asked} {s s' s'' : Stack} (h : Did leads a s s') (h' : Did leads b s' s'') :
    Did leads (a ++ b) s s'' where
  stack := by rw [h'.stack, h.stack, fresh, fresh, fresh, List.filterMap_append, List.append_assoc]
  follows k mem n leads_ := by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨new, h⟩ := h.follows k mem n leads_
      exact ⟨new, List.mem_append_left _ h⟩
    · obtain ⟨new, h⟩ := h'.follows k mem n leads_
      exact ⟨new, List.mem_append_right _ h⟩

theorem index_ok {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    rw [← ok_injective h]
    simpa using e

theorem push_ok {v w : Stack} {n : Ref} (h : alloc.vec.Vec.push v n = ok w) : w.val = v.val ++ [n] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_injective h; simp
  · simp at h

variable {S : Type} {marks : walk.Marks S} {here : Std.Usize} {log : S → Asked} {noted : S → List (Std.Usize × Std.Usize)}

/-- `push` asks for the mark of its target. -/
theorem push_exact (l : Logged marks here log noted) {s s' : S} {stack stack' : Stack} {target : Option Ref}
    (run : walk.push marks s stack target = ok (s', stack')) : ∃ asked, log s' = log s ++ asked ∧ noted s' = noted s ∧
      stack'.val = stack.val ++ fresh asked ∧ (∀ k b, (.name k, b) ∉ asked) ∧ ∀ n, target = some n → ∃ new, (.node n, new) ∈ asked := by
  unfold walk.push at run
  cases target with
  | none => cases ok_injective run; exact ⟨[], by simp, rfl, by simp [fresh], by simp, by simp⟩
  | some n =>
    obtain ⟨⟨b, s1⟩, asked, run⟩ := bound run
    obtain ⟨h, h'⟩ := l.reach _ _ _ _ asked
    simp only [uncurry] at run
    cases b with
    | true =>
      obtain ⟨v, pushed, run⟩ := bound run
      cases ok_injective run
      exact ⟨[(.node n, true)], h, h', by simp [fresh, push_ok pushed], by simp, fun _ e => by cases e; exact ⟨true, by simp⟩⟩
    | false =>
      cases ok_injective run
      exact ⟨[(.node n, false)], h, h', by simp [fresh], by simp, fun _ e => by cases e; exact ⟨false, by simp⟩⟩

/-- What a relocation for symbol `index` of the object at `oi` leads to, as the walk sees it. -/
inductive Edge (g : walk.Graph (σ := σ)) (oi index : Std.Usize) : PeWalkMarks.Edge Ref Key → Prop
  /-- A name with an ID. -/
  | id {ids k} (known : idsOf g oi = ids) (has : walk.id ids index = ok (some k)) : Edge g oi index (.name (.id k))
  /-- The name of a symbol that others can see, or that has no section. -/
  | shared {object ids y} (known : idsOf g oi = ids) (no : walk.id ids index = ok none)
      (at_ : g.objects.val[oi.val]? = some object) (is : walk.symbol object index = ok (some y))
      (others : y.storage_class.val = 2 ∨ y.section_number.val ≤ 0) : Edge g oi index (.name (.symbol oi index))
  /-- A section of the object itself that selection kept. -/
  | own {object ids y kept n} {t : Std.Usize} (known : idsOf g oi = ids) (no : walk.id ids index = ok none)
      (at_ : g.objects.val[oi.val]? = some object) (is : walk.symbol object index = ok (some y))
      (alone : y.storage_class.val ≠ 2) (inside : y.section_number.val = t.val+1) (row : g.kept.val[oi.val]? = some kept)
      (stays : kept.val[t.val]? = some true) (ref : bald_pe_write_types.InputSectionRef.from_indices_unchecked oi t = ok n) : Edge g oi index (.node n)

/-- Asking for a name, and following it if that is new. -/
theorem named (l : Logged marks here log noted) {leads : Key → Option Ref} {k : Key} {b : Bool} {s s1 s' : S} {stack stack' : Stack}
    (asked : log s1 = log s ++ [(.name k, b)]) (new : b = true → ∃ r, leads k = r ∧ walk.push marks s1 stack r = ok (s', stack'))
    (old : b = false → s' = s1 ∧ stack' = stack) :
    ∃ asked, log s' = log s ++ asked ∧ noted s' = noted s1 ∧ Did leads asked stack stack' ∧ (.name k, b) ∈ asked := by
  cases b with
  | false =>
    obtain ⟨rfl, rfl⟩ := old rfl
    exact ⟨_, asked, rfl, ⟨by simp [fresh], by simp⟩, by simp⟩
  | true =>
    obtain ⟨r, leads_, pushed⟩ := new rfl
    obtain ⟨more, h, h', st, none_, has⟩ := push_exact l pushed
    refine ⟨[(.name k, true)] ++ more, by rw [h, asked, List.append_assoc], h', ⟨by simpa [fresh] using st, fun j mem n lj => ?_⟩, by simp⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : j = k := by simpa using mem
      obtain ⟨new, h⟩ := has n (leads_.symm.trans lj)
      exact ⟨new, List.mem_append_right _ h⟩
    · exact absurd mem (none_ _ _)

/-- A turn that only pushes one section. -/
theorem only_push (l : Logged marks here log noted) {leads : Key → Option Ref} {s s' : S} {stack stack' : Stack} {target : Option Ref}
    (run : walk.push marks s stack target = ok (s', stack')) :
    ∃ asked, log s' = log s ++ asked ∧ noted s' = noted s ∧ Did leads asked stack stack' ∧ ∀ n, target = some n → ∃ new, (.node n, new) ∈ asked := by
  obtain ⟨asked, h, h', st, none_, has⟩ := push_exact l run
  exact ⟨asked, h, h', ⟨st, fun k mem => absurd mem (none_ _ _)⟩, has⟩

/-- **Each relocation has the marks that it needs.** -/
theorem follow_exact (l : Logged marks here log noted) {g : walk.Graph (σ := σ)} {leads : Key → Option Ref} (names : Leads g leads)
    {object : bald_coff.CoffObject (σ := σ)} {ids : Option (Slice Std.U32)} {index : Std.Usize} {s s' : S} {stack stack' : Stack}
    (at_ : g.objects.val[here.val]? = some object) (known : idsOf g here = ids)
    (run : walk.Graph.follow marks g here object ids index s stack = ok (.Ok (), s', stack')) :
    ∃ asked, log s' = log s ++ asked ∧ noted s' = noted s ++ [(here, index)] ∧ Did leads asked stack stack' ∧
      (∀ n, Edge g here index (.node n) → ∃ new, (.node n, new) ∈ asked) ∧ ∀ k, Edge g here index (.name k) → ∃ new, (.name k, new) ∈ asked := by
  unfold walk.Graph.follow at run
  obtain ⟨s1, h1, run⟩ := bound run
  obtain ⟨l1, n1⟩ := l.note _ _ _ h1
  obtain ⟨o, hid, run⟩ := bound run
  have same : ∀ {ids'}, idsOf g here = ids' → ids' = ids := fun h => h.symm.trans known
  have thing : ∀ {object'}, g.objects.val[here.val]? = some object' → object' = object := fun h => Option.some.inj (h.symm.trans at_)
  cases o with
  | some k =>
    obtain ⟨⟨b, s2⟩, h2, run⟩ := bound run
    obtain ⟨l2, n2⟩ := l.name _ _ _ _ h2
    simp only [uncurry] at run
    obtain ⟨asked, h, h', did, has⟩ := named l (leads := leads) (s := s) (s' := s') (stack := stack) (stack' := stack') (l2.trans (by rw [l1]))
      (fun e => by
        rw [ite_eq_left e] at run
        obtain ⟨r, hr, run⟩ := bound run
        obtain ⟨⟨s3, st⟩, pushed, run⟩ := bound run
        cases ok_injective run
        exact ⟨r, names.by_id here object ids index k r at_ known hid hr, pushed⟩)
      (fun e => by rw [ite_eq_right (by simp [e])] at run; cases ok_injective run; exact ⟨rfl, rfl⟩)
    refine ⟨asked, h, by rw [h', n2, n1], did, fun n e => ?_, fun j e => ?_⟩
    · cases e with
      | own known' no => rw [same known', hid] at no; cases ok_injective no
    · cases e with
      | id known' has' =>
        rw [same known', hid] at has'
        cases ok_injective has'
        exact ⟨b, has⟩
      | shared known' no => rw [same known', hid] at no; cases ok_injective no
  | none =>
    obtain ⟨y, hy, run⟩ := bound run
    cases y with
    | none =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases ok_injective run
    | some y =>
      have two : (bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL).val = 2 := by simp [bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL]
      have noId : ∀ {k ids'}, idsOf g here = ids' → walk.id ids' index = ok (some k) → False := by
        intro k ids' h h'
        rw [same h, hid] at h'
        cases ok_injective h'
      -- A name without an ID, once more marks are asked for that change nothing.
      have byName : ∀ s2, log s2 = log s1 → noted s2 = noted s1 → (y.storage_class.val = 2 ∨ y.section_number.val ≤ 0) →
          (do
            let (b, marks3) ← marks.symbol s2 index
            if b then do
              let n ← bald_coff.CoffObject.symbol_name object y
              let o2 ← bald_pe_gc_bindings.Bindings.resolve g.bindings n
              let (marks4, stack1) ← walk.push marks marks3 stack o2
              ok (core.result.Result.Ok (T := Unit) (E := anyhow.Error) (), marks4, stack1)
            else ok (core.result.Result.Ok (), marks3, stack)) = ok (.Ok (), s', stack') →
          ∃ asked, log s' = log s ++ asked ∧ noted s' = noted s ++ [(here, index)] ∧ Did leads asked stack stack' ∧
            (∀ n, Edge g here index (.node n) → ∃ new, (.node n, new) ∈ asked) ∧ ∀ k, Edge g here index (.name k) → ∃ new, (.name k, new) ∈ asked := by
        intro s2 l2 n2 others run
        obtain ⟨⟨b, s3⟩, h3, run⟩ := bound run
        obtain ⟨l3, n3⟩ := l.symbol _ _ _ _ h3
        simp only [uncurry] at run
        obtain ⟨asked, h, h', did, has⟩ := named l (leads := leads) (s := s) (s' := s') (stack := stack) (stack' := stack') (l3.trans (by rw [l2, l1]))
          (fun e => by
            rw [ite_eq_left e] at run
            obtain ⟨n, hn, run⟩ := bound run
            obtain ⟨r, hr, run⟩ := bound run
            obtain ⟨⟨s4, st⟩, pushed, run⟩ := bound run
            cases ok_injective run
            exact ⟨r, names.by_symbol here object index y n r at_ hy hn hr, pushed⟩)
          (fun e => by rw [ite_eq_right (by simp [e])] at run; cases ok_injective run; exact ⟨rfl, rfl⟩)
        refine ⟨asked, h, by rw [h', n3, n2, n1], did, fun n e => ?_, fun j e => ?_⟩
        · cases e with
          | own _ _ at' is alone inside =>
            rw [thing at', hy] at is
            cases ok_injective is
            rcases others with h | h
            · exact absurd h alone
            · omega
        · cases e with
          | id known' has' => exact (noId known' has').elim
          | shared => exact ⟨b, has⟩
      dsimp only at run
      split at run
      · rename_i ext
        have ext' : y.storage_class.val = 2 := by rw [ext]; exact two
        simp only [ext, ite_true, bind_ok] at run
        exact byName s1 rfl rfl (.inl ext') run
      rename_i ext
      have ext' : y.storage_class.val ≠ 2 := fun h => ext (UScalar.eq_of_val_eq (h.trans two.symm))
      split at run
      · rename_i low
        obtain ⟨s2, h2, run⟩ := bound run
        obtain ⟨l2, n2⟩ := l.note_loose _ _ h2
        exact byName s2 l2 n2 (.inr (by simpa using low)) run
      rename_i low
      have high : 0 < y.section_number.val := by
        have : ¬ y.section_number.val ≤ (0#i32).val := low
        simpa using this
      obtain ⟨i, hi, run⟩ := bound run
      have hi : i.val = y.section_number.val.toNat := by
        obtain ⟨z, one, val⟩ := Straight.result (IScalar.hcast_inBounds_spec .Usize y.section_number ⟨by omega, by
          have := y.section_number.hBounds; scalar_tac⟩)
        cases ok_injective (hi.symm.trans one)
        omega
      obtain ⟨t, ht, run⟩ := bound run
      have ht : t.val+1 = i.val := by
        obtain ⟨z, one, two, val⟩ := Straight.minusSize i 1#usize (by simp; omega)
        have : t = z := by
          first
            | exact ok_injective (ht.symm.trans one)
            | exact (ok_injective ht).symm.trans two
        subst this
        simp at val
        omega
      obtain ⟨kept, hk, run⟩ := bound run
      have hk := index_ok hk
      obtain ⟨o2, ho, run⟩ := bound run
      have ho : kept.val[t.val]? = o2 := by
        cases ok_injective ho
        simp [alloc.vec.Vec.deref]
      cases o2 with
      | none =>
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        cases ok_injective run
      | some b =>
        cases b with
        | true =>
          obtain ⟨n, hn, run⟩ := bound run
          obtain ⟨⟨s2, st⟩, pushed, run⟩ := bound run
          cases ok_injective run
          obtain ⟨asked, h, h', did, has⟩ := only_push l (leads := leads) pushed
          refine ⟨asked, by rw [h, l1], by rw [h', n1], did, fun n' e => ?_, fun j e => ?_⟩
          · cases e with
            | own _ _ at' is alone inside row stays ref =>
              rw [thing at', hy] at is
              cases ok_injective is
              have e : ‹Std.Usize› = t := UScalar.eq_of_val_eq (by omega)
              rw [e, hn] at ref
              cases ok_injective ref
              exact has n rfl
          · cases e with
            | id known' has' => exact (noId known' has').elim
            | shared _ _ at' is others =>
              rw [thing at', hy] at is
              cases ok_injective is
              omega
        | false =>
          obtain ⟨s2, h2, run⟩ := bound run
          obtain ⟨l2, n2⟩ := l.note_loose _ _ h2
          obtain ⟨_, _, run⟩ := bound run
          obtain ⟨_, _, run⟩ := bound run
          obtain ⟨o4, _, run⟩ := bound run
          have done : ∃ asked, log s' = log s ++ asked ∧ noted s' = noted s ++ [(here, index)] ∧ Did leads asked stack stack' := by
            cases o4 with
            | none => cases ok_injective run; exact ⟨[], by simp [l2, l1], by rw [n2, n1], .nil⟩
            | some n =>
              obtain ⟨o5, _, run⟩ := bound run
              obtain ⟨⟨s3, st⟩, pushed, run⟩ := bound run
              cases ok_injective run
              obtain ⟨asked, h, h', did, _⟩ := only_push l (leads := leads) pushed
              exact ⟨asked, by rw [h, l2, l1], by rw [h', n2, n1], did⟩
          obtain ⟨asked, h, h', did⟩ := done
          refine ⟨asked, h, h', did, fun n' e => ?_, fun j e => ?_⟩
          · cases e with
            | own _ _ at' is alone inside row stays ref =>
              rw [thing at', hy] at is
              cases ok_injective is
              have e : ‹Std.Usize› = t := UScalar.eq_of_val_eq (by omega)
              rw [e] at stays
              rw [Option.some.inj (row.symm.trans hk), ho] at stays
              cases stays
          · cases e with
            | id known' has' => exact (noId known' has').elim
            | shared _ _ at' is others =>
              rw [thing at', hy] at is
              cases ok_injective is
              omega

#print axioms push_exact
#print axioms follow_exact
end PeWalkStep
