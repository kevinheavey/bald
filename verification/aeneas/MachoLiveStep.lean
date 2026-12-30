import MachoLiveVisit
import MachoLiveRecords
import PeWalkMarks

/-! What a worker does for one atom. It tries a mark for whatever the atom leads to, and queues each atom that it is the first to reach. The marks
are any that keep a record of what was asked and answered, so other workers may set some at any time. -/
open Aeneas Aeneas.Std Result bald_macho_live
open PartialLoop (bound)
open MachoLiveRecords (recordOf external inside weak Explicit carries speaks Info Paired Records)
namespace MachoLiveStep
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Ref := MachoLiveVisit.Ref
abbrev Stack := alloc.vec.Vec Ref
abbrev Name := bald_macho_names.NameId
abbrev Edge := PeWalkMarks.Edge Ref Name
abbrev Asked := List (PeWalkMarks.Mark Ref Name × Bool)
abbrev Object := bald_macho_input.MachoObject (σ := σ)

/-- A record of all marks that a worker asks for. -/
structure Logged {S : Type} (marks : graph.Marks S) (log : S → Asked) : Prop where
  reach : ∀ s n b s', marks.reach s n = ok (b, s') → log s' = log s ++ [(.node n, b)]
  «name» : ∀ s k b s', marks.name s k = ok (b, s') → log s' = log s ++ [(.name k, b)]

/-- The atoms that a worker is the first to reach. -/
def fresh (asked : Asked) : List Ref := asked.filterMap fun
  | (.node n, true) => some n
  | _ => none

/-- An atom or a name was asked for. -/
def Passes (asked : Asked) : Edge → Prop
  | .node n => ∃ new, (.node n, new) ∈ asked
  | .name k => ∃ new, (.name k, new) ∈ asked

theorem Passes.left {a b : Asked} {e : Edge} (h : Passes a e) : Passes (a ++ b) e := by
  cases e <;> obtain ⟨new, h⟩ := h <;> exact ⟨new, List.mem_append_left _ h⟩

theorem Passes.right {a b : Asked} {e : Edge} (h : Passes b e) : Passes (a ++ b) e := by
  cases e <;> obtain ⟨new, h⟩ := h <;> exact ⟨new, List.mem_append_right _ h⟩

variable {S : Type} {marks : graph.Marks S} {log : S → Asked} {leads : Name → Option Ref}

/-- **What some of a turn did**: it asked for all of `edges`. -/
structure Did (log : S → Asked) (leads : Name → Option Ref) (edges : Edge → Prop) (asked : Asked) (s s' : S) (stack stack' : Stack) : Prop where
  log : log s' = log s ++ asked
  stack : stack'.val = stack.val ++ fresh asked
  /-- The first to refer to a name follows it. -/
  follows : ∀ k, (.name k, true) ∈ asked → ∀ n, leads k = some n → Passes asked (.node n)
  passes : ∀ e, edges e → Passes asked e

theorem Did.nil {edges : Edge → Prop} (none_ : ∀ e, ¬edges e) {s : S} {stack : Stack} : Did log leads edges [] s s stack stack :=
  ⟨by simp, by simp [fresh], by simp, fun e h => (none_ e h).elim⟩

theorem Did.trans {some_ more edges : Edge → Prop} {a b : Asked} {s s1 s' : S} {stack stack1 stack' : Stack} (h : Did log leads some_ a s s1 stack stack1)
    (h' : Did log leads more b s1 s' stack1 stack') (all : ∀ e, edges e → some_ e ∨ more e) : Did log leads edges (a ++ b) s s' stack stack' where
  log := by rw [h'.log, h.log, List.append_assoc]
  stack := by rw [h'.stack, h.stack, fresh, fresh, fresh, List.filterMap_append, List.append_assoc]
  follows k mem n to_ := (List.mem_append.mp mem).elim (fun mem => (h.follows k mem n to_).left) fun mem => (h'.follows k mem n to_).right
  passes e he := (all e he).elim (fun he => (h.passes e he).left) fun he => (h'.passes e he).right

theorem Did.weaken {some_ edges : Edge → Prop} {a : Asked} {s s' : S} {stack stack' : Stack} (h : Did log leads some_ a s s' stack stack')
    (all : ∀ e, edges e → some_ e) : Did log leads edges a s s' stack stack' := ⟨h.log, h.stack, h.follows, fun e he => h.passes e (all e he)⟩

theorem push_ok {v w : Stack} {n : Ref} (h : alloc.vec.Vec.push v n = ok w) : w.val = v.val ++ [n] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_injective h; simp
  · simp at h

/-- `push` asks for the mark of its atom. -/
theorem push_exact (l : Logged marks log) {s s' : S} {stack stack' : Stack} {n : Ref} (run : graph.push marks s stack n = ok (s', stack')) :
    ∃ b, Did log leads (· = .node n) [(.node n, b)] s s' stack stack' := by
  unfold graph.push at run
  obtain ⟨⟨b, s1⟩, asked, run⟩ := bound run
  have h := l.reach _ _ _ _ asked
  simp only [uncurry] at run
  cases b with
  | true =>
    obtain ⟨v, pushed, run⟩ := bound run
    cases ok_injective run
    exact ⟨true, h, by simp [fresh, push_ok pushed], by simp, fun e he => by subst he; exact ⟨true, by simp⟩⟩
  | false =>
    cases ok_injective run
    exact ⟨false, h, by simp [fresh], by simp, fun e he => by subst he; exact ⟨false, by simp⟩⟩

/-- What a loop over a list of atoms pushes. -/
theorem push_all_exact (l : Logged marks log) {s s' : S} {stack stack' atoms : Stack} (run : graph.push_all marks s stack atoms = ok (s', stack')) :
    ∃ asked, Did log leads (fun _ => False) asked s s' stack stack' := by
  unfold graph.push_all at run
  obtain ⟨it, hi, run⟩ := bound run
  cases ok_injective hi
  unfold graph.push_all_loop at run
  refine PartialLoop.returns (fun x : alloc.vec.into_iter.IntoIter Ref × S × Stack => ∃ asked, Did log leads (fun _ => False) asked s x.2.1 stack x.2.2)
    (fun y : S × Stack => ∃ asked, Did log leads (fun _ => False) asked s y.1 stack y.2) ?_ ⟨[], .nil fun _ => id⟩ run
  rintro ⟨it, s1, st1⟩ y ⟨a1, did⟩ step
  dsimp only at did
  unfold graph.push_all_loop.body at step
  obtain ⟨⟨o, it'⟩, _, step⟩ := bound step
  simp only [uncurry] at step
  cases o with
  | none => cases ok_injective step; exact ⟨a1, did⟩
  | some n =>
    obtain ⟨⟨s2, st2⟩, pushed, step⟩ := bound step
    cases ok_injective step
    obtain ⟨b, did2⟩ := push_exact (leads := leads) l pushed
    exact ⟨a1 ++ _, did.trans did2 fun _ h => h.elim⟩

/-- Where a name leads, and the name of each symbol. -/
structure Names (g : graph.Graph (σ := σ)) (leads : Name → Option Ref) (called : Std.U32 → Std.U32 → Name) : Prop where
  leads : ∀ k r, bald_macho_live_definitions.Definitions.leads g.definitions k = ok r → leads k = r
  called : ∀ o i k, bald_macho_names.ObjectNames.get g.names ⟨o, i⟩ = ok k → called o i = k

variable {g : graph.Graph (σ := σ)} {called : Std.U32 → Std.U32 → Name}

omit [Calls σ] in
theorem name_exact (l : Logged marks log) (names : Names g leads called) {o i : Std.U32} {s s' : S} {stack stack' : Stack}
    (run : graph.Graph.name marks g o i s stack = ok (s', stack')) : ∃ asked, Did log leads (· = .name (called o i)) asked s s' stack stack' := by
  unfold graph.Graph.name at run
  simp only [bald_macho_ids.InputSymbolId.new, bind_ok] at run
  obtain ⟨k, hk, run⟩ := bound run
  cases names.called _ _ _ hk
  obtain ⟨⟨b, s1⟩, asked, run⟩ := bound run
  have h := l.name _ _ _ _ asked
  simp only [uncurry] at run
  have has : ∀ {b} {more : Asked} (e : Edge), e = .name (called o i) → Passes ((.name (called o i), b) :: more) e := by
    rintro b more e rfl; exact ⟨b, by simp⟩
  cases b with
  | false =>
    cases ok_injective run
    exact ⟨_, h, by simp [fresh], by simp, has⟩
  | true =>
    obtain ⟨r, hr, run⟩ := bound run
    have to_ := names.leads _ _ hr
    cases r with
    | none =>
      cases ok_injective run
      refine ⟨_, h, by simp [fresh], fun j mem n lj => ?_, has⟩
      obtain rfl : j = called o i := by simpa using mem
      rw [to_] at lj; cases lj
    | some n =>
      obtain ⟨b, did⟩ := push_exact (leads := leads) l run
      refine ⟨[(.name (called o i), true), (.node n, b)], by rw [did.log, h]; simp, by simpa [fresh] using did.stack, fun j mem m lj => ?_, has⟩
      obtain rfl : j = called o i := by simpa using mem
      rw [to_] at lj
      cases lj
      exact ⟨b, by simp⟩

/-! ## What a record refers to -/

theorem get_ok {α : Type} {v : Slice α} {i : Std.Usize} {o} (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) v i = ok o) :
    v.val[i.val]? = o := by
  cases ok_injective h; simp

theorem index_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  have h : Slice.index_usize v.slice i = ok x := h
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    rw [← ok_injective h]
    exact (Slice.getElem?_Usize_eq v.slice i).symm.trans e

/-- What a record of an unwind table refers to, in the object at `o`. -/
inductive Points (x : Object (σ := σ)) (o : Std.U32) (called : Std.U32 → Std.U32 → Name) (r : Info) : Edge → Prop
  | section_ {s : Std.U32} (plain : (recordOf r).external = false) (is : s.val+1 = (recordOf r).number) : Points x o called r (.node ⟨o, s⟩)
  | own {y s} (symbolic : (recordOf r).external = true) (at_ : x.symbols.val[(recordOf r).number]? = some y) (alone : external y = false)
      (defined_ : inside y = true) (home : x.sym_sect.val[(recordOf r).number]? = some s) : Points x o called r (.node ⟨o, s⟩)
  | «name» {y} {i : Std.U32} (symbolic : (recordOf r).external = true) (at_ : x.symbols.val[(recordOf r).number]? = some y) (others : external y = true)
      (is : i.val = (recordOf r).number) : Points x o called r (.name (called o i))

theorem ordinal {i : Std.U32} {o} (h : bald_macho_ids.InputSectionId.from_macho_ordinal i = ok o) :
    (i.val = 0 ∧ o = none) ∨ ∃ s, o = some s ∧ UScalar.val s+1 = i.val := by
  unfold bald_macho_ids.InputSectionId.from_macho_ordinal at h
  have sub := U32.checked_sub_bv_spec i 1#u32
  have one : (1#u32 : Std.U32).val = 1 := rfl
  cases e : U32.checked_sub i 1#u32 with
  | none =>
    simp only [lift, e, bind_ok] at h
    cases ok_injective h
    rw [e] at sub
    simp only at sub
    exact .inl ⟨by omega, rfl⟩
  | some v =>
    rw [e] at sub
    simp only [lift, e, bald_macho_ids.InputSectionId.from_u32, bind_ok] at h
    cases ok_injective h
    simp only at sub
    exact .inr ⟨v, rfl, by omega⟩

omit [Calls σ] in
theorem target_exact (l : Logged marks log) (names : Names g leads called) {x : Object (σ := σ)} {o : Std.U32} {r : Info} {s s' : S} {stack stack' : Stack}
    (run : graph.Graph.target marks g o x r s stack = ok (s', stack')) : ∃ asked, Did log leads (Points x o called r) asked s s' stack stack' := by
  unfold graph.Graph.target at run
  obtain ⟨b, hb, run⟩ := bound run
  have hb := MachoLiveRecords.extern_is hb
  cases b with
  | false =>
    obtain ⟨i, hi, run⟩ := bound run
    have hi := MachoLiveRecords.number_is hi
    obtain ⟨n, hn, run⟩ := bound run
    rcases ordinal hn with ⟨zero, rfl⟩ | ⟨t, rfl, is⟩
    · cases ok_injective run
      refine ⟨[], .nil fun e h => ?_⟩
      cases h with
      | section_ _ is => omega
      | own h => rw [← hb] at h; cases h
      | «name» h => rw [← hb] at h; cases h
    · simp only [bald_macho_ids.AtomId.new, bind_ok] at run
      obtain ⟨b, did⟩ := push_exact (leads := leads) l run
      refine ⟨_, did.weaken fun e h => ?_⟩
      cases h with
      | @section_ u _ is' =>
        have : u = t := UScalar.eq_of_val_eq (by omega)
        rw [this]
      | own h => rw [← hb] at h; cases h
      | «name» h => rw [← hb] at h; cases h
  | true =>
    obtain ⟨i, hi, run⟩ := bound run
    have hi := MachoLiveRecords.number_is hi
    simp only [bald_macho_ids.SymbolId.from_raw, bald_macho_ids.SymbolId.from_u32, bald_macho_ids.SymbolId.index, bind_ok] at run
    obtain ⟨y, hy, run⟩ := bound run
    have hy := get_ok hy
    have num : (UScalar.cast .Usize i : Std.Usize).val = (recordOf r).number := by rw [← hi]; simp
    rw [num] at hy
    have hy : x.symbols.val[(recordOf r).number]? = y := by simpa [alloc.vec.Vec.deref] using hy
    cases y with
    | none =>
      cases ok_injective run
      refine ⟨[], .nil fun e h => ?_⟩
      cases h with
      | section_ h => rw [← hb] at h; cases h
      | own _ at_ => rw [hy] at at_; cases at_
      | «name» _ at_ => rw [hy] at at_; cases at_
    | some y =>
      have same : ∀ {z}, x.symbols.val[(recordOf r).number]? = some z → z = y := fun h => Option.some.inj (h.symm.trans hy)
      dsimp only at run
      obtain ⟨b, hx, run⟩ := bound run
      have hx := MachoLiveRecords.external_is hx
      cases b with
      | true =>
        obtain ⟨asked, did⟩ := name_exact l names run
        refine ⟨asked, did.weaken fun e h => ?_⟩
        cases h with
        | section_ h => rw [← hb] at h; cases h
        | own _ at_ alone => rw [same at_, ← hx] at alone; cases alone
        | «name» _ _ _ is => rw [UScalar.eq_of_val_eq (is.trans hi.symm)]
      | false =>
        obtain ⟨b, hd, run⟩ := bound run
        have hd := MachoLiveRecords.inside_is hd
        cases b with
        | false =>
          cases ok_injective run
          refine ⟨[], .nil fun e h => ?_⟩
          cases h with
          | section_ h => rw [← hb] at h; cases h
          | own _ at_ _ defined_ => rw [same at_, ← hd] at defined_; cases defined_
          | «name» _ at_ others => rw [same at_, ← hx] at others; cases others
        | true =>
          obtain ⟨t, ht, run⟩ := bound run
          have ht := index_ok ht
          rw [num] at ht
          simp only [bald_macho_ids.AtomId.new, bind_ok] at run
          obtain ⟨b, did⟩ := push_exact (leads := leads) l run
          refine ⟨_, did.weaken fun e h => ?_⟩
          cases h with
          | section_ h => rw [← hb] at h; cases h
          | own _ _ _ _ home => rw [Option.some.inj (home.symm.trans ht)]
          | «name» _ at_ others => rw [same at_, ← hx] at others; cases others

/-! ## The records of ordinary atoms -/

/-- What record `k` of an atom refers to. -/
inductive Field (x : Object (σ := σ)) (source : bald_macho_input.MachoSection (σ := σ)) (o : Std.U32) (called : Std.U32 → Std.U32 → Name) (k : Nat) (r : Info) :
    Edge → Prop
  | section_ {s : Std.U32} (plain : (recordOf r).external = false) (is : s.val+1 = (recordOf r).number) (known : s.val < x.sections.val.length) :
      Field x source o called k r (.node ⟨o, s⟩)
  /-- The atom of a symbol. A weak one that others can see goes by its name. -/
  | own {y} {s : Std.U32} (symbolic : (recordOf r).external = true) (at_ : x.symbols.val[(recordOf r).number]? = some y) (defined_ : inside y = true)
      (alone : ¬(external y = true ∧ weak y = true)) (home : x.sym_sect.val[(recordOf r).number]? = some s) (known : s.val < x.sections.val.length) :
      Field x source o called k r (.node ⟨o, s⟩)
  /-- Another literal, which the offset from a symbol leads to. -/
  | literal {y pairing index e} {s t : Std.U32} (symbolic : (recordOf r).external = true) (at_ : x.symbols.val[(recordOf r).number]? = some y)
      (defined_ : inside y = true) (alone : ¬(external y = true ∧ weak y = true)) (home : x.sym_sect.val[(recordOf r).number]? = some s)
      (known : s.val < x.sections.val.length) (place : index.val = k) (addend : Explicit source.relocs.val (speaks x.cputype) k e)
      (next : graph.literal x source ⟨index, r, e, pairing⟩ y = ok (some t)) : Field x source o called k r (.node ⟨o, t⟩)
  | «name» {y} {i : Std.U32} (symbolic : (recordOf r).external = true) (at_ : x.symbols.val[(recordOf r).number]? = some y) (others : external y = true)
      (is : i.val = (recordOf r).number) : Field x source o called k r (.name (called o i))

/-- What an atom's records refer to. Those that only have an addend belong to others. -/
def Fields (x : Object (σ := σ)) (source : bald_macho_input.MachoSection (σ := σ)) (o : Std.U32) (called : Std.U32 → Std.U32 → Name) (e : Edge) : Prop :=
  ∃ (k : Nat) (r : Info), source.relocs.val[k]? = some r ∧ carries (speaks x.cputype) r = false ∧ Field x source o called k r e

omit [Calls σ] in
theorem own_exact {x : Object (σ := σ)} {i : Std.U32} {y} {t} (run : graph.own x i y = ok t) : t = (if inside y && !(external y && weak y) then
    (x.sym_sect.val[i.val]?).filter fun s => decide (UScalar.val s < x.sections.val.length) else none) := by
  unfold graph.own at run
  obtain ⟨b, hd, run⟩ := bound run
  have hd := MachoLiveRecords.inside_is hd
  rw [← hd]
  -- The last lines, once nothing else excludes the symbol.
  have tail : ∀ {t}, (do
      let s := alloc.vec.Vec.deref x.sym_sect
      let i ← bald_macho_ids.SymbolId.index i
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_macho_ids.InputSectionId) s i
      let cf ← core.option.Try.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← bald_macho_ids.InputSectionId.index val
        let i2 := alloc.vec.Vec.len x.sections
        if i1 < i2 then ok (some val) else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.FromResidual.from_residual bald_macho_ids.InputSectionId residual) = ok t →
      t = (x.sym_sect.val[i.val]?).filter fun s => decide (UScalar.val s < x.sections.val.length) := by
    intro t run
    simp only [bald_macho_ids.SymbolId.index, bind_ok] at run
    obtain ⟨s, hs, run⟩ := bound run
    have hs := get_ok hs
    have hs : x.sym_sect.val[i.val]? = s := by simpa [alloc.vec.Vec.deref] using hs
    rw [hs]
    obtain ⟨cf, hc, run⟩ := bound run
    cases s with
    | none => cases ok_injective hc; cases ok_injective run; rfl
    | some s =>
      cases ok_injective hc
      simp only [bald_macho_ids.InputSectionId.index, bind_ok] at run
      split at run
      · rename_i lt
        cases ok_injective run
        have lt : UScalar.val s < x.sections.val.length := by simpa using lt
        simp [Option.filter, lt]
      · rename_i ge
        cases ok_injective run
        have ge : ¬UScalar.val s < x.sections.val.length := by simpa using ge
        simp [Option.filter, ge]
  cases b with
  | false => cases ok_injective run; rfl
  | true =>
    obtain ⟨b, hx, run⟩ := bound run
    have hx := MachoLiveRecords.external_is hx
    rw [← hx]
    cases b with
    | false => simpa using tail run
    | true =>
      obtain ⟨b, hw, run⟩ := bound run
      have hw := MachoLiveRecords.weak_is hw
      rw [← hw]
      cases b with
      | true => cases ok_injective run; rfl
      | false => simpa using tail run

/-- What one symbolic record refers to. -/
theorem symbol_exact (l : Logged marks log) (names : Names g leads called) {x : Object (σ := σ)} {source : bald_macho_input.MachoSection (σ := σ)} {o : Std.U32}
    {p : Paired} {s s' : S} {stack stack' : Stack} (run : graph.Graph.symbol marks g o x source p s stack = ok (s', stack')) :
    ∃ asked, Did log leads (fun e => ∃ y, x.symbols.val[(recordOf p.reloc).number]? = some y ∧
      ((external y = true ∧ ∀ i : Std.U32, i.val = (recordOf p.reloc).number → e = .name (called o i)) ∨
       (inside y = true ∧ ¬(external y = true ∧ weak y = true) ∧ ∃ t, x.sym_sect.val[(recordOf p.reloc).number]? = some t ∧ UScalar.val t < x.sections.val.length ∧
        (e = .node ⟨o, t⟩ ∨ ∃ u, graph.literal x source p y = ok (some u) ∧ e = .node ⟨o, u⟩)))) asked s s' stack stack' := by
  unfold graph.Graph.symbol at run
  obtain ⟨i, hi, run⟩ := bound run
  have hi := MachoLiveRecords.number_is hi
  simp only [bald_macho_ids.SymbolId.from_raw, bald_macho_ids.SymbolId.from_u32, bald_macho_ids.SymbolId.index, bind_ok] at run
  obtain ⟨y, hy, run⟩ := bound run
  have hy := get_ok hy
  have num : (UScalar.cast .Usize i : Std.Usize).val = (recordOf p.reloc).number := by rw [← hi]; simp
  rw [num] at hy
  have hy : x.symbols.val[(recordOf p.reloc).number]? = y := by simpa [alloc.vec.Vec.deref] using hy
  cases y with
  | none =>
    cases ok_injective run
    exact ⟨[], .nil fun e h => by obtain ⟨y, at_, _⟩ := h; rw [hy] at at_; cases at_⟩
  | some y =>
    obtain ⟨t, ht, run⟩ := bound run
    have ht := own_exact ht
    rw [hi] at ht
    obtain ⟨⟨s1, st1⟩, first, run⟩ := bound run
    -- The atom of the symbol, and the literal that its offset leads to.
    have one : ∃ asked, Did log leads (fun e => ∃ u, t = some u ∧ (e = .node ⟨o, u⟩ ∨ ∃ v, graph.literal x source p y = ok (some v) ∧ e = .node ⟨o, v⟩)) asked s s1 stack st1 := by
      cases t with
      | none => cases ok_injective first; exact ⟨[], .nil fun e h => by obtain ⟨_, h, _⟩ := h; cases h⟩
      | some u =>
        simp only [bald_macho_ids.AtomId.new, bind_ok] at first
        obtain ⟨⟨s2, st2⟩, pushed, first⟩ := bound first
        obtain ⟨b, did⟩ := push_exact (leads := leads) l pushed
        obtain ⟨v, hv, first⟩ := bound first
        cases v with
        | none =>
          cases ok_injective first
          refine ⟨_, did.weaken ?_⟩
          rintro e ⟨_, h, h' | ⟨v, h', _⟩⟩
          · cases h; exact h'
          · rw [hv] at h'; cases ok_injective h'
        | some v =>
          obtain ⟨b', did'⟩ := push_exact (leads := leads) l first
          refine ⟨_, did.trans did' ?_⟩
          rintro e ⟨_, h, h' | ⟨w, h', e'⟩⟩
          · cases h; exact .inl h'
          · rw [hv] at h'; cases ok_injective h'; exact .inr e'
    obtain ⟨a1, did1⟩ := one
    have from_ : ∀ u, t = some u ↔ inside y = true ∧ ¬(external y = true ∧ weak y = true) ∧ x.sym_sect.val[(recordOf p.reloc).number]? = some u ∧
        UScalar.val u < x.sections.val.length := by
      intro u
      rw [ht]
      cases inside y <;> cases external y <;> cases weak y <;> simp [Option.filter_eq_some_iff]
    obtain ⟨b, hx, run⟩ := bound run
    have hx := MachoLiveRecords.external_is hx
    cases b with
    | false =>
      cases ok_injective run
      refine ⟨a1, did1.weaken ?_⟩
      rintro e ⟨z, at_, h⟩
      cases Option.some.inj (at_.symm.trans hy)
      rcases h with ⟨h, _⟩ | ⟨h1, h2, u, h3, h4, h⟩
      · rw [← hx] at h; cases h
      · exact ⟨u, (from_ u).mpr ⟨h1, h2, h3, h4⟩, h⟩
    | true =>
      obtain ⟨a2, did2⟩ := name_exact l names run
      refine ⟨a1 ++ a2, did1.trans did2 ?_⟩
      rintro e ⟨z, at_, h⟩
      cases Option.some.inj (at_.symm.trans hy)
      rcases h with ⟨_, h⟩ | ⟨h1, h2, u, h3, h4, h⟩
      · exact .inr (h i hi)
      · exact .inl ⟨u, (from_ u).mpr ⟨h1, h2, h3, h4⟩, h⟩

omit [Foreign σ] [Calls σ] in
/-- There is only one addend. -/
theorem _root_.MachoLiveRecords.Explicit.only {relocs : List Info} {d k e e'} (h : Explicit relocs d k e) (h' : Explicit relocs d k e') : e = e' := by
  unfold Explicit at h h'
  cases e with
  | none =>
    cases e' with
    | none => rfl
    | some x => obtain ⟨j, r, place, at_, yes, _⟩ := h'; rw [h j r place at_] at yes; cases yes
  | some x =>
    obtain ⟨j, r, place, at_, yes, index, value⟩ := h
    cases e' with
    | none => rw [h' j r place at_] at yes; cases yes
    | some x' =>
      obtain ⟨j', r', place', at', _, index', value'⟩ := h'
      obtain rfl : j = j' := by omega
      cases Option.some.inj (at_.symm.trans at')
      have v := ok_injective (value.symm.trans value')
      have i : x.index = x'.index := UScalar.eq_of_val_eq (index.trans index'.symm)
      cases x; cases x'; simp_all

/-- **An atom's own records.** Records of 32-bit ARM that tell an address instead of a section are left out. -/
theorem fields_exact (l : Logged marks log) (names : Names g leads called) {x : Object (σ := σ)} {source : bald_macho_input.MachoSection (σ := σ)} {o : Std.U32}
    (wide : x.cputype.val ≠ 12) {s s' : S} {stack stack' : Stack} (run : graph.Graph.fields marks g o x source s stack = ok (s', stack')) :
    ∃ asked, Did log leads (Fields x source o called) asked s s' stack stack' := by
  unfold graph.Graph.fields at run
  obtain ⟨it, hi, run⟩ := bound run
  obtain ⟨relocs, zero, speak⟩ := MachoLiveRecords.starts hi
  have relocs : it.relocs.val = source.relocs.val := by rw [relocs]; simp [alloc.vec.Vec.deref]
  unfold graph.Graph.fields_loop at run
  -- What the records before `n` refer to.
  let Before (n : Nat) (e : Edge) : Prop := ∃ (k : Nat) (r : Info), k < n ∧ source.relocs.val[k]? = some r ∧ carries (speaks x.cputype) r = false ∧
    Field x source o called k r e
  have none_yet : ∀ (j : Nat) r, j+1 = it.next.val → source.relocs.val[j]? = some r → carries (speaks x.cputype) r = false := by
    intro j r h; rw [zero] at h; cases h
  have nothing : Did log leads (Before it.next.val) [] s s stack stack := .nil fun e h => by obtain ⟨k, _, lt, _⟩ := h; rw [zero] at lt; cases lt
  refine PartialLoop.returns (fun y : S × Stack × Records => y.2.2.relocs.val = source.relocs.val ∧ y.2.2.dialect = speaks x.cputype ∧
      (∀ (j : Nat) r, j+1 = y.2.2.next.val → source.relocs.val[j]? = some r → carries (speaks x.cputype) r = false) ∧
      ∃ asked, Did log leads (Before y.2.2.next.val) asked s y.1 stack y.2.1)
    (fun y : S × Stack => ∃ asked, Did log leads (Fields x source o called) asked s y.1 stack y.2) ?_
    ⟨relocs, speak, none_yet, [], nothing⟩ run
  clear run hi relocs zero speak none_yet nothing
  rintro ⟨s1, st1, it⟩ y ⟨relocs, speak, start, a1, did⟩ step
  dsimp only at relocs speak start did step
  unfold graph.Graph.fields_loop.body at step
  obtain ⟨⟨p, it'⟩, hn, step⟩ := bound step
  obtain ⟨given, relocs', speak'⟩ := MachoLiveRecords.next_exact (by rw [relocs, speak]; exact start) hn
  simp only [uncurry] at step
  cases p with
  | none =>
    cases ok_injective step
    refine ⟨a1, did.weaken ?_⟩
    rintro e ⟨k, r, at_, whole, h⟩
    refine ⟨k, r, Nat.lt_of_not_le fun ge => ?_, at_, whole, h⟩
    have := given k r ge (by rw [relocs]; exact at_)
    rw [speak, whole] at this
    cases this
  | some p =>
    obtain ⟨⟨after, here, whole, skipped, addend⟩, next⟩ := given
    rw [relocs, speak] at skipped addend
    rw [relocs] at here
    rw [speak] at whole
    -- What is left to do for this record, however the step ends.
    have finish : ∀ s2 st2 a2, Did log leads (Field x source o called p.index.val p.reloc) a2 s1 s2 st1 st2 → 
        it'.relocs.val = source.relocs.val ∧ it'.dialect = speaks x.cputype ∧
        (∀ (j : Nat) r, j+1 = it'.next.val → source.relocs.val[j]? = some r → carries (speaks x.cputype) r = false) ∧
        ∃ asked, Did log leads (Before it'.next.val) asked s s2 stack st2 := by
      intro s2 st2 a2 did2
      refine ⟨by rw [relocs', relocs], by rw [speak', speak], fun j r h at_ => ?_, a1 ++ a2, did.trans did2 ?_⟩
      · obtain rfl : j = p.index.val := by omega
        cases Option.some.inj (here.symm.trans at_)
        exact whole
      · rintro e ⟨k, r, lt, at_, plain, h⟩
        rcases Nat.lt_or_ge k it.next.val with old | ge
        · exact .inl ⟨k, r, old, at_, plain, h⟩
        rcases Nat.lt_or_ge k p.index.val with early | late
        · rw [skipped k r ge early at_] at plain; cases plain
        obtain rfl : k = p.index.val := by omega
        cases Option.some.inj (here.symm.trans at_)
        exact .inr h
    obtain ⟨b, hb, step⟩ := bound step
    have hb := MachoLiveRecords.extern_is hb
    cases b with
    | true =>
      obtain ⟨⟨s2, st2⟩, turn, step⟩ := bound step
      cases ok_injective step
      obtain ⟨a2, did2⟩ := symbol_exact l names turn
      refine finish _ _ a2 (did2.weaken fun e h => ?_)
      cases h with
      | section_ h => rw [← hb] at h; cases h
      | own _ at_ defined_ alone home known => exact ⟨_, at_, .inr ⟨defined_, alone, _, home, known, .inl rfl⟩⟩
      | literal _ at_ defined_ alone home known place addend' next =>
        refine ⟨_, at_, .inr ⟨defined_, alone, _, home, known, .inr ⟨_, ?_, rfl⟩⟩⟩
        rw [← next, UScalar.eq_of_val_eq place, addend'.only addend]
        rfl
      | «name» _ at_ others is => exact ⟨_, at_, .inl ⟨others, fun i hi => by rw [UScalar.eq_of_val_eq (hi.trans is.symm)]⟩⟩
    | false =>
      -- The record names a section.
      have plain : ∀ {r : ControlFlow (S × Stack × Records) (S × Stack)}, (do
          let i6 ← bald_macho_types.RelocationInfo.symbolnum p.reloc
          let o2 ← bald_macho_ids.InputSectionId.from_macho_ordinal i6
          match o2 with
          | none => ok (ControlFlow.cont (s1, st1, it'))
          | some «section» =>
            let i7 ← bald_macho_ids.InputSectionId.index «section»
            let i8 := alloc.vec.Vec.len x.sections
            if i7 < i8 then do
              let ai ← bald_macho_ids.AtomId.new o «section»
              let (marks1, stack1) ← graph.push marks s1 st1 ai
              ok (ControlFlow.cont (marks1, stack1, it'))
            else ok (ControlFlow.cont (s1, st1, it'))) = ok r → ∃ s2 st2 a2, r = .cont (s2, st2, it') ∧
              Did log leads (Field x source o called p.index.val p.reloc) a2 s1 s2 st1 st2 := by
        intro r step
        obtain ⟨i, hi, step⟩ := bound step
        have hi := MachoLiveRecords.number_is hi
        obtain ⟨n, hn, step⟩ := bound step
        rcases ordinal hn with ⟨zero, rfl⟩ | ⟨t, rfl, is⟩
        · cases ok_injective step
          refine ⟨_, _, [], rfl, .nil fun e h => ?_⟩
          cases h with
          | section_ _ is => omega
          | own h => rw [← hb] at h; cases h
          | literal h => rw [← hb] at h; cases h
          | «name» h => rw [← hb] at h; cases h
        · simp only [bald_macho_ids.InputSectionId.index, bald_macho_ids.AtomId.new, bind_ok] at step
          split at step
          · obtain ⟨⟨s2, st2⟩, pushed, step⟩ := bound step
            cases ok_injective step
            obtain ⟨b, did⟩ := push_exact (leads := leads) l pushed
            refine ⟨_, _, _, rfl, did.weaken fun e h => ?_⟩
            cases h with
            | @section_ u _ is' =>
              have : u = t := UScalar.eq_of_val_eq (by omega)
              rw [this]
            | own h => rw [← hb] at h; cases h
            | literal h => rw [← hb] at h; cases h
            | «name» h => rw [← hb] at h; cases h
          · rename_i ge
            cases ok_injective step
            refine ⟨_, _, [], rfl, .nil fun e h => ?_⟩
            cases h with
            | section_ _ is' known =>
              have ge : ¬UScalar.val t < x.sections.val.length := by simpa using ge
              omega
            | own h => rw [← hb] at h; cases h
            | literal h => rw [← hb] at h; cases h
            | «name» h => rw [← hb] at h; cases h
      simp only [Bool.false_eq_true, ite_false] at step
      split at step
      · rename_i arm
        exact (wide (by rw [arm]; simp [bald_macho_types.CPU_TYPE_ARM])).elim
      · obtain ⟨s2, st2, a2, rfl, did2⟩ := plain step
        exact finish _ _ a2 did2

/-! ## Unwind records -/

theorem next_slice {α : Type} {it it' : core.slice.iter.Iter α} {o} (h : core.slice.iter.IteratorSliceIter.next it = ok (o, it')) :
    it.slice.val[it.i]? = o ∧ (o ≠ none → it' = ⟨it.slice, it.i+1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · cases ok_injective h; exact ⟨List.getElem?_eq_getElem _, fun _ => rfl⟩
  next ge => cases ok_injective h; exact ⟨List.getElem?_eq_none (by simpa using ge), fun h => (h rfl).elim⟩

/-- A loop over a slice does all that its steps do. -/
theorem slice_loop {α : Type} {body : core.slice.iter.Iter α × S × Stack → Result (ControlFlow (core.slice.iter.Iter α × S × Stack) (S × Stack))}
    {list : Slice α} (of : α → Edge → Prop)
    (each : ∀ it s st y, body (it, s, st) = ok y → ∃ o it', core.slice.iter.IteratorSliceIter.next it = ok (o, it') ∧ match o with
      | none => y = .done (s, st)
      | some a => ∃ s' st' asked, y = .cont (it', s', st') ∧ Did log leads (of a) asked s s' st st')
    {s s' : S} {stack stack' : Stack} (run : loop body (⟨list, 0⟩, s, stack) = ok (s', stack')) :
    ∃ asked, Did log leads (fun e => ∃ a ∈ list.val, of a e) asked s s' stack stack' := by
  refine PartialLoop.returns (fun x : core.slice.iter.Iter α × S × Stack => x.1.slice = list ∧
      ∃ asked, Did log leads (fun e => ∃ (j : Nat) (a : α), j < x.1.i ∧ list.val[j]? = some a ∧ of a e) asked s x.2.1 stack x.2.2)
    (fun y : S × Stack => ∃ asked, Did log leads (fun e => ∃ a ∈ list.val, of a e) asked s y.1 stack y.2) ?_
    ⟨rfl, [], .nil fun e h => by obtain ⟨j, _, lt, _⟩ := h; exact Nat.not_lt_zero j lt⟩ run
  rintro ⟨it, s1, st1⟩ y ⟨same, a1, did⟩ step
  dsimp only at same did
  obtain ⟨o, it', hn, now⟩ := each _ _ _ _ step
  obtain ⟨at_, next⟩ := next_slice hn
  rw [same] at at_
  cases o with
  | none =>
    subst now
    refine ⟨a1, did.weaken ?_⟩
    rintro e ⟨a, mem, h⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
    exact ⟨j, a, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_none_iff.mp at_), hj, h⟩
  | some a =>
    obtain ⟨s2, st2, a2, rfl, did2⟩ := now
    cases next (by simp)
    refine ⟨same, a1 ++ a2, did.trans did2 ?_⟩
    rintro e ⟨j, b, lt, hj, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact .inl ⟨j, b, lt, hj, h⟩
    · cases Option.some.inj (hj.symm.trans at_)
      exact .inr h

/-- What the records of an unwind table refer to: the names of personality functions. Whatever is in the object itself goes with its function. -/
def Tabled (x : Object (σ := σ)) (table : bald_macho_input.MachoSection (σ := σ)) (o : Std.U32) (called : Std.U32 → Std.U32 → Name) (e : Edge) : Prop :=
  ∃ r ∈ table.relocs.val, r.r_address.val % 32 ≠ 0 ∧ (recordOf r).external = true ∧ ∃ y, x.symbols.val[(recordOf r).number]? = some y ∧ external y = true ∧
    ∃ i : Std.U32, i.val = (recordOf r).number ∧ e = .name (called o i)

/-- A record that some frame of the atom has, from place `at_` of the list on. -/
inductive Framed (frames : bald_macho_unwind_graph.NamedEdges) (atom : Ref) : Std.Usize → Info → Prop
  | here {at_ rs next r} (link : bald_macho_unwind_graph.NamedEdges.next frames atom at_ = ok (some (rs, next))) (mem : r ∈ rs.val) : Framed frames atom at_ r
  | later {at_ rs next r} (link : bald_macho_unwind_graph.NamedEdges.next frames atom at_ = ok (some (rs, next))) (more : Framed frames atom next r) :
      Framed frames atom at_ r

/-- What an atom's own records lead to. -/
inductive Refers (g : graph.Graph (σ := σ)) (called : Std.U32 → Std.U32 → Name) (atom : Ref) : Edge → Prop
  /-- The exception table and the personality function of its functions, and the copies in use of what it refers to. -/
  | own {row v n} (at_ : bald_ragged_table.RaggedTable.row g.edges.local (UScalar.cast .Usize atom.object) = ok row)
      (is : row.val[UScalar.val atom.section]? = some v) (mem : n ∈ v.val) : Refers g called atom (.node n)
  | field {x source e} (object : g.objects.val[UScalar.val atom.object]? = some x) (is : x.sections.val[UScalar.val atom.section]? = some source)
      (plain : bald_macho_input.MachoSection.is_section source .EhFrame = ok false) (plain' : bald_macho_input.MachoSection.is_section source .CompactUnwind = ok false)
      (refers : Fields x source atom.object called e) : Refers g called atom e
  | record {x table e} (object : g.objects.val[UScalar.val atom.object]? = some x) (is : x.sections.val[UScalar.val atom.section]? = some table)
      (plain : bald_macho_input.MachoSection.is_section table .EhFrame = ok false) (compact : bald_macho_input.MachoSection.is_section table .CompactUnwind = ok true)
      (refers : Tabled x table atom.object called e) : Refers g called atom e

theorem multiple {a v : Std.I32} (h : a % graph.RECORD = ok v) : v = 0#i32 ↔ a.val % 32 = 0 := by
  have two : (32#i32 : Std.I32).val = 32 := by simp
  rw [graph.RECORD] at h
  obtain ⟨z, one, val, _⟩ := Straight.result (IScalar.rem_bv_spec a (y := 32#i32) (by rw [two]; decide))
  cases ok_injective (h.symm.trans one)
  rw [two] at val
  rw [← Int.dvd_iff_emod_eq_zero, Int.dvd_iff_tmod_eq_zero, ← val]
  exact ⟨fun h => by rw [h]; simp, fun h => IScalar.eq_of_val_eq (by rw [h]; simp)⟩

omit [Calls σ] in
theorem records_exact (l : Logged marks log) (names : Names g leads called) {x : Object (σ := σ)} {table : bald_macho_input.MachoSection (σ := σ)} {o : Std.U32}
    {s s' : S} {stack stack' : Stack} (run : graph.Graph.records marks g o x table s stack = ok (s', stack')) :
    ∃ asked, Did log leads (Tabled x table o called) asked s s' stack stack' := by
  unfold graph.Graph.records at run
  obtain ⟨it, hi, run⟩ := bound run
  cases ok_injective hi
  unfold graph.Graph.records_loop at run
  obtain ⟨asked, did⟩ := slice_loop (log := log) (leads := leads) (fun (r : Info) e => r.r_address.val % 32 ≠ 0 ∧ (recordOf r).external = true ∧
    ∃ y, x.symbols.val[(recordOf r).number]? = some y ∧ external y = true ∧ ∃ i : Std.U32, i.val = (recordOf r).number ∧ e = .name (called o i)) (by
    intro it s st y step
    unfold graph.Graph.records_loop.body at step
    obtain ⟨⟨o', it'⟩, hn, step⟩ := bound step
    refine ⟨o', it', hn, ?_⟩
    simp only [uncurry] at step
    cases o' with
    | none => cases ok_injective step; rfl
    | some r =>
      obtain ⟨v, hv, step⟩ := bound step
      have hv := multiple hv
      split at step
      · obtain ⟨b, hb, step⟩ := bound step
        have hb := MachoLiveRecords.extern_is hb
        cases b with
        | false => cases ok_injective step; exact ⟨_, _, [], rfl, .nil fun e h => by rw [← hb] at h; cases h.2.1⟩
        | true =>
          obtain ⟨i, hi, step⟩ := bound step
          have hi := MachoLiveRecords.number_is hi
          obtain ⟨i', hi', step⟩ := bound step
          cases ok_injective hi'
          obtain ⟨y, hy, step⟩ := bound step
          have hy := get_ok hy
          have num : (UScalar.cast .Usize i : Std.Usize).val = (recordOf r).number := by rw [← hi]; simp
          rw [num] at hy
          have hy : x.symbols.val[(recordOf r).number]? = y := by simpa [alloc.vec.Vec.deref] using hy
          obtain ⟨b, hx, step⟩ := bound step
          cases b with
          | true =>
            obtain ⟨⟨s2, st2⟩, turn, step⟩ := bound step
            cases ok_injective step
            obtain ⟨asked, did⟩ := target_exact (called := called) l names turn
            refine ⟨_, _, asked, rfl, did.weaken ?_⟩
            rintro e ⟨_, symbolic, y, at_, others, i, is, rfl⟩
            exact .name symbolic at_ others is
          | false =>
            cases ok_injective step
            refine ⟨_, _, [], rfl, .nil ?_⟩
            rintro e ⟨_, _, y', at_, others, _⟩
            rw [hy] at at_
            subst at_
            have := MachoLiveRecords.external_is (y := y') hx
            rw [others] at this
            cases this
      · rename_i zero
        cases ok_injective step
        exact ⟨_, _, [], rfl, .nil fun e h => h.1 (hv.mp (IScalar.eq_of_val_eq (by simpa using zero)))⟩) run
  refine ⟨asked, did.weaken ?_⟩
  rintro e ⟨r, mem, h⟩
  exact ⟨r, by simpa [alloc.vec.Vec.deref] using mem, h⟩

/-- What the frames of a function refer to. -/
def Frames (g : graph.Graph (σ := σ)) (called : Std.U32 → Std.U32 → Name) (atom : Ref) (e : Edge) : Prop :=
  ∃ x first r, g.objects.val[UScalar.val atom.object]? = some x ∧ bald_macho_unwind_graph.NamedEdges.first g.edges.named atom = ok first ∧
    Framed g.edges.named atom first r ∧ Points x atom.object called r e

theorem slice_at {α : Type} {v : Slice α} {i : Std.Usize} {x} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    rw [← ok_injective h]
    simpa using e

omit [Calls σ] in
theorem frames_exact (l : Logged marks log) (names : Names g leads called) {atom : Ref} {s s' : S} {stack stack' : Stack}
    (run : graph.Graph.frames marks g atom s stack = ok (s', stack')) : ∃ asked, Did log leads (Frames g called atom) asked s s' stack stack' := by
  unfold graph.Graph.frames at run
  obtain ⟨start, hf, run⟩ := bound run
  unfold graph.Graph.frames_loop0 at run
  let Rest (at_ : Std.Usize) (e : Edge) : Prop :=
    ∃ x r, g.objects.val[UScalar.val atom.object]? = some x ∧ Framed g.edges.named atom at_ r ∧ Points x atom.object called r e
  suffices ∃ asked, Did log leads (Rest start) asked s s' stack stack' by
    obtain ⟨asked, did⟩ := this
    refine ⟨asked, did.weaken ?_⟩
    rintro e ⟨x, first, r, object, hf', framed, points⟩
    cases ok_injective (hf.symm.trans hf')
    exact ⟨x, r, object, framed, points⟩
  refine PartialLoop.returns (fun y : Std.Usize × S × Stack => ∃ asked before, Did log leads before asked s y.2.1 stack y.2.2 ∧
      ∀ e, Rest start e → before e ∨ Rest y.1 e)
    (fun y : S × Stack => ∃ asked, Did log leads (Rest start) asked s y.1 stack y.2) ?_
    ⟨[], fun _ => False, .nil fun _ => id, fun e h => .inr h⟩ run
  rintro ⟨at_, s1, st1⟩ y ⟨a1, before, did, all⟩ step
  dsimp only at did all
  unfold graph.Graph.frames_loop0.body at step
  obtain ⟨o, ho, step⟩ := bound step
  cases o with
  | none =>
    cases ok_injective step
    refine ⟨a1, did.weaken fun e h => (all e h).resolve_right ?_⟩
    rintro ⟨x, r, _, framed, _⟩
    cases framed with
    | here link => rw [ho] at link; cases ok_injective link
    | later link => rw [ho] at link; cases ok_injective link
  | some p =>
    obtain ⟨rs, next⟩ := p
    simp only [bald_macho_ids.AtomId.impl.object, bald_macho_ids.ObjectId.index, bind_ok] at step
    obtain ⟨x, hx, step⟩ := bound step
    have hx := slice_at hx
    have hx : g.objects.val[UScalar.val atom.object]? = some x := by simpa using hx
    obtain ⟨it, hi, step⟩ := bound step
    cases ok_injective hi
    obtain ⟨⟨s2, st2⟩, turn, step⟩ := bound step
    cases ok_injective step
    unfold graph.Graph.frames_loop0_loop0 at turn
    obtain ⟨a2, did2⟩ := slice_loop (log := log) (leads := leads) (fun (r : Info) e => Points x atom.object called r e) (by
      intro it s st y step
      unfold graph.Graph.frames_loop0_loop0.body at step
      obtain ⟨⟨o', it'⟩, hn, step⟩ := bound step
      refine ⟨o', it', hn, ?_⟩
      simp only [uncurry] at step
      cases o' with
      | none => cases ok_injective step; rfl
      | some r =>
        simp only [bald_macho_ids.AtomId.impl.object, bind_ok] at step
        obtain ⟨⟨s2, st2⟩, turn, step⟩ := bound step
        cases ok_injective step
        obtain ⟨asked, did⟩ := target_exact (called := called) l names turn
        exact ⟨_, _, asked, rfl, did⟩) turn
    refine ⟨a1 ++ a2, _, did.trans did2 (fun e h => h), fun e h => ?_⟩
    rcases all e h with h | ⟨x', r, object, framed, points⟩
    · exact .inl (.inl h)
    cases Option.some.inj (hx.symm.trans object)
    cases framed with
    | here link mem => rw [ho] at link; cases ok_injective link; exact .inl (.inr ⟨r, mem, points⟩)
    | later link more => rw [ho] at link; cases ok_injective link; exact .inr ⟨x, r, hx, more, points⟩

/-- Objects of 32-bit ARM have records of another kind. -/
def Wide (g : graph.Graph (σ := σ)) : Prop := ∀ x ∈ g.objects.val, x.cputype.val ≠ 12

theorem refer_exact (l : Logged marks log) (names : Names g leads called) (wide : Wide g) {atom : Ref} {s s' : S} {stack stack' : Stack}
    (run : graph.Graph.refer marks g atom s stack = ok (s', stack')) : ∃ asked, Did log leads (Refers g called atom) asked s s' stack stack' := by
  unfold graph.Graph.refer at run
  simp only [bald_macho_ids.AtomId.impl.object, bald_macho_ids.AtomId.impl.section, bald_macho_ids.ObjectId.index, bald_macho_ids.InputSectionId.index, bind_ok] at run
  obtain ⟨row, hrow, run⟩ := bound run
  obtain ⟨v, hv, run⟩ := bound run
  have hv := slice_at hv
  have hv : row.val[UScalar.val atom.section]? = some v := by simpa using hv
  obtain ⟨it, hi, run⟩ := bound run
  cases ok_injective hi
  obtain ⟨⟨s1, st1⟩, pushes, run⟩ := bound run
  obtain ⟨x, hx, run⟩ := bound run
  have hx := slice_at hx
  have hx : g.objects.val[UScalar.val atom.object]? = some x := by simpa using hx
  obtain ⟨source, hs, run⟩ := bound run
  have hs := index_ok hs
  have hs : x.sections.val[UScalar.val atom.section]? = some source := by simpa using hs
  unfold graph.Graph.refer_loop at pushes
  obtain ⟨a1, did1⟩ := slice_loop (log := log) (leads := leads) (fun (n : Ref) e => e = .node n) (by
    intro it s st y step
    unfold graph.Graph.refer_loop.body at step
    obtain ⟨⟨o', it'⟩, hn, step⟩ := bound step
    refine ⟨o', it', hn, ?_⟩
    simp only [uncurry] at step
    cases o' with
    | none => cases ok_injective step; rfl
    | some n =>
      obtain ⟨⟨s2, st2⟩, pushed, step⟩ := bound step
      cases ok_injective step
      obtain ⟨b, did⟩ := push_exact (leads := leads) l pushed
      exact ⟨_, _, _, rfl, did⟩) pushes
  obtain ⟨eh, he, run⟩ := bound run
  -- One object is at each place, and one section in it.
  have at_ : ∀ {x' source'}, g.objects.val[UScalar.val atom.object]? = some x' → x'.sections.val[UScalar.val atom.section]? = some source' →
      x' = x ∧ source' = source := by
    intro x' source' h h'
    cases Option.some.inj (hx.symm.trans h)
    exact ⟨rfl, Option.some.inj (h'.symm.trans hs)⟩
  have own_ : ∀ {row' v' n}, bald_ragged_table.RaggedTable.row g.edges.local (UScalar.cast .Usize atom.object) = ok row' →
      row'.val[UScalar.val atom.section]? = some v' → n ∈ v'.val → ∃ a ∈ (alloc.vec.Vec.deref v).val, (.node n : Edge) = .node a := by
    intro row' v' n h h' mem
    cases ok_injective (hrow.symm.trans h)
    cases Option.some.inj (hv.symm.trans h')
    exact ⟨n, by simpa [alloc.vec.Vec.deref] using mem, rfl⟩
  cases eh with
  | true =>
    cases ok_injective run
    refine ⟨a1, did1.weaken fun e h => ?_⟩
    cases h with
    | own h h' mem => exact own_ h h' mem
    | field h h' plain => obtain ⟨rfl, rfl⟩ := at_ h h'; rw [he] at plain; cases ok_injective plain
    | record h h' plain => obtain ⟨rfl, rfl⟩ := at_ h h'; rw [he] at plain; cases ok_injective plain
  | false =>
    obtain ⟨cu, hc, run⟩ := bound run
    cases cu with
    | true =>
      obtain ⟨a2, did2⟩ := records_exact l names run
      refine ⟨a1 ++ a2, did1.trans did2 fun e h => ?_⟩
      cases h with
      | own h h' mem => exact .inl (own_ h h' mem)
      | field h h' _ plain => obtain ⟨rfl, rfl⟩ := at_ h h'; rw [hc] at plain; cases ok_injective plain
      | record h h' _ _ refers => obtain ⟨rfl, rfl⟩ := at_ h h'; exact .inr refers
    | false =>
      obtain ⟨a2, did2⟩ := fields_exact l names (wide x (List.mem_of_getElem? hx)) run
      refine ⟨a1 ++ a2, did1.trans did2 fun e h => ?_⟩
      cases h with
      | own h h' mem => exact .inl (own_ h h' mem)
      | field h h' _ _ refers => obtain ⟨rfl, rfl⟩ := at_ h h'; exact .inr refers
      | record h h' _ compact => obtain ⟨rfl, rfl⟩ := at_ h h'; rw [hc] at compact; cases ok_injective compact

/-- **What an atom leads to.** -/
def Leads (g : graph.Graph (σ := σ)) (called : Std.U32 → Std.U32 → Name) (atom : Ref) (e : Edge) : Prop := Refers g called atom e ∨ Frames g called atom e

/-- **A worker asks for all that an atom leads to.** -/
theorem expand_exact (l : Logged marks log) (names : Names g leads called) (wide : Wide g) {atom : Ref} {s s' : S} {stack stack' : Stack}
    (run : graph.Graph.expand marks g atom s stack = ok (s', stack')) : ∃ asked, Did log leads (Leads g called atom) asked s s' stack stack' := by
  unfold graph.Graph.expand at run
  obtain ⟨⟨s1, st1⟩, one, run⟩ := bound run
  obtain ⟨a1, did1⟩ := refer_exact l names wide one
  obtain ⟨a2, did2⟩ := frames_exact l names run
  exact ⟨a1 ++ a2, did1.trans did2 fun _ h => h⟩

#print axioms refer_exact
#print axioms expand_exact
end MachoLiveStep
