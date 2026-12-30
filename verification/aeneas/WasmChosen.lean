import WasmFirsts
import WasmActive
import WasmRows
import WasmWins

/-! What the proofs about selection say together: Bald's table of definitions is what the Lean linker chose. The replay's side is
`WasmReplay.Setting.Found`, which speaks of files. The rest of Bald speaks of objects, first in the order in which it read them and then in
wasm-ld's. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution
open WasmWinner (Each Object Row row Records Native Counts definers force strength KeepsFirst Named Typed symbol? winner_right)
open WasmGroups (Place groupedOf Grouped lostOf members Tidy Marked Same Settled Has)
open WasmReorder (Syms symsOf callsOf Call plain)
open WasmReplay (Setting groupsOf isGlobal isDefinition Ended)
namespace WasmChosen
set_option linter.unusedSectionVars false
-- The overflow modes differ in some steps.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [bald_wasm_archive_rounds.Foreign σ] [bald_wasm_archive_rounds.Calls σ]

/-- The same name in Bald and in Lean, which reads each byte as a letter. -/
def Spelled (z : Str) (n : String) : Prop := n = CoreLink.ofLetters (z.val.map (·.val))

theorem Spelled.name {z : Str} {a b : String} (h : Spelled z a) (k : Spelled z b) : a = b := h.trans k.symm

theorem Spelled.bytes {y z : Str} {a : String} (h : Spelled y a) (k : Spelled z a) : y = z := by
  have small : ∀ x : Str, ∀ c ∈ x.val.map (·.val), c < 256 := by
    intro x c m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    exact b.hBounds
  have e : y.val.map (·.val) = z.val.map (·.val) := by
    rw [← CoreLink.letters_exact (small y),← CoreLink.letters_exact (small z)]
    exact congrArg CoreLink.letters (Eq.trans (Eq.symm h) k)
  exact (Slice.eq_iff ..).mpr (List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) e)

/-- Bald marks a variable as thread-local if its segment is, also where the file doesn't. The other flags are those of the file. -/
def SameFlags (a b : Nat) : Prop := ∀ m, m &&& 0x100 = 0 → a &&& m = b &&& m

theorem SameFlags.binding {a b : Nat} (h : SameFlags a b) : a &&& 3 = b &&& 3 := h 3 rfl

/-- The part of an object that a COMDAT group can hold for a symbol. -/
def placeOf (o : Object) (s : WasmWinner.Symbol) : Option Place :=
  if s.flags.val &&& 0x10 ≠ 0 then none
  else if s.kind.val = 4 then some (.Tag,s.index.val-o.tag_imports.val.length)
  else if s.flags.val &&& 3 = 3 ∨ s.flags.val &&& 0x200 ≠ 0 then none
  else match s.kind.val with
    | 0 => some (.Function,s.index.val-o.imports.val.length)
    | 1 => some (.Data,s.index.val)
    | 2 => some (.Global,s.index.val-o.globals.val.length)
    | _ => none

/-- A definition is after the imports of its kind, and it is there. The reader of objects checks that. -/
structure Owned (o : Object) (s : WasmWinner.Symbol) : Prop where
  functions : (placeOf o s).isSome = true → s.kind.val = 0 → o.imports.val.length ≤ s.index.val
  globals : (placeOf o s).isSome = true → s.kind.val = 2 → o.globals.val.length ≤ s.index.val
  tags : (placeOf o s).isSome = true → s.kind.val = 4 → o.tag_imports.val.length ≤ s.index.val
  there : ∀ p, placeOf o s = some p → (lostOf o p).isSome = true

theorem bits {x m : Std.U32} : (x &&& m).val = x.val &&& m.val := by simp

theorem flag_is {x m : Std.U32} : (x &&& m != 0#u32) = decide (x.val &&& m.val ≠ 0) := by
  by_cases h : x &&& m = 0#u32
  · have : x.val &&& m.val = 0 := by rw [← bits,h]; rfl
    simp [h,this]
  · have : x.val &&& m.val ≠ 0 := fun c => h (UScalar.eq_of_val_eq (bits.trans c))
    simp [h,this]

theorem undefined_is {s : WasmWinner.Symbol} : bald_wasm_object.object.Symbol.undefined s = ok (decide (s.flags.val &&& 0x10 ≠ 0)) := by
  unfold bald_wasm_object.object.Symbol.undefined
  exact ParseRun.bind_ok.mpr ⟨_,rfl,congrArg ok (flag_is (m := 16#u32))⟩

theorem absolute_is {s : WasmWinner.Symbol} : bald_wasm_object.object.Symbol.absolute s = ok (decide (s.flags.val &&& 0x200 ≠ 0)) := by
  unfold bald_wasm_object.object.Symbol.absolute
  exact ParseRun.bind_ok.mpr ⟨_,rfl,congrArg ok (flag_is (m := 512#u32))⟩

theorem common_is {s : WasmWinner.Symbol} : bald_wasm_object.object.Symbol.common s = ok (decide (s.flags.val &&& 3 = 3)) := by
  unfold bald_wasm_object.object.Symbol.common
  refine ParseRun.bind_ok.mpr ⟨_,rfl,congrArg ok (Bool.eq_iff_iff.mpr ?_)⟩
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact WasmWinner.low_bits (n := 3#u32)

theorem index_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize]
  split
  · rename_i none_
    have : v.val[i.val]? = none := none_
    rw [h] at this; cases this
  · rename_i seen_
    have : v.val[i.val]? = some _ := seen_
    exact congrArg ok (Option.some.inj (this.symm.trans h))

/-- The chunk of a definition that is not a tag. -/
theorem groupable_is {o : Object} {s : WasmWinner.Symbol} (own : Owned o s) (some_ : o.comdats.val ≠ []) (tag : s.kind.val ≠ 4) :
    ∃ c, bald_wasm_object.object.Object.groupable o s = ok c ∧ (placeOf o s = none → c = none) ∧
      ∀ p, placeOf o s = some p → ∃ ch, c = some ch ∧ lostOf o p = some ch.discarded ∧ groupedOf o p = some ch.grouped := by
  have empty_ : alloc.vec.Vec.is_empty o.comdats = ok false := by
    simp only [alloc.vec.Vec.is_empty]
    exact congrArg ok (by simpa using some_)
  have get : ∀ {l : List bald_wasm_object.object.Chunk} {n : Nat}, (l[n]?.map (·.discarded)).isSome = true → ∃ c, l[n]? = some c := by
    intro l n h; cases e : l[n]? with | none => rw [e] at h; cases h | some c => exact ⟨c,rfl⟩
  have place_ : placeOf o s = if s.flags.val &&& 0x10 ≠ 0 then none else if s.flags.val &&& 3 = 3 ∨ s.flags.val &&& 0x200 ≠ 0 then none
    else match s.kind.val with
      | 0 => some (.Function,s.index.val-o.imports.val.length)
      | 1 => some (.Data,s.index.val)
      | 2 => some (.Global,s.index.val-o.globals.val.length)
      | _ => none := by unfold placeOf; rw [ite_eq_right tag]
  have minus : ∀ {x y : Std.Usize}, y.val ≤ x.val → ∃ w, (x - y = ok w ∧ Std.Usize.wrapping_sub x y = w) ∧ w.val = x.val-y.val := by
    intro x y le
    obtain ⟨w,e,v,n⟩ := Straight.minusSize x y le
    exact ⟨w,⟨e,v⟩,n⟩
  have cast_ : (UScalar.cast .Usize s.index : Std.Usize).val = s.index.val := ParseRun.widened _
  unfold bald_wasm_object.object.Object.groupable
  rw [empty_]
  by_cases u : s.flags.val &&& 0x10 ≠ 0
  · exact ⟨none,by simp [undefined_is,u],fun _ => rfl,fun p h => by rw [place_,ite_eq_left u] at h; cases h⟩
  by_cases c : s.flags.val &&& 3 = 3
  · exact ⟨none,by simp [undefined_is,common_is,u,c],fun _ => rfl,fun p h => by rw [place_,ite_eq_right u,ite_eq_left (.inl c)] at h; cases h⟩
  by_cases a : s.flags.val &&& 0x200 ≠ 0
  · exact ⟨none,by simp [undefined_is,common_is,absolute_is,u,c,a],fun _ => rfl,fun p h => by rw [place_,ite_eq_right u,ite_eq_left (.inr a)] at h; cases h⟩
  have place' := place_
  rw [ite_eq_right u,ite_eq_right (fun h => h.elim c a)] at place'
  have head : ∀ {k : Result (Option bald_wasm_object.object.Chunk)}, (do
      let b1 ← bald_wasm_object.object.Symbol.undefined s
      if b1 then ok none else do
        let b2 ← bald_wasm_object.object.Symbol.common s
        if b2 then ok none else do
          let b3 ← bald_wasm_object.object.Symbol.absolute s
          if b3 then ok none else k) = k := by
    intro k; simp [undefined_is,common_is,absolute_is,u,c,a]
  rw [head]
  by_cases k0 : s.kind = 0#u8
  · have k : s.kind.val = 0 := by rw [k0]; rfl
    rw [k] at place'
    obtain ⟨w,⟨w1,w2⟩,w3⟩ := minus (x := UScalar.cast .Usize s.index) (y := alloc.vec.Vec.len o.imports) (by rw [cast_]; exact own.functions (by rw [place']; rfl) k)
    have w4 : w.val = s.index.val-o.imports.val.length := by rw [w3,cast_]; rfl
    obtain ⟨ch,hc⟩ := get (own.there _ place')
    refine ⟨some ch,?_,by rw [place']; simp,fun p h => ⟨ch,rfl,by rw [place'] at h; cases h; exact ⟨congrArg (Option.map fun c : bald_wasm_object.object.Chunk => c.discarded) hc,congrArg (Option.map fun c : bald_wasm_object.object.Chunk => c.grouped) hc⟩⟩⟩
    simp only [k0]
    have := index_ok (v := o.code) (i := w) (x := ch) (by rw [w4]; exact hc)
    exact ParseRun.bind_ok.mpr ⟨false,rfl,ParseRun.bind_ok.mpr ⟨_,rfl,ParseRun.bind_ok.mpr ⟨w,(by first | exact w1 | exact congrArg ok w2),ParseRun.bind_ok.mpr ⟨ch,this,rfl⟩⟩⟩⟩
  by_cases k1 : s.kind = 1#u8
  · have k : s.kind.val = 1 := by rw [k1]; rfl
    rw [k] at place'
    obtain ⟨ch,hc⟩ := get (own.there _ place')
    refine ⟨some ch,?_,by rw [place']; simp,fun p h => ⟨ch,rfl,by rw [place'] at h; cases h; exact ⟨congrArg (Option.map fun c : bald_wasm_object.object.Chunk => c.discarded) hc,congrArg (Option.map fun c : bald_wasm_object.object.Chunk => c.grouped) hc⟩⟩⟩
    simp only [k1]
    have := index_ok (v := o.data) (i := UScalar.cast .Usize s.index) (x := ch) (by rw [cast_]; exact hc)
    exact ParseRun.bind_ok.mpr ⟨false,rfl,ParseRun.bind_ok.mpr ⟨_,rfl,ParseRun.bind_ok.mpr ⟨ch,this,rfl⟩⟩⟩
  by_cases k2 : s.kind = 2#u8
  · have k : s.kind.val = 2 := by rw [k2]; rfl
    rw [k] at place'
    obtain ⟨w,⟨w1,w2⟩,w3⟩ := minus (x := UScalar.cast .Usize s.index) (y := alloc.vec.Vec.len o.globals) (by rw [cast_]; exact own.globals (by rw [place']; rfl) k)
    have w4 : w.val = s.index.val-o.globals.val.length := by rw [w3,cast_]; rfl
    obtain ⟨ch,hc⟩ := get (own.there _ place')
    refine ⟨some ch,?_,by rw [place']; simp,fun p h => ⟨ch,rfl,by rw [place'] at h; cases h; exact ⟨congrArg (Option.map fun c : bald_wasm_object.object.Chunk => c.discarded) hc,congrArg (Option.map fun c : bald_wasm_object.object.Chunk => c.grouped) hc⟩⟩⟩
    simp only [k2]
    have := index_ok (v := o.defined_globals) (i := w) (x := ch) (by rw [w4]; exact hc)
    exact ParseRun.bind_ok.mpr ⟨false,rfl,ParseRun.bind_ok.mpr ⟨_,rfl,ParseRun.bind_ok.mpr ⟨w,(by first | exact w1 | exact congrArg ok w2),ParseRun.bind_ok.mpr ⟨ch,this,rfl⟩⟩⟩⟩
  · have other : ∀ n : Std.U8, s.kind ≠ n → s.kind.val ≠ n.val := fun n h e => h (UScalar.eq_of_val_eq e)
    have n0 := other _ k0
    have n1 := other _ k1
    have n2 := other _ k2
    have nothing : placeOf o s = none := by
      rw [place']
      split <;> first | rfl | (rename_i e; first | exact absurd e n0 | exact absurd e n1 | exact absurd e n2)
    refine ⟨none,?_,fun _ => rfl,fun p h => by rw [nothing] at h; cases h⟩
    refine ParseRun.bind_ok.mpr ⟨false,rfl,?_⟩
    simp only [Bool.false_eq_true,ite_false]
    split
    · exact absurd (by assumption) k0
    · exact absurd (by assumption) k1
    · exact absurd (by assumption) k2
    · rfl

/-- **When Bald takes a definition for discarded.** -/
theorem discarded_is {o : Object} {s : WasmWinner.Symbol} (own : Owned o s) (some_ : o.comdats.val ≠ []) :
    ∃ b, bald_wasm_object.object.Object.discarded o s = ok b ∧ (b = true ↔ ∃ p, placeOf o s = some p ∧ lostOf o p = some true) := by
  have empty_ : alloc.vec.Vec.is_empty o.comdats = ok false := by
    simp only [alloc.vec.Vec.is_empty]
    exact congrArg ok (by simpa using some_)
  unfold bald_wasm_object.object.Object.discarded
  by_cases tag : s.kind = 4#u8
  · have k : s.kind.val = 4 := by rw [tag]; rfl
    simp only [tag]
    by_cases u : s.flags.val &&& 0x10 ≠ 0
    · have place_ : placeOf o s = none := by unfold placeOf; rw [ite_eq_left u]
      have run : bald_wasm_object.object.Object.groupable o s = ok none := by
        unfold bald_wasm_object.object.Object.groupable
        rw [empty_,undefined_is,decide_eq_true u]
        exact ParseRun.bind_ok.mpr ⟨_,rfl,ParseRun.bind_ok.mpr ⟨_,rfl,rfl⟩⟩
      refine ⟨false,?_,by rw [place_]; simp⟩
      refine ParseRun.bind_ok.mpr ⟨false,empty_,ParseRun.bind_ok.mpr ⟨true,by rw [undefined_is,decide_eq_true u],ParseRun.bind_ok.mpr ⟨none,run,rfl⟩⟩⟩
    · have place_ : placeOf o s = some (.Tag,s.index.val-o.tag_imports.val.length) := by unfold placeOf; rw [ite_eq_right u,ite_eq_left k]
      obtain ⟨w,w1,w2,w3⟩ := Straight.minusSize (UScalar.cast .Usize s.index) (alloc.vec.Vec.len o.tag_imports)
        (by rw [show (UScalar.cast .Usize s.index : Std.Usize).val = s.index.val from ParseRun.widened _]; exact own.tags (by rw [place_]; rfl) k)
      have w4 : w.val = s.index.val-o.tag_imports.val.length := by
        rw [w3,show (UScalar.cast .Usize s.index : Std.Usize).val = s.index.val from ParseRun.widened _]; rfl
      have there := own.there _ place_
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp there
      have hb' : o.discarded_tags.val[w.val]? = some b := by rw [w4]; exact hb
      refine ⟨b,?_,?_⟩
      · exact ParseRun.bind_ok.mpr ⟨false,empty_,ParseRun.bind_ok.mpr ⟨false,by rw [undefined_is,decide_eq_false u],
          ParseRun.bind_ok.mpr ⟨_,rfl,ParseRun.bind_ok.mpr ⟨w,(by first | exact w1 | exact congrArg ok w2),index_ok hb'⟩⟩⟩⟩
      · rw [place_]
        constructor
        · rintro rfl; exact ⟨_,rfl,hb⟩
        · rintro ⟨p,h,l⟩; cases h; rw [hb] at l; exact Option.some.inj l
  · have k : s.kind.val ≠ 4 := fun e => tag (UScalar.eq_of_val_eq e)
    obtain ⟨c,run,none_,at_⟩ := groupable_is own some_ k
    split
    · rename_i e; exact absurd e tag
    · cases h : placeOf o s with
      | none =>
        cases none_ h
        exact ⟨false,ParseRun.bind_ok.mpr ⟨none,run,rfl⟩,by simp⟩
      | some p =>
        obtain ⟨ch,rfl,l,_⟩ := at_ p h
        refine ⟨ch.discarded,ParseRun.bind_ok.mpr ⟨_,run,rfl⟩,?_⟩
        constructor
        · intro d; exact ⟨p,rfl,by rw [l,d]⟩
        · rintro ⟨q,h,l'⟩; cases h; rw [l] at l'; exact Option.some.inj l'

/-- An object without COMDAT groups keeps all. -/
theorem nothing_discarded {o : Object} {s : WasmWinner.Symbol} (none_ : o.comdats.val = []) : bald_wasm_object.object.Object.discarded o s = ok false := by
  have empty_ : alloc.vec.Vec.is_empty o.comdats = ok true := by
    simp only [alloc.vec.Vec.is_empty]
    exact congrArg ok (by simpa using none_)
  have run : bald_wasm_object.object.Object.groupable o s = ok none := by
    unfold bald_wasm_object.object.Object.groupable
    exact ParseRun.bind_ok.mpr ⟨true,empty_,rfl⟩
  unfold bald_wasm_object.object.Object.discarded
  split
  · exact ParseRun.bind_ok.mpr ⟨true,empty_,ParseRun.bind_ok.mpr ⟨none,run,rfl⟩⟩
  · exact ParseRun.bind_ok.mpr ⟨none,run,rfl⟩

theorem place_tag {o : Object} {s : WasmWinner.Symbol} {p} (h : placeOf o s = some p) (k : s.kind.val ≠ 4) : p.1 ≠ .Tag := by
  unfold placeOf at h
  repeat' split at h
  all_goals cases h <;> simp_all

/-- **When Bald takes a definition for a member of a group.** It doesn't say so of a tag. -/
theorem grouped_is {o : Object} {s : WasmWinner.Symbol} (own : Owned o s) :
    ∃ b, bald_wasm_object.object.Object.grouped o s = ok b ∧
      (b = true ↔ o.comdats.val ≠ [] ∧ s.kind.val ≠ 4 ∧ ∃ p, placeOf o s = some p ∧ groupedOf o p = some true) := by
  unfold bald_wasm_object.object.Object.grouped
  by_cases none_ : o.comdats.val = []
  · have empty_ : alloc.vec.Vec.is_empty o.comdats = ok true := by
      simp only [alloc.vec.Vec.is_empty]
      exact congrArg ok (by simpa using none_)
    have run : bald_wasm_object.object.Object.groupable o s = ok none := by
      unfold bald_wasm_object.object.Object.groupable
      exact ParseRun.bind_ok.mpr ⟨true,empty_,rfl⟩
    exact ⟨false,ParseRun.bind_ok.mpr ⟨none,run,rfl⟩,by simp [none_]⟩
  by_cases tag : s.kind.val = 4
  · have run : bald_wasm_object.object.Object.groupable o s = ok none := by
      have empty_ : alloc.vec.Vec.is_empty o.comdats = ok false := by
        simp only [alloc.vec.Vec.is_empty]
        exact congrArg ok (by simpa using none_)
      have k : s.kind = 4#u8 := UScalar.eq_of_val_eq tag
      unfold bald_wasm_object.object.Object.groupable
      refine ParseRun.bind_ok.mpr ⟨false,empty_,?_⟩
      simp only [undefined_is,common_is,absolute_is,k]
      repeat' split
      all_goals first
        | rfl
        | (rename_i e; exact absurd (congrArg UScalar.val e) (by decide))
        | (by_cases u : s.flags.val &&& 0x10 = 0 <;> by_cases c : s.flags.val &&& 3 = 3 <;> by_cases a : s.flags.val &&& 0x200 = 0 <;> simp [u,c,a])
    exact ⟨false,ParseRun.bind_ok.mpr ⟨none,run,rfl⟩,by simp [tag]⟩
  · obtain ⟨c,run,no,at_⟩ := groupable_is own none_ tag
    cases h : placeOf o s with
    | none => cases no h; exact ⟨false,ParseRun.bind_ok.mpr ⟨none,run,rfl⟩,by simp⟩
    | some p =>
      obtain ⟨ch,rfl,_,l⟩ := at_ p h
      refine ⟨ch.grouped,ParseRun.bind_ok.mpr ⟨_,run,rfl⟩,fun d => ⟨none_,tag,p,rfl,by rw [l,d]⟩,?_⟩
      rintro ⟨_,_,q,h',l'⟩; cases h'; rw [l] at l'; exact Option.some.inj l'

/-- **Where a symbol leads.** Bald looks up the name of any symbol that other files see. -/
theorem resolve_exact {os : Slice Object} {defs} {r r' : Std.Usize × Std.Usize} {look} (lookup : WasmWinner.Lookup look) (run : link.resolve os defs r = ok r') :
    ∃ s, symbol? os.val (row r) = some s ∧ row r' = if s.flags.val &&& 3 = 2 then row r else (look defs s.«name»).getD (row r) := by
  obtain ⟨r1,r2⟩ := r
  unfold link.resolve at run
  obtain ⟨o,ho,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨s,hs,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨b,local_,run⟩ := ParseRun.bind_ok.mp run
  have local_ : b = true ↔ s.flags.val &&& 3 = 2 := by
    obtain ⟨i,e,local_⟩ := ParseRun.bind_ok.mp local_
    cases ParseRun.same e; cases ParseRun.same local_
    rw [decide_eq_true_eq]; exact WasmWinner.low_bits (n := 2#u32)
  refine ⟨s,by simp [symbol?,row,WasmWinner.index_slice ho,WasmWinner.index_vec hs],?_⟩
  rcases ParseRun.tested run with ⟨y,run⟩ | ⟨n,run⟩
  · rw [ite_eq_left (local_.mp y),← ParseRun.same run]
  · rw [ite_eq_right fun c => n (local_.mpr c)]
    obtain ⟨o1,get_,run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨o2,copy,run⟩ := ParseRun.bind_ok.mp run
    cases ParseRun.same copy
    rw [← ParseRun.same run,lookup.get get_]
    cases o1 <;> rfl

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) : ∀ {x}, x ∈ l → ∃ y ∈ m, R x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,List.mem_cons_self ..,one⟩
    · obtain ⟨y,m,h⟩ := ih mem
      exact ⟨y,List.mem_cons_of_mem _ m,h⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) : ∀ {y}, y ∈ m → ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,List.mem_cons_self ..,one⟩
    · obtain ⟨x,m,h⟩ := ih mem
      exact ⟨x,List.mem_cons_of_mem _ m,h⟩

theorem seen_kind {sy : WasmLink.Symbol} (h : isGlobal sy = true) : sy.kind ≠ .section_ := by
  intro k; simp [isGlobal,k] at h

/-- Bald's object says what its file says, but the symbols of sections have no name there. `WasmChosenSaid` proves it for what the parser returns. -/
structure Stands (file : WasmLink.ObjectFile) (o : Object) : Prop where
  tidy : Tidy o
  symbol : ∀ (i : Nat) sy, file.symbols[i]? = some sy → ∃ s, o.symbols.val[i]? = some s ∧ (sy.kind ≠ .section_ → Spelled s.«name» sy.name) ∧
    SameFlags s.flags.val sy.flags ∧ Owned o s
  groups : List.Forall₂ (fun (c : bald_wasm_object.object.Comdat) d => Spelled c.«name» d.name) o.comdats.val file.comdats
  member : ∀ (i : Nat) sy s, file.symbols[i]? = some sy → o.symbols.val[i]? = some s → isGlobal sy = true → isDefinition sy = true →
    ∀ z, z ∈ groupsOf file sy ↔ ∃ c ∈ o.comdats.val, Spelled c.«name» z ∧ ∃ p, placeOf o s = some p ∧ p ∈ members o c

theorem place_kind {o : Object} {s : WasmWinner.Symbol} {p} (h : placeOf o s = some p) : p.1 ≠ .Custom := by
  unfold placeOf at h
  repeat' split at h
  all_goals cases h <;> simp

theorem place_same {o o' : Object} (h : Same o o') (s : WasmWinner.Symbol) : placeOf o' s = placeOf o s := by rw [h]; rfl

section
variable {g : Setting} {l : WasmLink.Meaning.Link} {parsed listed others : List Nat} {first : List (Nat × Nat)} {os0 os1 : Slice Object} {act : Slice Bool}

/-- **Bald and the Lean linker leave out the same copies.** `b` is the place of the file in the link. -/
theorem kept_is (found : g.Found l parsed listed first) (settled : Settled act.val os0.val os1.val (parsed ++ others))
    (active : ∀ f : Nat, act.val[f]? = some true ↔ f ∈ parsed) (stands : ∀ (f : Nat) o, os0.val[f]? = some o → Stands (g.file f) o)
    (size : os0.val.length = g.w.objects) {b f i : Nat} {o : Object} {s : WasmWinner.Symbol} {sy : WasmLink.Symbol} (hb : parsed[b]? = some f) (ho : os1.val[f]? = some o)
    (hs : o.symbols.val[i]? = some s) (hy : (g.file f).symbols[i]? = some sy) (seen : isGlobal sy = true) (def_ : isDefinition sy = true) :
    bald_wasm_object.object.Object.discarded o s = ok false ↔ ∀ z ∈ groupsOf (g.file f) sy, l.groups[z]? = some b := by
  have lt := (List.getElem?_eq_some_iff.mp hb).1
  have hb' : (parsed ++ others)[b]? = some f := by rw [List.getElem?_append_left lt]; exact hb
  obtain ⟨o0,h0,same_,marked,there,_,lost,groups_,which⟩ := settled.object hb' ((active f).mpr (List.mem_of_getElem? hb)) ho
  have st := stands f o0 h0
  have hs0 : o0.symbols.val[i]? = some s := by rw [same_] at hs; exact hs
  have member := st.member i sy s hy hs0 seen def_
  -- Which file has a group first.
  have hasf : ∀ {z : String} {n : Str} {k e : Nat}, Spelled n z → parsed[k]? = some e → (Has act.val os0.val e n ↔ (g.file e).comdats.any (·.name == z) = true) := by
    intro z n k e spelled he
    have mem_e := List.mem_of_getElem? he
    obtain ⟨x,hx⟩ : ∃ x, os0.val[e]? = some x := ⟨_,List.getElem?_eq_getElem (by rw [size]; exact found.within e mem_e)⟩
    have st := stands e x hx
    rw [List.any_eq_true]
    constructor
    · rintro ⟨_,x',hx',d,m,same⟩
      rw [hx] at hx'; cases hx'
      obtain ⟨d',m',sp⟩ := forall₂_left st.groups m
      exact ⟨d',m',by rw [beq_iff_eq]; exact sp.name (by rw [same]; exact spelled)⟩
    · rintro ⟨d',m',same⟩
      obtain ⟨d,m,sp⟩ := forall₂_right st.groups m'
      rw [beq_iff_eq] at same
      rw [same] at sp
      exact ⟨(active e).mpr mem_e,x,hx,d,m,sp.bytes spelled⟩
  have holder : ∀ {z : String} {c : bald_wasm_object.object.Comdat}, c ∈ o0.comdats.val → Spelled c.«name» z → (lost c.«name» = false ↔ l.groups[z]? = some b) := by
    intro z c mem spelled
    have own : (g.file f).comdats.any (·.name == z) = true := (hasf spelled hb).mp ⟨(active f).mpr (List.mem_of_getElem? hb),o0,h0,c,mem,rfl⟩
    rw [found.groups,List.findIdx?_eq_some_iff_getElem,← Bool.not_eq_true,which c mem]
    constructor
    · intro no
      refine ⟨lt,by rw [(List.getElem?_eq_some_iff.mp hb).2]; exact own,fun k lk yes => no ⟨k,lk,parsed[k]'(by omega),?_,?_⟩⟩
      · rw [List.getElem?_append_left (by omega)]; exact List.getElem?_eq_getElem (by omega)
      · exact (hasf spelled (List.getElem?_eq_getElem (by omega))).mpr yes
    · rintro ⟨_,_,before⟩ ⟨k,lk,e,he,has⟩
      rw [List.getElem?_append_left (by omega)] at he
      have := (hasf spelled he).mp has
      exact before k lk (by rw [(List.getElem?_eq_some_iff.mp he).2]; exact this)
  have mem_o : ∀ {c'}, c' ∈ o.comdats.val ↔ ∃ c ∈ o0.comdats.val, c' = {c with discarded := lost c.«name»} := by
    intro c'; rw [groups_,List.mem_map]; exact ⟨fun ⟨c,m,e⟩ => ⟨c,m,e.symm⟩,fun ⟨c,m,e⟩ => ⟨c,m,e.symm⟩⟩
  have members_ : ∀ c b, members o {c with discarded := b} = members o0 c := by intro c b; rw [same_]; rfl
  by_cases empty_ : o.comdats.val = []
  · rw [nothing_discarded empty_]
    have none0 : o0.comdats.val = [] := by rw [groups_] at empty_; exact List.map_eq_nil_iff.mp empty_
    refine ⟨fun _ z mem => ?_,fun _ => rfl⟩
    obtain ⟨c,m,_⟩ := (member z).mp mem
    rw [none0] at m; cases m
  · obtain ⟨_,hs',_,_,own⟩ := st.symbol i sy hy
    rw [hs0] at hs'; cases hs'
    have place_ := place_same same_ s
    have own' : Owned o s := by
      have e1 : o.imports = o0.imports := by rw [same_]
      have e2 : o.globals = o0.globals := by rw [same_]
      have e3 : o.tag_imports = o0.tag_imports := by rw [same_]
      exact ⟨by rw [place_,e1]; exact own.functions,by rw [place_,e2]; exact own.globals,by rw [place_,e3]; exact own.tags,
        fun p h => there p (place_kind h) (own.there p (by rw [← place_]; exact h))⟩
    obtain ⟨d,run,means⟩ := discarded_is own' empty_
    rw [run]
    constructor
    · intro e z mem
      have e : d = false := by simpa using e
      obtain ⟨c,m,spelled,p,hp,mp⟩ := (member z).mp mem
      refine (holder m spelled).mp ?_
      have := marked.lost _ (mem_o.mpr ⟨c,m,rfl⟩) p (by rw [members_]; exact mp) (place_kind hp)
      cases h : lost c.«name» with
      | false => rfl
      | true =>
        simp only [h] at this
        have := means.mpr ⟨p,by rw [place_]; exact hp,this⟩
        rw [e] at this; cases this
    · intro all
      cases d with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨p,hp,gone⟩ := means.mp rfl
        have hp0 : placeOf o0 s = some p := by rw [← place_]; exact hp
        obtain ⟨c',m',mp⟩ : ∃ c' ∈ o.comdats.val, p ∈ members o c' := by
          refine Classical.byContradiction fun no => marked.rest empty_ p (place_kind hp) (fun c m mp => no ⟨c,m,mp⟩) gone
        have at_ := marked.lost c' m' p mp (place_kind hp)
        obtain ⟨c,m,rfl⟩ := mem_o.mp m'
        rw [members_] at mp
        rw [gone] at at_
        obtain ⟨c2,_,spelled⟩ := forall₂_left st.groups m
        have := (holder m spelled).mpr (all _ ((member _).mpr ⟨c,m,spelled,p,hp0,mp⟩))
        rw [this] at at_; cases at_
/-- The rows that Bald recorded for a file are its global definitions, each with its number. The caller owes this. -/
structure Rows (spell : Nat → String) (names : Nat) (file : WasmLink.ObjectFile) (rows : List WasmReorder.Sym) : Prop where
  of_row : ∀ x ∈ rows, x.definition = true → x.id.val < names ∧ ∃ sy, file.symbols[x.index.val]? = some sy ∧ isGlobal sy = true ∧ isDefinition sy = true ∧ spell x.id.val = sy.name
  to_row : ∀ (i : Nat) sy, file.symbols[i]? = some sy → isGlobal sy = true → isDefinition sy = true → ∃ x ∈ rows, x.definition = true ∧ x.index.val = i ∧ spell x.id.val = sy.name

/-- What else the reader of objects owes. LLVM has no undefined symbols that are local or sections. -/
structure Read (file : WasmLink.ObjectFile) (o : Object) : Prop where
  size : o.symbols.val.length = file.symbols.size
  kinds : ∀ (i : Nat) sy s, file.symbols[i]? = some sy → o.symbols.val[i]? = some s →
    (s.kind.val = 3 ↔ sy.kind = .section_) ∧ (WasmRows.undefined s = true ↔ sy.definition = .undefined) ∧ (sy.definition = .undefined → isGlobal sy = true)
  /-- LLVM puts no tag into a group. -/
  tags : ∀ (i : Nat) sy s, file.symbols[i]? = some sy → o.symbols.val[i]? = some s → s.kind.val = 4 → groupsOf file sy = []
  /-- Nothing is marked as a member of a group yet. -/
  fresh : ∀ p : Place, p.1 ≠ .Custom ∧ p.1 ≠ .Tag → groupedOf o p ≠ some true

/-- **What `record` makes are such rows,** if whoever numbers the names spells them as the replay does. -/
theorem rows_right {N : Type} {P : N → Nat → Str → Prop} {m : N} {spell : Nat → String} {names : Nat} {file : WasmLink.ObjectFile} {o o' : Object} {rows : List WasmReorder.Sym}
    (stands : Stands file o) (read : Read file o) (same_ : Same o o') (spells : ∀ i z, P m i z → i < names ∧ Spelled z (spell i))
    (made : List.Forall₂ (WasmRows.Row P m o') rows (WasmRows.seenOf o')) : Rows spell names file rows := by
  have seen_same : WasmRows.seenOf o' = WasmRows.seenOf o := by rw [same_]; rfl
  rw [seen_same] at made
  -- A symbol in the object and in the file.
  have both : ∀ {i : Nat} {s}, o.symbols.val[i]? = some s → ∃ sy, file.symbols[i]? = some sy ∧ (sy.kind ≠ .section_ → Spelled s.«name» sy.name) ∧
      (WasmRows.undefined s = false → (WasmRows.seen s = true ↔ isGlobal sy = true) ∧ isDefinition sy = true) ∧ (WasmRows.undefined s = true → isDefinition sy = false) := by
    intro i s hs
    have lt : i < file.symbols.size := by rw [← read.size]; exact (List.getElem?_eq_some_iff.mp hs).1
    have hy : file.symbols[i]? = some file.symbols[i] := Array.getElem?_eq_getElem lt
    generalize file.symbols[i] = sy at hy
    obtain ⟨s',hs',sp,flags,_⟩ := stands.symbol i sy hy
    rw [hs] at hs'; cases hs'
    obtain ⟨k,u,_⟩ := read.kinds i sy s hy hs
    refine ⟨sy,hy,sp,fun un => ⟨?_,?_⟩,fun un => ?_⟩
    · unfold WasmRows.seen isGlobal WasmLink.Meaning.Symbol.isLocal
      rw [un,flags.binding]
      simp only [Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_or]
      exact and_congr Iff.rfl (not_congr k)
    · simp only [isDefinition,bne_iff_ne]
      intro c; rw [u.mpr c] at un; cases un
    · simp [isDefinition,u.mp un]
  have in_seen : ∀ {s i}, (s,i) ∈ WasmRows.seenOf o ↔ o.symbols.val[i]? = some s ∧ WasmRows.seen s = true := by
    intro s i
    unfold WasmRows.seenOf
    rw [List.mem_filter,List.mem_zipIdx_iff_getElem?]
  constructor
  · intro x mx d
    obtain ⟨⟨s,i⟩,me,row⟩ := forall₂_left made mx
    obtain ⟨hs,see⟩ := in_seen.mp me
    have un : WasmRows.undefined s = false := by have := row.definition; rw [d] at this; simpa using this.symm
    obtain ⟨sy,hy,sp,known,_⟩ := both hs
    obtain ⟨g1,d1⟩ := known un
    obtain ⟨small,sp'⟩ := spells _ _ row.number
    have index_ : x.index.val = i := row.index
    exact ⟨small,sy,by rw [index_]; exact hy,g1.mp see,d1,sp'.name (sp (seen_kind (g1.mp see)))⟩
  · intro i sy hy seen_ def_
    obtain ⟨s,hs,_⟩ := stands.symbol i sy hy
    obtain ⟨sy',hy',sp,known,not_⟩ := both hs
    rw [hy] at hy'; cases hy'
    have un : WasmRows.undefined s = false := by
      cases h : WasmRows.undefined s with
      | false => rfl
      | true => rw [not_ h] at def_; cases def_
    obtain ⟨x,mx,row⟩ := forall₂_right made (in_seen.mpr ⟨hs,(known un).1.mpr seen_⟩)
    obtain ⟨_,sp'⟩ := spells _ _ row.number
    exact ⟨x,mx,by rw [row.definition]; simp [un],row.index,sp'.name (sp (seen_kind seen_))⟩

theorem forall₂_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} (same_ : ∀ a b, R a b → p a = q b) {l : List α} {k : List β}
    (h : List.Forall₂ R l k) : List.Forall₂ R (l.filter p) (k.filter q) := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ one _ ih =>
    rw [List.filter_cons,List.filter_cons,same_ a b one]
    split
    · exact .cons one ih
    · exact ih

theorem forall₂_through {α β γ : Type} {R : α → β → Prop} {Q : β → γ → Prop} {T : α → γ → Prop} (both : ∀ a b c, R a b → Q b c → T a c) {l : List α} {m : List β}
    (h : List.Forall₂ R l m) : ∀ {k : List γ}, List.Forall₂ Q m k → List.Forall₂ T l k := by
  induction h with
  | nil => intro k h'; cases h'; exact .nil
  | cons one _ ih => intro k h'; cases h' with | cons two rest => exact .cons (both _ _ _ one two) (ih rest)

/-- **The symbols that others see, in the object and in the file,** in pairs and in their order. -/
theorem pairs_right {file : WasmLink.ObjectFile} {o : Object} (stands : Stands file o) (read : Read file o) :
    List.Forall₂ (fun (e : WasmWinner.Symbol × Nat) sy => (o.symbols.val[e.2]? = some e.1 ∧ file.symbols[e.2]? = some sy) ∧ isGlobal sy = true)
      (WasmRows.seenOf o) (WasmReplay.seenOf file) := by
  have pairs : List.Forall₂ (fun (e : WasmWinner.Symbol × Nat) sy => o.symbols.val[e.2]? = some e.1 ∧ file.symbols[e.2]? = some sy) o.symbols.val.zipIdx file.symbols.toList := by
    refine List.forall₂_iff_get.mpr ⟨by simp [read.size],fun i h1 h2 => ?_⟩
    simp at h1 h2
    simp [h1,h2]
  have pairs := forall₂_filter (p := fun e => WasmRows.seen e.1) (q := isGlobal) (by
    rintro ⟨s,i⟩ sy ⟨hs,hy⟩
    simp only at hs hy ⊢
    obtain ⟨s',hs',_,flags,_⟩ := stands.symbol i sy hy
    rw [hs] at hs'; cases hs'
    obtain ⟨k,u,g⟩ := read.kinds i sy s hy hs
    unfold WasmRows.seen
    cases un : WasmRows.undefined s with
    | true => rw [g (u.mp un)]; rfl
    | false =>
      unfold isGlobal WasmLink.Meaning.Symbol.isLocal
      rw [flags.binding,Bool.eq_iff_iff]
      simp only [Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_or]
      exact and_congr Iff.rfl (not_congr k)) pairs
  -- Which ones others see matters below.
  have seen_ : ∀ sy ∈ WasmReplay.seenOf file, isGlobal sy = true := fun sy m => (List.mem_filter.mp m).2
  exact List.forall₂_iff_get.mpr ⟨pairs.length_eq,fun i h1 h2 => ⟨(List.forall₂_iff_get.mp pairs).2 i h1 h2,seen_ _ (List.get_mem ..)⟩⟩

/-- The row that the replay is given. Its translation has a copy of the type. -/
def replayed (x : WasmReorder.Sym) : WasmReplay.Sym := ⟨x.id.val,x.definition,x.weak,x.grouped⟩

/-- **The replay's rows for a file are those of the Lean linker's file** (`Setting.Good.rows`): a row for each symbol that others see, in their
order, with its name, whether it is a definition, weak, and in a COMDAT group. -/
theorem shows_right {N : Type} {P : N → Nat → Str → Prop} {m : N} {spell : Nat → String} {file : WasmLink.ObjectFile} {o o' : Object} {rows : List WasmReorder.Sym}
    (stands : Stands file o) (read : Read file o) (groups_ : Grouped o o') (spells : ∀ i z, P m i z → Spelled z (spell i))
    (made : List.Forall₂ (WasmRows.Row P m o') rows (WasmRows.seenOf o')) :
    List.Forall₂ (WasmReplay.Shows spell file) (rows.map replayed) (WasmReplay.seenOf file) := by
  have symbols_ : o'.symbols = o.symbols := by rw [groups_.same_]
  rw [List.forall₂_map_left_iff]
  unfold WasmRows.seenOf at made
  rw [symbols_] at made
  refine forall₂_through ?_ made (pairs_right stands read)
  rintro x ⟨s,i⟩ sy row ⟨⟨hs,hy⟩,global⟩
  simp only at hs hy
  obtain ⟨s',hs',sp,flags,own⟩ := stands.symbol i sy hy
  rw [hs] at hs'; cases hs'
  obtain ⟨_,u,_⟩ := read.kinds i sy s hy hs
  have def_ : (!WasmRows.undefined s) = isDefinition sy := by
    rw [Bool.eq_iff_iff]; simp only [isDefinition,bne_iff_ne,Bool.not_eq_true',← Bool.not_eq_true]; exact not_congr u
  refine ⟨(spells _ _ row.number).name (sp (seen_kind global)),row.definition.trans def_,?_,?_⟩
  · refine row.weak.trans ?_
    simp [WasmLink.Meaning.Symbol.weak,flags.binding]
  · have place_ := place_same groups_.same_ s
    have marked_ := row.grouped
    simp only at marked_
    show x.grouped = true ↔ _
    split at marked_
    · rename_i un
      rw [marked_]
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨z,hz⟩
      have := WasmReplay.groups_defined hz
      rw [← def_,un] at this; cases this
    · rename_i known
      have own' : Owned o' s := by
        obtain ⟨i1,i2,i3⟩ : o'.imports = o.imports ∧ o'.globals = o.globals ∧ o'.tag_imports = o.tag_imports := by rw [groups_.same_]; exact ⟨rfl,rfl,rfl⟩
        constructor
        · rw [place_,i1]; exact own.functions
        · rw [place_,i2]; exact own.globals
        · rw [place_,i3]; exact own.tags
        · intro p hp; rw [place_] at hp; exact groups_.there p (place_kind hp) (own.there p hp)
      obtain ⟨b,run,is_⟩ := grouped_is own'
      rw [run] at marked_
      cases ParseRun.same marked_
      rw [is_,place_]
      constructor
      · rintro ⟨_,tag,p,hp,mark⟩
        have np := And.intro (place_kind hp) (place_tag hp tag)
        by_contra no
        refine read.fresh p np ?_
        rw [← groups_.alone p np fun c mc mp => ?_]; exact mark
        obtain ⟨d,_,sp'⟩ := forall₂_left stands.groups mc
        have real : isDefinition sy = true := by
          rw [← def_]; simp only [Bool.not_eq_true']; simpa using known
        exact no ⟨d.name,(stands.member i sy s hy hs global real _).mpr ⟨c,mc,sp',p,hp,mp⟩⟩
      · rintro ⟨z,hz⟩
        have tag : s.kind.val ≠ 4 := fun k => by rw [read.tags i sy s hy hs k] at hz; cases hz
        obtain ⟨c,mc,_,p,hp,mp⟩ := (stands.member i sy s hy hs global (WasmReplay.groups_defined hz) z).mp hz
        refine ⟨fun e => ?_,tag,p,hp,groups_.member c mc p mp ⟨place_kind hp,place_tag hp tag⟩⟩
        have := groups_.size
        rw [e] at this
        exact absurd (List.length_eq_zero_iff.mp this.symm) (List.ne_nil_of_mem mc)

theorem in_definers {os : Slice Object} {calls : List Call} {id : Nat} {c : Std.Usize × Std.Usize} :
    c ∈ definers os calls id ↔ (id,row c) ∈ calls.map plain ∧ Counts os c := by
  unfold definers
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨m,rfl,h⟩,rfl⟩; exact ⟨⟨x,m,rfl⟩,h⟩
  · rintro ⟨⟨x,m,e⟩,h⟩
    obtain ⟨n,x1,x2⟩ := x
    simp only [plain,row,Prod.mk.injEq] at e
    have : c = (x1,x2) := Prod.ext (UScalar.eq_of_val_eq e.2.1.symm) (UScalar.eq_of_val_eq e.2.2.symm)
    subst this
    exact ⟨_,⟨m,e.1,h⟩,rfl⟩

theorem mem_calls {syms : Syms} {active : List Bool} {order : List Nat} {id p i : Nat} :
    (id,(p,i)) ∈ callsOf syms active order ↔ ∃ f, order[p]? = some f ∧ active[p]? = some true ∧ ∃ x ∈ symsOf syms f, x.definition = true ∧ x.id.val = id ∧ x.index.val = i := by
  unfold callsOf
  constructor
  · intro m
    obtain ⟨⟨f,q⟩,mx,m⟩ := List.mem_flatMap.mp m
    simp only at m
    split at m
    · rename_i on
      obtain ⟨x,mx',e⟩ := List.mem_filterMap.mp m
      unfold WasmReorder.callOf at e
      split at e
      · rename_i d
        cases e
        exact ⟨f,List.mem_zipIdx_iff_getElem?.mp mx,on,x,mx',d,rfl,rfl⟩
      · cases e
    · cases m
  · rintro ⟨f,hp,on,x,m,d,rfl,rfl⟩
    refine List.mem_flatMap.mpr ⟨(f,p),List.mem_zipIdx_iff_getElem?.mpr hp,?_⟩
    rw [ite_eq_left on]
    refine List.mem_filterMap.mpr ⟨x,m,?_⟩
    unfold WasmReorder.callOf; rw [ite_eq_left d]

/-- Later calls are for later objects. -/
theorem calls_sorted {syms : Syms} {active : List Bool} {order : List Nat} : (callsOf syms active order).Pairwise fun a b => a.2.1 ≤ b.2.1 := by
  unfold callsOf
  rw [List.flatMap_def,List.pairwise_flatten]
  constructor
  · intro l m
    obtain ⟨⟨f,p⟩,_,rfl⟩ := List.mem_map.mp m
    have all : ∀ x ∈ (if active[p]? = some true then (symsOf syms f).filterMap (WasmReorder.callOf p) else []), x.2.1 = p := by
      intro x m
      split at m
      · obtain ⟨y,_,e⟩ := List.mem_filterMap.mp m
        unfold WasmReorder.callOf at e
        split at e <;> cases e; rfl
      · cases m
    exact List.pairwise_of_forall_mem_list fun a ha b hb => by rw [all a ha,all b hb]
  · rw [List.pairwise_map]
    have := List.pairwise_lt_range' (s := 0) (n := order.length)
    rw [← List.zipIdx_map_snd 0 order,List.pairwise_map] at this
    refine this.imp fun {a b} lt x hx y hy => ?_
    have all : ∀ {q : Nat × Nat} {x}, x ∈ (if active[q.2]? = some true then (symsOf syms q.1).filterMap (WasmReorder.callOf q.2) else []) → x.2.1 = q.2 := by
      intro q x m
      split at m
      · obtain ⟨y,_,e⟩ := List.mem_filterMap.mp m
        unfold WasmReorder.callOf at e
        split at e <;> cases e; rfl
      · cases m
    rw [all hx,all hy]; omega

/-- What Bald has when it picks definitions: the objects `os` in the order `layout`, the rows of symbols and the table `tab`. -/
structure Arranged (g : Setting) (l : WasmLink.Meaning.Link) (parsed listed others : List Nat) (os : Slice Object) (order : List Nat) (syms : Syms) (calls : List Call)
    (tab : Nat → Option Row) : Prop where
  order_ : order = listed ++ others
  once : order.Nodup
  object : ∀ {p f : Nat}, order[p]? = some f → f ∈ parsed → ∃ o, os.val[p]? = some o ∧
    (∀ (i : Nat) sy, (g.file f).symbols[i]? = some sy → ∃ s, o.symbols.val[i]? = some s ∧ (sy.kind ≠ .section_ → Spelled s.«name» sy.name) ∧
      SameFlags s.flags.val sy.flags) ∧
    ∀ (b i : Nat) s sy, parsed[b]? = some f → o.symbols.val[i]? = some s → (g.file f).symbols[i]? = some sy → isGlobal sy = true → isDefinition sy = true →
      (bald_wasm_object.object.Object.discarded o s = ok false ↔ ∀ z ∈ groupsOf (g.file f) sy, l.groups[z]? = some b)
  rows : ∀ f ∈ parsed, Rows g.spell g.names (g.file f) (symsOf syms f)
  table : Each (Records os) (fun _ => none) calls tab
  calls_ : ∀ id p i, (id,(p,i)) ∈ calls.map plain ↔ ∃ f, order[p]? = some f ∧ f ∈ parsed ∧ ∃ x ∈ symsOf syms f, x.definition = true ∧ x.id.val = id ∧ x.index.val = i
  sorted : (calls.map plain).Pairwise fun a b => a.2.1 ≤ b.2.1

/-- The same in terms of the files alone, which is all that the choice depends on. -/
structure Laid (g : Setting) (l : WasmLink.Meaning.Link) (parsed listed others : List Nat) (os : Slice Object) (order : List Nat) (calls : List Call)
    (tab : Nat → Option Row) : Prop where
  order_ : order = listed ++ others
  once : order.Nodup
  object : ∀ {p f : Nat}, order[p]? = some f → f ∈ parsed → ∃ o, os.val[p]? = some o ∧
    (∀ (i : Nat) sy, (g.file f).symbols[i]? = some sy → ∃ s, o.symbols.val[i]? = some s ∧ (sy.kind ≠ .section_ → Spelled s.«name» sy.name) ∧
      SameFlags s.flags.val sy.flags) ∧
    ∀ (b i : Nat) s sy, parsed[b]? = some f → o.symbols.val[i]? = some s → (g.file f).symbols[i]? = some sy → isGlobal sy = true → isDefinition sy = true →
      (bald_wasm_object.object.Object.discarded o s = ok false ↔ ∀ z ∈ groupsOf (g.file f) sy, l.groups[z]? = some b)
  table : Each (Records os) (fun _ => none) calls tab
  calls_ : ∀ id p i, (id,(p,i)) ∈ calls.map plain ↔ id < g.names ∧ ∃ f sy, order[p]? = some f ∧ f ∈ parsed ∧ (g.file f).symbols[i]? = some sy ∧ isGlobal sy = true ∧
    isDefinition sy = true ∧ g.spell id = sy.name
  sorted : (calls.map plain).Pairwise fun a b => a.2.1 ≤ b.2.1

theorem Arranged.laid (good : g.Good) {os order syms calls tab} (h : Arranged g l parsed listed others os order syms calls tab) : Laid g l parsed listed others os order calls tab := by
  refine ⟨h.order_,h.once,h.object,h.table,fun id p i => ?_,h.sorted⟩
  rw [h.calls_]
  constructor
  · rintro ⟨f,hp,mem,x,mx,d,rfl,rfl⟩
    obtain ⟨small,sy,hy,seen,def_,name_⟩ := (h.rows f mem).of_row x mx d
    exact ⟨small,f,sy,hp,mem,hy,seen,def_,name_⟩
  · rintro ⟨lt,f,sy,hp,mem,hy,seen,def_,name_⟩
    obtain ⟨x,mx,d,index_,name'⟩ := (h.rows f mem).to_row _ sy hy seen def_
    exact ⟨f,hp,mem,x,mx,d,good.distinct _ _ ((h.rows f mem).of_row x mx d).1 lt (name'.trans name_.symm),index_⟩

theorem Laid.symbol {os order calls tab} (h : Laid g l parsed listed others os order calls tab) {p f i : Nat} {sy}
    (hp : order[p]? = some f) (mem : f ∈ parsed) (hy : (g.file f).symbols[i]? = some sy) :
    ∃ s, symbol? os.val (p,i) = some s ∧ (sy.kind ≠ .section_ → Spelled s.«name» sy.name) ∧ SameFlags s.flags.val sy.flags := by
  obtain ⟨o,ho,all,_⟩ := h.object hp mem
  obtain ⟨s,hs,a,b⟩ := all i sy hy
  exact ⟨s,by simp [symbol?,ho,hs],a,b⟩

theorem Laid.offered {os order calls tab} (h : Laid g l parsed listed others os order calls tab) {id : Nat} (lt : id < g.names)
    {c : Std.Usize × Std.Usize} :
    c ∈ definers os calls id ↔ ∃ f sy b, order[c.1.val]? = some f ∧ g.Offered parsed l.groups id f c.2.val sy b := by
  rw [in_definers]
  obtain ⟨c1,c2⟩ := c
  change (id,(c1.val,c2.val)) ∈ _ ∧ _ ↔ _
  rw [h.calls_]
  constructor
  · rintro ⟨⟨_,f,sy,hp,mem,hy,seen,def_,name_⟩,o,s,ho,hs,run⟩
    obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨o',ho',_,kept⟩ := h.object hp mem
    rw [ho] at ho'; cases ho'
    exact ⟨f,sy,b,hp,hb,hy,seen,def_,name_.symm,(kept b c2.val s sy hb hs hy seen def_).mp run⟩
  · rintro ⟨f,sy,b,hp,off⟩
    have mem := List.mem_of_getElem? off.file
    obtain ⟨o,ho,all,kept⟩ := h.object hp mem
    obtain ⟨s,hs,_,_⟩ := all _ sy off.symbol
    exact ⟨⟨lt,f,sy,hp,mem,off.symbol,off.seen,off.definition,off.called.symm⟩,o,s,ho,hs,(kept b _ s sy off.file hs off.symbol off.seen off.definition).mpr off.kept⟩

theorem weak_strength {s : WasmWinner.Symbol} {sy : WasmLink.Symbol} (h : SameFlags s.flags.val sy.flags) : strength s = 0 ↔ WasmLink.Meaning.Symbol.weak sy = true := by
  unfold strength WasmLink.Meaning.Symbol.weak
  rw [decide_eq_true_eq,← h.binding]
  by_cases w : s.flags.val &&& 3 = 1
  · simp [w]
  · rw [ite_eq_right w]
    refine ⟨fun e => ?_,fun e => absurd e w⟩
    split at e <;> cases e

/-- **Bald's definition of each name is the Lean linker's.** -/
theorem Laid.chosen_right (good : g.Good) (found : g.Found l parsed listed first) {os order calls tab} (h : Laid g l parsed listed others os order calls tab)
    (small : order.length ≤ Std.Usize.max) {look look' : Str → Option Row} {notes : List (Std.Usize × Std.Usize)} (keep : Each (KeepsFirst os) look notes look')
    (noted : ∀ r, r ∈ notes ↔ ∃ f, order[r.1.val]? = some f ∧ ∃ id, (id,f) ∈ first ∧ ∃ sy, (g.file f).symbols[r.2.val]? = some sy ∧ isGlobal sy = true ∧
      isDefinition sy = true ∧ id < g.names ∧ g.spell id = sy.name)
    (typed : ∀ (c d : Std.Usize × Std.Usize) s a, c ∈ notes → symbol? os.val (row c) = some s → symbol? os.val (row d) = some a → s.«name» = a.«name» → Counts os c → Counts os d →
      a.kind = s.kind ∧ Typed os s c d)
    {id : Nat} (lt : id < g.names) {z : Str} (spelled : Spelled z (g.spell id)) (start : look z = tab id) {a k : Nat} (chosen : l.chosen[g.spell id]? = some (a,k)) :
    ∃ p f, parsed[a]? = some f ∧ order[p]? = some f ∧ look' z = some (p,k) := by
  obtain ⟨f,hb,wins⟩ := found.wins id a k lt chosen
  have mem := List.mem_of_getElem? hb
  obtain ⟨sy,b,off⟩ := wins.here
  -- The place of its object.
  obtain ⟨p,hp⟩ : ∃ p : Nat, order[p]? = some f := List.mem_iff_getElem?.mp (by rw [h.order_]; exact List.mem_append_left _ (found.same.mem_iff.mpr mem))
  have sole : ∀ {q e : Nat}, order[q]? = some e → e = f → q = p := by
    rintro q e hq rfl
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hq).1 h.once).mp (hq.trans hp.symm)
  obtain ⟨x,hx,_⟩ := h.symbol hp mem off.symbol
  obtain ⟨ob,_,hx⟩ := Option.bind_eq_some_iff.mp hx
  have inside_ : k < ob.symbols.val.length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨c,c1,c2⟩ : ∃ c : Std.Usize × Std.Usize, c.1.val = p ∧ c.2.val = k := by
    have := (List.getElem?_eq_some_iff.mp hp).1
    exact ⟨(Std.Usize.ofNatCore p (by scalar_tac),Std.Usize.ofNatCore k (by have := ob.symbols.property; scalar_tac)),by simp,by simp⟩
  have row_ : row c = (p,k) := by simp [row,c1,c2]
  have named_ : ∀ {d : Std.Usize × Std.Usize}, d ∈ definers os calls id → Named os z d := by
    intro d m
    obtain ⟨e,sy',b',hq,off'⟩ := (h.offered lt).mp m
    obtain ⟨s,hs,sp,_⟩ := h.symbol hq (List.mem_of_getElem? off'.file) off'.symbol
    exact ⟨s,hs,((sp (seen_kind off'.seen)).bytes (by rw [off'.called]; exact spelled))⟩
  -- A file has one definition of the name.
  have once : ∀ {e i i' : Nat} {sy sy'}, e ∈ parsed → (g.file e).symbols[i]? = some sy → (g.file e).symbols[i']? = some sy' → isGlobal sy = true → isGlobal sy' = true →
      isDefinition sy = true → isDefinition sy' = true → sy.name = sy'.name → i = i' := fun m ha hb sa sb da db n =>
    good.sole (found.within _ m) ha hb sa sb da db n
  have weak_c : force os c = 0 → ∀ s, (g.file f).symbols[k]? = some s → WasmLink.Meaning.Symbol.weak s = true := by
    intro zero s hs
    obtain ⟨t,ht,_,flags⟩ := h.symbol hp mem hs
    rw [← weak_strength flags]
    have := WasmWinner.force_of (os := os) (r := c) (s := t) (by rw [row_]; exact ht)
    rw [← this]; exact zero
  have here : c ∈ definers os calls id := (h.offered lt).mpr ⟨f,sy,b,by rw [c1]; exact hp,by rw [c2]; exact off⟩
  have apart : ∀ {d : Std.Usize × Std.Usize} {e : Nat}, order[d.1.val]? = some e → d ≠ c → (e,d.2.val) ≠ (f,k) := by
    intro d e hq ne eq
    simp only [Prod.mk.injEq] at eq
    exact ne (Prod.ext (UScalar.eq_of_val_eq ((sole hq eq.1).trans c1.symm)) (UScalar.eq_of_val_eq (eq.2.trans c2.symm)))
  refine ⟨p,f,hb,hp,?_⟩
  rw [← row_]
  refine winner_right h.table start keep (named_ here) ⟨here,fun d m ne => ?_,fun zero => ?_,fun n m nm counts => ?_,?_⟩
  · obtain ⟨e,sy',b',hq,off'⟩ := (h.offered lt).mp m
    obtain ⟨s,hs,_,flags⟩ := h.symbol hq (List.mem_of_getElem? off'.file) off'.symbol
    rw [WasmWinner.force_of (os := os) (r := d) hs,weak_strength flags]
    exact (wins.others e _ sy' b' off' (apart hq ne)).1
  · by_cases note : (id,f) ∈ first
    · refine .inl ((noted c).mpr ⟨f,by rw [c1]; exact hp,id,note,sy,by rw [c2]; exact off.symbol,off.seen,off.definition,lt,off.called.symm⟩)
    · right
      cases list : definers os calls id with
      | nil => rw [list] at here; cases here
      | cons d rest =>
        by_cases ne : d = c
        · exact ⟨rest,by rw [ne]⟩
        exfalso
        have md : d ∈ definers os calls id := by rw [list]; exact List.mem_cons_self ..
        obtain ⟨e,sy',b',hq,off'⟩ := (h.offered lt).mp md
        have me := List.mem_of_getElem? off'.file
        obtain ⟨before,after,split_,no⟩ := ((wins.others e _ sy' b' off' (apart hq ne)).2 (weak_c zero)).resolve_left note
        have le : d.1.val ≤ c.1.val := by
          have sorted : (definers os calls id).Pairwise fun a b => a.1.val ≤ b.1.val := by
            unfold definers
            rw [List.pairwise_map]
            exact ((List.pairwise_map.mp h.sorted).filter _)
          rw [list] at sorted here
          rcases List.mem_cons.mp here with e | m
          · exact absurd e.symm ne
          · exact (List.pairwise_cons.mp sorted).1 c m
        have at_ : p = before.length := (sole (q := before.length) (e := f) (by rw [h.order_,split_]; simp) rfl).symm
        have ef : e ≠ f := by
          rintro rfl
          exact apart hq ne (Prod.ext rfl (once me off'.symbol off.symbol off'.seen off.seen off'.definition off.definition (off'.called.trans off.called.symm)))
        have lt' : d.1.val < before.length := by
          rcases Nat.lt_or_eq_of_le le with l | e'
          · omega
          · rw [e',c1,hp] at hq; exact absurd (Option.some.inj hq).symm ef
        rw [h.order_,split_,List.append_assoc,List.getElem?_append_left lt'] at hq
        exact no (List.mem_of_getElem? hq)
  · obtain ⟨e,hq,id',note,s2,h2,g2,d2,small',n2⟩ := (noted n).mp m
    have me := found.notes _ note
    obtain ⟨t,ht,sp,_⟩ := h.symbol hq me h2
    obtain ⟨t',ht',tz⟩ := nm
    have : t' = t := Option.some.inj (ht'.symm.trans ht)
    subst this
    have id_ : id' = id := good.distinct _ _ small' lt (n2.trans ((sp (seen_kind g2)).name (by rw [tz]; exact spelled)))
    have inside : n ∈ definers os calls id := in_definers.mpr ⟨(h.calls_ _ _ _).mpr ⟨lt,e,s2,hq,me,h2,g2,d2,by rw [← id_]; exact n2⟩,counts⟩
    refine ⟨inside,fun zero => ?_⟩
    have ef := wins.notes e (by rw [← id_]; exact note) (weak_c zero)
    subst ef
    exact Prod.ext (UScalar.eq_of_val_eq ((sole hq rfl).trans c1.symm)) (UScalar.eq_of_val_eq ((once me h2 off.symbol g2 off.seen d2 off.definition
      (by rw [← n2,id_]; exact off.called.symm)).trans c2.symm))
  · intro noted_ d m
    obtain ⟨s,hs,sz⟩ := named_ here
    obtain ⟨a,ha,az⟩ := named_ m
    obtain ⟨e1,e2⟩ := typed c d s a noted_ hs ha (sz.trans az.symm) (WasmWinner.Counts.mine here) (WasmWinner.Counts.mine m)
    exact ⟨a,s,ha,hs,e1,e2⟩
/-- The first definition of a name in a file is its only one. -/
theorem Arranged.noted (good : g.Good) (found : g.Found l parsed listed first) {os order syms calls tab} (h : Arranged g l parsed listed others os order syms calls tab)
    {f id i : Nat} (hp : f ∈ parsed) : (WasmFirsts.firstOf (symsOf syms f) id).map (·.index.val) = some i ↔
      ∃ sy, (g.file f).symbols[i]? = some sy ∧ isGlobal sy = true ∧ isDefinition sy = true ∧ id < g.names ∧ g.spell id = sy.name := by
  have one : ∀ {y}, WasmFirsts.firstOf (symsOf syms f) id = some y → ∃ sy, (g.file f).symbols[y.index.val]? = some sy ∧ isGlobal sy = true ∧ isDefinition sy = true ∧
      id < g.names ∧ g.spell id = sy.name := by
    intro y found_
    have hy := List.find?_some found_
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hy
    obtain ⟨small,sy,a,b,c,d⟩ := (h.rows f hp).of_row y (List.mem_of_find?_eq_some found_) hy.1
    rw [hy.2] at small d
    exact ⟨sy,a,b,c,small,d⟩
  constructor
  · intro e
    obtain ⟨y,fy,rfl⟩ := Option.map_eq_some_iff.mp e
    exact one fy
  · rintro ⟨sy,hy,seen,def_,lt,name_⟩
    cases found_ : WasmFirsts.firstOf (symsOf syms f) id with
    | none =>
      obtain ⟨x,mx,d,_,name'⟩ := (h.rows f hp).to_row _ sy hy seen def_
      have := List.find?_eq_none.mp found_ x mx
      simp [d,good.distinct _ _ ((h.rows f hp).of_row x mx d).1 lt (name'.trans name_.symm)] at this
    | some y =>
      obtain ⟨s2,h2,g2,d2,_,n2⟩ := one found_
      exact congrArg some (good.sole (found.within _ hp) h2 hy g2 seen d2 def_ (n2.symm.trans name_))

theorem chosen_right (good : g.Good) (found : g.Found l parsed listed first) {os order syms calls tab} (h : Arranged g l parsed listed others os order syms calls tab)
    (small : order.length ≤ Std.Usize.max) {look look' : Str → Option Row} {notes : List (Std.Usize × Std.Usize)} (keep : Each (KeepsFirst os) look notes look')
    (noted : ∀ r, r ∈ notes ↔ ∃ f, order[r.1.val]? = some f ∧ ∃ id, (id,f) ∈ first ∧ (WasmFirsts.firstOf (symsOf syms f) id).map (·.index.val) = some r.2.val)
    (typed : ∀ (c d : Std.Usize × Std.Usize) s a, c ∈ notes → symbol? os.val (row c) = some s → symbol? os.val (row d) = some a → s.«name» = a.«name» → Counts os c → Counts os d →
      a.kind = s.kind ∧ Typed os s c d)
    {id : Nat} (lt : id < g.names) {z : Str} (spelled : Spelled z (g.spell id)) (start : look z = tab id) {a k : Nat} (chosen : l.chosen[g.spell id]? = some (a,k)) :
    ∃ p f, parsed[a]? = some f ∧ order[p]? = some f ∧ look' z = some (p,k) :=
  (h.laid good).chosen_right good found small keep (fun r => (noted r).trans (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => and_congr_right fun m =>
    h.noted good found (found.notes _ m))) typed lt spelled start chosen

#print axioms discarded_is
#print axioms resolve_exact
#print axioms grouped_is
#print axioms rows_right
#print axioms shows_right
#print axioms chosen_right
/-- What Bald's functions return is arranged so: the groups are given out in parse order (`regroups_right`), the objects are permuted
(`permute_exact`), and the table follows (`follows`). -/
theorem arranged (found : g.Found l parsed listed first) (settled : Settled act.val os0.val os1.val (parsed ++ others))
    (active : ∀ f : Nat, act.val[f]? = some true ↔ f ∈ parsed) (stands : ∀ (f : Nat) o, os0.val[f]? = some o → Stands (g.file f) o)
    (size : os0.val.length = g.w.objects) {os2 : Slice Object} {act2 : Slice Bool} {layout : List Std.Usize} (layout_ : layout.map (·.val) = listed ++ others)
    (once : (layout.map (·.val)).Nodup)
    (moved : ∀ (p : Nat) (s : Std.Usize), layout[p]? = some s → os2.val[p]? = os1.val[s.val]? ∧ act2.val[p]? = act.val[s.val]?)
    {syms : Syms} (rows : ∀ f ∈ parsed, Rows g.spell g.names (g.file f) (symsOf syms f)) {calls tab} (table : Each (Records os2) (fun _ => none) calls tab)
    (calls_ : calls.map plain = callsOf syms act2.val (layout.map (·.val))) :
    Arranged g l parsed listed others os2 (layout.map (·.val)) syms calls tab := by
  have at_ : ∀ {p f : Nat}, (layout.map (·.val))[p]? = some f → os2.val[p]? = os1.val[f]? ∧ act2.val[p]? = act.val[f]? := by
    intro p f h
    rw [List.getElem?_map] at h
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    exact moved p s hs
  refine ⟨layout_,once,fun {p f} hp mem => ?_,rows,table,fun id p i => ?_,by rw [calls_]; exact calls_sorted⟩
  · obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨o,ho⟩ : ∃ o, os1.val[f]? = some o := ⟨_,List.getElem?_eq_getElem (by rw [settled.length,size]; exact found.within f mem)⟩
    obtain ⟨o0,h0,same_,_⟩ := settled.object (k := b) (by rw [List.getElem?_append_left lt]; exact hb) ((active f).mpr mem) ho
    have symbols_ : o.symbols = o0.symbols := by rw [same_]
    refine ⟨o,by rw [(at_ hp).1]; exact ho,fun i sy hy => ?_,fun b' i s sy hb' hs hy seen def_ => kept_is found settled active stands size hb' ho hs hy seen def_⟩
    obtain ⟨s,hs,a,b,_⟩ := (stands f o0 h0).symbol i sy hy
    exact ⟨s,by rw [symbols_]; exact hs,a,b⟩
  · rw [calls_,mem_calls]
    constructor
    · rintro ⟨f,hp,on,x⟩; exact ⟨f,hp,(active f).mp (by rw [← (at_ hp).2]; exact on),x⟩
    · rintro ⟨f,hp,mem,x⟩; exact ⟨f,hp,by rw [(at_ hp).2]; exact (active f).mpr mem,x⟩

theorem keeps_none {os : Slice Object} {z : Str} {notes : List (Std.Usize × Std.Usize)} : ∀ {look look' : Str → Option Row}, Each (KeepsFirst os) look notes look' →
    look z = none → look' z = none := by
  induction notes with
  | nil => intro look look' h none_; cases h; exact none_
  | cons n notes ih =>
    intro look look' h none_
    cases h with
    | cons one rest =>
    refine ih rest ?_
    obtain ⟨o,s,_,_,⟨_,rfl⟩ | ⟨c,a,has,_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩⟩ := one
    · exact none_
    · by_cases e : z = s.«name»
      · rw [← e,none_] at has; cases has
      · simpa [e] using none_
    · exact none_

/-- **And a name that no file defines has no definition in Bald.** -/
theorem Laid.nobody_right (found : g.Found l parsed listed first) {os order calls tab} (h : Laid g l parsed listed others os order calls tab)
    {look look' : Str → Option Row} {notes : List (Std.Usize × Std.Usize)} (keep : Each (KeepsFirst os) look notes look')
    {id : Nat} (lt : id < g.names) {z : Str} (start : look z = tab id) (none_ : l.chosen[g.spell id]? = none) (supplied : l.supplied[g.spell id]? = none) :
    look' z = none := by
  refine keeps_none keep ?_
  have empty_ : definers os calls id = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun c m => ?_
    obtain ⟨f,sy,b,_,off⟩ := (h.offered lt).mp m
    have := found.lacks id f _ sy b none_ off
    rw [supplied] at this; cases this
  rw [start,WasmWinner.filled (id := id) (start := none) h.table rfl,empty_]; rfl

theorem nobody_right (good : g.Good) (found : g.Found l parsed listed first) {os order syms calls tab} (h : Arranged g l parsed listed others os order syms calls tab)
    {look look' : Str → Option Row} {notes : List (Std.Usize × Std.Usize)} (keep : Each (KeepsFirst os) look notes look')
    {id : Nat} (lt : id < g.names) {z : Str} (start : look z = tab id) (none_ : l.chosen[g.spell id]? = none) (supplied : l.supplied[g.spell id]? = none) :
    look' z = none :=
  (h.laid good).nobody_right found keep lt start none_ supplied
#print axioms arranged
#print axioms nobody_right
/-- **An object is active exactly if the Lean linker read its file.** `covers` says that objects which the command doesn't name are members. -/
theorem active_right (found : g.Found l parsed listed first) {act0 : Slice Bool} {members : Slice (Option Std.Usize)} {unreached : Slice Std.Usize}
    (run : reorder.activate act0 members unreached = ok act) (all : ∀ f < g.w.objects, act0.val[f]? = some true) (size : act0.val.length = g.w.objects)
    (members_ : ∀ m, g.w.member m = (members.val[m]?).join.map (·.val)) (covers : ∀ f, g.w.eager ≤ f → f < g.w.objects → ∃ m, g.w.member m = some f)
    (left_ : ∀ m, m ∈ unreached.val.map (·.val) ↔ ∃ f, g.w.member m = some f ∧ f ∉ parsed) (f : Nat) : act.val[f]? = some true ↔ f ∈ parsed := by
  obtain ⟨length,exact_⟩ := WasmActive.activate_exact run
  have holds : ∀ {f m : Nat}, WasmActive.Holds members.val f m ↔ g.w.member m = some f := by
    intro f m
    rw [members_]
    unfold WasmActive.Holds
    rcases members.val[m]? with _ | _ | s <;> simp
  by_cases lt : f < g.w.objects
  · rw [exact_ f (by omega)]
    simp only [holds]
    constructor
    · rintro ⟨_,no⟩
      refine Classical.byContradiction fun out => no ?_
      have late : g.w.eager ≤ f := Nat.not_lt.mp fun e => out (found.eager f e)
      obtain ⟨m,hm⟩ := covers f late lt
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ((left_ m).mpr ⟨f,hm,out⟩)
      exact ⟨x,mx,hm⟩
    · refine fun mem => ⟨.inl (all f lt),?_⟩
      rintro ⟨x,mx,hx⟩
      obtain ⟨f',hf,out⟩ := (left_ x.val).mp (List.mem_map.mpr ⟨x,mx,rfl⟩)
      rw [hx] at hf; cases hf
      exact out mem
  · constructor
    · intro h; have := (List.getElem?_eq_some_iff.mp h).1; omega
    · intro mem; exact absurd (found.within f mem) lt
#print axioms active_right
end

end WasmChosen
