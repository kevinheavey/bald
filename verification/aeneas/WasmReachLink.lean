import RunMore
import WasmReachCases
import WasmReachFlagged
import WasmReachBegin
import WasmShareJoin

/-! What the walk marks in a link of two files. The program starts at `main`, which has the export flag, calls `helper`, and uses a variable of
its own. The archive member with `helper` has a constructor. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk RunForward
namespace WasmReach.Linked
open WasmReachCases

/-! ## The files -/

/-- A function that calls symbol 1 and takes the address of symbol 2. -/
def main : WasmLink.ObjectFile where
  path := "a.o"
  module := {
    types := #[⟨[], []⟩], functions := #[⟨0, ⟨#[0, 16, 128, 128, 128, 128, 0, 65, 128, 128, 128, 128, 0, 26, 11]⟩⟩]
    data := #[⟨.active 0 (WasmLink.Tables.expression [.i32 0]), ⟨#[42, 0, 0, 0]⟩⟩] }
  symbols := #[⟨"main", .func, .index 0, none, 0x20⟩, ⟨"helper", .func, .undefined, none, 0x10⟩, ⟨"x", .data, .data 0 0 4, none, 2⟩]
  segments := #[⟨".data.x", 2, 0⟩]
  code := #[#[⟨2, 0, .symbol 1, 0⟩, ⟨8, 4, .symbol 2, 0⟩]]
  data := #[#[]]
  custom := #[]
  comdats := []
  inits := []
  features := []

def helper : WasmLink.ObjectFile where
  path := "b.o"
  module := { types := #[⟨[], []⟩], functions := #[⟨0, ⟨#[0, 11]⟩⟩, ⟨0, ⟨#[0, 11]⟩⟩] }
  symbols := #[⟨"helper", .func, .index 0, none, 0⟩, ⟨"start", .func, .index 1, none, 2⟩]
  segments := #[]
  code := #[#[], #[]]
  data := #[]
  custom := #[]
  comdats := []
  inits := [(65535, 1)]
  features := []

def link : WasmLink.Meaning.Link where
  options := { entry := some "main" }
  files := #[main, helper]
  listed := [0, 1]
  direct := [0]
  groups := {}
  chosen := (({} : Std.HashMap String (Nat × Nat)).insert "main" (0,0)).insert "helper" (1,0)

/-! ## What Bald has of them -/

def first_ : Object := { WasmReachCases.object with
  symbols := vec [{ symbol with kind := 0#u8, flags := 32#u32 }, { symbol with kind := 0#u8, flags := 16#u32 }, { symbol with kind := 1#u8, flags := 2#u32 }]
  relocations := .Wide (vec [⟨0#u8, 2#usize, 1#u32, 0#i64⟩, ⟨4#u8, 8#usize, 2#u32, 0#i64⟩])
  code := vec [{ chunk with relocs := ⟨0#usize, 2#usize⟩ }]
  data := vec [chunk] }
def second : Object := { WasmReachCases.object with
  lazy := true
  symbols := vec [{ symbol with kind := 0#u8 }, { symbol with kind := 0#u8, flags := 2#u32, index := 1#u32 }]
  constructors := vec [(65535#u32, 1#usize)]
  code := vec [chunk, chunk] }
def objects : Slice Object := slice [first_, second]
def all_ : Slice Bool := slice [true, true]

/-- The call goes to the member. -/
abbrev target : Ref → Ref := WasmReachCases.target
abbrev resolves : core.ops.function.Fn Unit Ref Ref := resolve
def names : roots.Names Unit := { WasmReachCases.names with resolve := fun _ r => ok (target r) }
def policy : roots.Policy := ⟨true, false, false⟩

def marks : reach.Marks := {
  symbols := bits [(0#usize, 3#usize), (1#usize, 2#usize)] [0#u64, 0#u64]
  code := bits [(0#usize, 1#usize), (1#usize, 2#usize)] [0#u64, 0#u64]
  data := bits [(0#usize, 1#usize), (1#usize, 0#usize)] [0#u64]
  globals := ⟨[], false⟩
  tags := ⟨[], false⟩ }

theorem zero {ty : UScalarTy} : (default : UScalar ty) = num ty 0 (Nat.two_pow_pos _) := by cases ty <;> rfl
theorem no_vec {α : Type} : (default : alloc.vec.Vec α) = ⟨.from [] (Nat.zero_le _)⟩ := rfl
theorem no_slice {α : Type} : Slice.new α = .from [] (Nat.zero_le _) := rfl

/-- The whole walk, from the options on. The command asks for `main`. -/
theorem runs : ∃ out q1 q3 q5 m1 m2 pending a b, (do
    let (out, q1) ← roots.symbols names (vec [(0#usize, 0#usize)]) () policy objects all_
    let (r, q3, m1) ← roots.files kept every q1 marks policy.gc objects all_ () ()
    match r with
    | .Ok pending =>
      let a ← reach.members m1 objects pending.slice
      let (r, q5, m2, b) ← reach.reach resolves kept q3 m1 a objects () ()
      ok (out, q1, q3, m1, pending, a, r, q5, m2, b)
    | .Err _ => fail .panic) = ok (out, q1, q3, m1, pending, a, .Ok (), q5, m2, b) := by
  set_option maxRecDepth 100000 in
  forward [marks, every, objects, all_, policy, first_, second, resolve, WasmReachCases.target, names, WasmReachCases.names, bits, vec, slice,
    WasmReachCases.object, symbol, chunk, kept, divide, doubleBy, zero, no_vec, no_slice]

/-! ## What the theorems say of it -/

open WasmLink.Meaning (Row)

theorem vec_is {α : Type} {l : List α} {h} : (vec l h).val = l := Slice.from_val _ _
theorem empty {rows : List Ref} {words : List Std.U64} {h h'} (zero : ∀ w ∈ words, w = 0#u64) (q : Ref) : ¬held (bits rows words h h') q := by
  rintro ⟨n, w, _, hw, on⟩
  have : w = 0#u64 := zero w (by simpa [bits, vec_is] using List.mem_of_getElem? hw)
  rw [this] at on
  exact absurd (show (0#64).getLsbD (n%64) = true from on) (by simp)
theorem fresh : Fresh marks := by
  refine ⟨⟨?_, ?_, ?_⟩, empty (by simp), empty (by simp), empty (by simp), fun r ⟨_, h, _⟩ => (List.not_mem_nil h).elim, fun r ⟨_, h, _⟩ => (List.not_mem_nil h).elim⟩ <;>
  · refine ⟨?_, ?_⟩ <;> simp [vec_is, Rows.Good, Rows.Fits]
theorem objects_are : objects.val = [first_, second] := Slice.from_val _ _
theorem all_are : all_.val = [true, true] := Slice.from_val _ _
theorem numbered : ∀ o ∈ objects.val, Numbered o := by
  intro o mem s _ _
  rw [objects_are] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩⟩
theorem answers : Answers names () target (fun _ => none) := ⟨fun _ _ h => (ok_inj h).symm, fun _ _ h => (ok_inj h).symm⟩

/-- The symbols of the files, and those of Bald's objects. -/
theorem symbols {r : Row} {s : WasmLink.Symbol} (h : link.symbol? r = some s) :
    (r = (0,0) ∧ s = ⟨"main", .func, .index 0, none, 0x20⟩) ∨ (r = (0,1) ∧ s = ⟨"helper", .func, .undefined, none, 0x10⟩) ∨ (r = (0,2) ∧ s = ⟨"x", .data, .data 0 0 4, none, 2⟩) ∨
      (r = (1,0) ∧ s = ⟨"helper", .func, .index 0, none, 0⟩) ∨ (r = (1,1) ∧ s = ⟨"start", .func, .index 1, none, 2⟩) := by
  obtain ⟨f, i⟩ := r
  match f, i with
  | 0, 0 => cases h; exact .inl ⟨rfl, rfl⟩
  | 0, 1 => cases h; exact .inr (.inl ⟨rfl, rfl⟩)
  | 0, 2 => cases h; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | 0, i+3 => cases h
  | 1, 0 => cases h; exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  | 1, 1 => cases h; exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  | 1, i+2 => cases h
  | f+2, _ => cases h

theorem chosen (n : String) : link.chosen[n]? = if n = "helper" then some (1,0) else if n = "main" then some (0,0) else none := by
  show ((({} : Std.HashMap String (Nat × Nat)).insert "main" (0,0)).insert "helper" (1,0))[n]? = _
  rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
  simp only [beq_iff_eq, eq_comm (b := n), Std.HashMap.getElem?_empty]

theorem mirrors : Mirrors objects.val all_.val link id where
  defined r s h defines kind := by
    rw [objects_are, all_are]
    have none_ : ∀ {o : Object} {t : Symbol}, o.comdats.val = [] → ¬Dropped o t := fun e d => d.1 e
    rcases symbols h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, _, _, rfl, rfl, by decide, by simp [Undefined], none_ rfl, rfl⟩
    · exact absurd defines (by with_unfolding_all decide)
    · exact ⟨rfl, _, _, rfl, rfl, by decide, by simp [Undefined], none_ rfl, rfl⟩
    · exact ⟨rfl, _, _, rfl, rfl, by decide, by simp [Undefined, symbol], none_ rfl, rfl⟩
    · exact ⟨rfl, _, _, rfl, rfl, by decide, by simp [Undefined], none_ rfl, rfl⟩

theorem owns : Owns names () objects.val target (fun _ => none) link id where
  original _ _ h := by cases h
  named _ _ h := by cases h
  either q r s e h c := by
    refine .inr ?_
    unfold target WasmReachCases.target
    split
    · rename_i is
      rw [is] at e
      obtain rfl : r = (0,1) := (show ((0 : Nat), (1 : Nat)) = r from e).symm
      rcases symbols h with ⟨e, _⟩ | ⟨_, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · cases e
      · rw [chosen] at c; cases c
      · cases e
      · cases e
      · cases e
    · rfl
  free _ _ _ _ _ _ _ := by simp [names, WasmReachCases.names]

theorem refers : WasmReach.named (relocsOf first_ { chunk with relocs := ⟨0#usize, 2#usize⟩ }) = [1#usize, 2#usize] := by
  have cut : bald_wasm_object.object.Object.relocs first_ { chunk with relocs := ⟨0#usize, 2#usize⟩ } = ok (.Wide (slice [⟨0#u8, 2#usize, 1#u32, 0#i64⟩, ⟨4#u8, 8#usize, 2#u32, 0#i64⟩])) := by
    forward [first_, WasmReachCases.object, chunk, vec, slice]
  have number (n : Std.U32) (k : Std.Usize) (e : n.val = k.val) : (UScalar.cast .Usize n : Std.Usize) = k := UScalar.eq_of_val_eq (by simp [e])
  simp [relocsOf, cut, records, slice, WasmReach.named, number 1#u32 1#usize rfl, number 2#u32 2#usize rfl]

theorem reads : Reads objects.val link id where
  code f i file n fixups hf own h := by
    match f, i with
    | 0, 0 =>
      cases hf; cases own; cases h
      refine ⟨first_, _, rfl, rfl, fun fx mem _ j to_ => ?_⟩
      rw [refers]
      rcases show fx = ⟨2, 0, .symbol 1, 0⟩ ∨ fx = ⟨8, 4, .symbol 2, 0⟩ by simpa using show fx ∈ [⟨2, 0, .symbol 1, 0⟩, ⟨8, 4, .symbol 2, 0⟩] from mem with rfl | rfl
      · cases to_; exact ⟨1#usize, by simp, rfl⟩
      · cases to_; exact ⟨2#usize, by simp, rfl⟩
    | 0, i+1 => cases h
    | 1, 0 => cases hf; cases own; cases h; exact ⟨second, _, rfl, rfl, fun fx mem => (nomatch mem)⟩
    | 1, 1 => cases hf; cases own; cases h; exact ⟨second, _, rfl, rfl, fun fx mem => (nomatch mem)⟩
    | 1, i+2 => cases h
    | f+2, _ => cases hf
  data f s p fixups h := by
    match f, s with
    | 0, 0 => cases h; exact ⟨first_, _, rfl, rfl, fun fx mem => (nomatch mem)⟩
    | 0, s+1 => cases h
    | 1, s => cases h
    | f+2, _ => cases h

abbrev sel : WasmLink.Meaning.Selected := selected objects.val target id fun _ => none

/-- **All that the theorems about the ordered walk assume holds here.** It marks what the claim asks for: both functions and the variable, and it runs
the constructor. -/
theorem walked_link : ∃ m : Marks, (marksOf m).Reached sel link ((marksOf m).marks sel link [0,1]) ∧ (marksOf m).reaches sel (0,0) ∧
    held m.code (0#usize, 0#usize) ∧ held m.data (0#usize, 0#usize) ∧ held m.code (1#usize, 0#usize) ∧ held m.symbols (1#usize, 1#usize) := by
  obtain ⟨out, q1, q3, q5, m1, m2, pending, a, b, run⟩ := runs
  obtain ⟨⟨out', q1'⟩, asks, run⟩ := bound run
  obtain ⟨⟨x, q3', m1'⟩, keeps, run⟩ := bound run
  cases x with
  | Err e => simp [uncurry] at run
  | Ok pending' =>
  obtain ⟨a', before, run⟩ := bound run
  obtain ⟨⟨x, q5', m2', b'⟩, last, run⟩ := bound run
  have run := ok_inj run
  simp only [Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
  have resolves_ : ∀ r r', resolves.call () r = ok r' → r' = target r := fun _ _ h => (ok_inj h).symm
  have finds : ∀ n r, kept.call () n = ok r → r = (fun _ => none) n := fun _ _ h => (ok_inj h).symm
  obtain ⟨inv, queued, files, flagged⟩ := begin_exact (policy := policy) numbered answers resolves_ finds finds fresh asks (fun _ h => h) keeps (fun _ h => h) before last
  have at0 : objects.val[(0#usize : Std.Usize).val]? = some first_ := by rw [objects_are]; rfl
  have at1 : objects.val[(1#usize : Std.Usize).val]? = some second := by rw [objects_are]; rfl
  -- What an option asks for, and what a flag asks for.
  have asked := asked_exact (made := fun _ => none) (object := id) (objs := objects.val) (l := link) queued (fun text r mem h => by
    obtain rfl : text = "main" := by simpa [link] using mem
    rw [chosen] at h; cases h
    exact ⟨_, by rw [vec_is]; exact List.mem_cons_self, rfl, rfl⟩) "main" (0,0) (by simp [link]) (by rw [chosen]; rfl)
  have flags := flagged_exact (made := fun _ => none) (policy := policy) mirrors owns rfl rfl (fun r o s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => (flagged r o s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12).2)
    (0,0) _ rfl (by with_unfolding_all decide) (by decide) (by decide) (by rw [chosen]; rfl) (.inl (by decide))
  -- The walk itself.
  have done : ∀ {r}, Covered target [] m2' r → held m2'.symbols (target r) := fun h => h.resolve_left (by simp)
  have code_of : ∀ {i : Std.Usize} {k : Nat} {o : Object} {s : Symbol} {n : Std.Usize}, held m2'.symbols (i, n) → objects.val[i.val]? = some o → o.symbols.val[n.val]? = some s → s.kind.val = 0 →
      ¬Undefined s → ¬Loose s → o.imports.val.length = 0 → s.index.val = k → ∃ c : Std.Usize, c.val = k ∧ held m2'.code (i, c) := by
    intro i k o s n h ho hs kind own tight none_ index
    have := (inv.defined (i, n) o s h ho hs own).resolve_left tight
    rw [kind] at this
    obtain ⟨c, hc, code⟩ := this
    exact ⟨c, by omega, code⟩
  have entry : held m2'.symbols (0#usize, 0#usize) := queued (0#usize, 0#usize) (by rw [vec_is]; exact List.mem_cons_self)
  obtain ⟨c, hc, code⟩ := code_of (k := 0) entry at0 rfl rfl (by simp [Undefined]) (by simp [Loose]) rfl rfl
  obtain rfl : c = 0#usize := UScalar.eq_of_val_eq hc
  have named_ := inv.code (0#usize, 0#usize) first_ _ code at0 rfl
  rw [refers] at named_
  have callee : held m2'.symbols (1#usize, 0#usize) := done (r := (0#usize, 1#usize)) (named_ 1#usize (by simp))
  have variable_ : held m2'.symbols (0#usize, 2#usize) := done (r := (0#usize, 2#usize)) (named_ 2#usize (by simp))
  obtain ⟨c, hc, data⟩ : ∃ c : Std.Usize, c.val = 0 ∧ held m2'.data (0#usize, c) :=
    (inv.defined (0#usize, 2#usize) first_ _ variable_ at0 rfl (by simp [Undefined])).resolve_left (by simp [Loose])
  obtain rfl : c = 0#usize := UScalar.eq_of_val_eq hc
  obtain ⟨c, hc, more⟩ := code_of (k := 0) callee at1 rfl rfl (by simp [Undefined, symbol]) (by simp [Loose, symbol]) rfl rfl
  obtain rfl : c = 0#usize := UScalar.eq_of_val_eq hc
  -- The member's constructor.
  obtain ⟨i, o, hi, ho, rooted, _⟩ := runs_exact (made := fun _ => none) (l := link) (live := [0,1]) (object := id) (t := .func 1 0) (f := 1)
    ⟨helper, 0, rfl, rfl, (1#usize, 0#usize), rfl, more⟩ rfl (by rw [all_are]; rfl) files (by rw [objects_are, all_are]; rfl)
  obtain rfl : i = 1#usize := UScalar.eq_of_val_eq hi
  cases at1.symm.trans ho
  have ctor := (rooted.constructors (65535#u32, 1#usize) (by simp [second, vec_is]) _ rfl).1 fun dropped => dropped.1 rfl
  exact ⟨m2', reached_exact inv reads, asked, code, data, more, ctor⟩

#print axioms walked_link
end WasmReach.Linked
