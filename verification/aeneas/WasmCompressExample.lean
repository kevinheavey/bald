import WasmFieldRead
import WasmLocations
import WasmShortenAll
import RunForward

/-! A function that calls function 5 and pushes the address 66560, whose numbers become short, and the table of where the functions of two objects start. -/
open Aeneas Aeneas.Std Result bald_wasm_compress
namespace WasmCompressExample
open WasmLink WasmShorten LinkBytes
set_option linter.unusedSimpArgs false

/-! ## A shorter body -/

/-- The body as the compiler left it: call 0, i32.const 0, drop and end. -/
def before : ByteArray := ⟨#[0, 16, 128, 128, 128, 128, 0, 65, 128, 128, 128, 128, 0, 26, 11]⟩
def fields : List Fixup := [⟨2, 0, .symbol 0, 0⟩, ⟨8, 4, .symbol 1, 0⟩]
def numbers (fx : Fixup) : CoreLink.Result Int := if fx.kind = 0 then .ok 5 else .ok 66560
def callee : Slice Std.U8 := .from [133#u8, 128#u8, 128#u8, 128#u8, 0#u8] (by simp; scalar_tac)
def pushed : Slice Std.U8 := .from [128#u8, 136#u8, 132#u8, 128#u8, 0#u8] (by simp; scalar_tac)
def body : Slice Std.U8 := .from ([0#u8, 16#u8] ++ [133#u8, 128#u8, 128#u8, 128#u8, 0#u8] ++ [65#u8] ++ [128#u8, 136#u8, 132#u8, 128#u8, 0#u8] ++ [26#u8, 11#u8]) (by simp; scalar_tac)

theorem body_val : body.val = [0#u8, 16#u8, 133#u8, 128#u8, 128#u8, 128#u8, 0#u8, 65#u8, 128#u8, 136#u8, 132#u8, 128#u8, 0#u8, 26#u8, 11#u8] :=
  Slice.from_val _ _

/-- The Lean linker's module with padded numbers. -/
theorem padded : fillFrom false before numbers fields 0 ByteArray.empty = .ok (bytes body.val) := by rw [body_val]; rfl

theorem body_filled : Filled before (bytes body.val) numbers 0 fields := by
  refine (filled before numbers fields 0 ByteArray.empty _ rfl ?_ (by simp) ?_ ?_ padded).2
  · simp only [fields, List.pairwise_cons, List.mem_singleton, List.not_mem_nil, List.Pairwise.nil, and_true, false_implies, implies_true, forall_eq]
    intro r is
    cases Option.some.inj is
    decide
  · intro fx mem r is
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> (cases Option.some.inj is; decide)
  · intro fx mem v _ six
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> cases six

/-- A field of the body, whose number `read_leb` finds. -/
theorem number_read {kind : Std.U8} {r : Rule} (field : Slice Std.U8) (n : Int) (known : rule kind.val = some r) (leb : r.field.leb = true) (index : kind.val ≠ 6)
    (same : WasmField.bytes field.val = r.field.encode n) :
    ∃ m, bald_wasm_reloc_field.read_leb kind field = ok (some m) ∧ code (number m) = r.short n := by
  obtain ⟨m, read, short⟩ := WasmField.read_leb_short n known leb (fun h => (index h).elim) same
  exact ⟨m, read, by rw [← short]; cases m <;> rfl⟩

theorem short_callee : Rule.short ⟨.index, uleb32, .exact, [.func], false⟩ 5 = CoreLink.single 5 := by
  show CoreLink.putUnsigned 5 = _
  rw [CoreLink.putUnsigned, ite_eq_left (by decide)]
  rfl

theorem short_address : Rule.short ⟨.address, sleb32, .pointer, [.data], true⟩ 66560 = CoreLink.single 128 ++ (CoreLink.single 136 ++ CoreLink.single 4) := by
  have same : Rule.short ⟨.address, sleb32, .pointer, [.data], true⟩ 66560 = CoreLink.putSigned 66560 := congrArg CoreLink.putSigned (by decide)
  rw [same]
  rw [CoreLink.putSigned, ite_eq_right (by decide), show (66560 : Int)/128 = 520 from by decide, CoreLink.putSigned, ite_eq_right (by decide),
    show (520 : Int)/128 = 4 from by decide, CoreLink.putSigned, ite_eq_left (by decide)]
  rfl

/-- Bald reads both numbers, and writes the module that the Lean linker writes with short ones. -/
theorem shortens : ∃ (l : List Edit) (it : alloc.vec.into_iter.IntoIter Edit), l.length = 2 ∧ it.val = l ∧
    ∃ (out : Buffer) (removed : alloc.vec.Vec (Std.Usize × Std.I64)) (q : Std.Usize),
      compress.rewrite_loop0_loop0 it body (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (out, removed, q, none) ∧
      fillFields true before fields.toArray numbers = .ok (bytes out.val ++ (bytes body.val).extract q.val body.val.length) := by
  obtain ⟨m, first, size1⟩ := number_read (kind := 0#u8) callee 5 rfl rfl (by decide) (by rw [show callee.val = _ from Slice.from_val _ _]; rfl)
  obtain ⟨n, second, size2⟩ := number_read (kind := 4#u8) pushed 66560 rfl rfl (by decide) (by rw [show pushed.val = _ from Slice.from_val _ _]; rfl)
  let l : List Edit := [(2#usize, 7#usize, number m), (8#usize, 13#usize, number n)]
  have reads : Reads body fields l := by
    refine .leb rfl rfl rfl rfl rfl ?_ first (.leb rfl rfl rfl rfl rfl ?_ second .nil)
    · rw [body_val, show callee.val = _ from Slice.from_val _ _]; rfl
    · rw [body_val, show pushed.val = _ from Slice.from_val _ _]; rfl
  have short : l.length ≤ Std.Usize.max := by show 2 ≤ _; scalar_tac
  have len : body.val.length = 15 := by rw [body_val]; rfl
  have more : growth l = 4 := by
    simp only [growth, l, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size1, size2]
    rw [short_callee, short_address]
    rfl
  let it : alloc.vec.into_iter.IntoIter Edit := alloc.vec.Vec.from l short
  have here : it.val = l := Slice.from_val _ _
  have few : (alloc.vec.Vec.new (Std.Usize × Std.I64)).val.length + l.length ≤ Std.Usize.max := by
    show 0+2 ≤ _; scalar_tac
  obtain ⟨out, removed, q, run, -, same⟩ := rewrite_fill before body numbers fields l it (alloc.vec.Vec.new _) _ here body_filled reads rfl (by scalar_tac) (by omega) few
  exact ⟨l, it, rfl, here, out, removed, q, run, same⟩

/-- A body with two calls, of the functions 5 and 9. -/
def calls : ByteArray := ⟨#[0, 16, 128, 128, 128, 128, 0, 16, 128, 128, 128, 128, 0, 11]⟩
def called : Slice Std.U8 := .from [0#u8, 16#u8, 133#u8, 128#u8, 128#u8, 128#u8, 0#u8, 16#u8, 137#u8, 128#u8, 128#u8, 128#u8, 0#u8, 11#u8] (by simp; scalar_tac)
def relocs : alloc.vec.Vec bald_wasm_object.object.Reloc := ⟨.from [⟨0#u8, 2#usize, 0#u32, 0#i64⟩, ⟨0#u8, 8#usize, 1#u32, 0#i64⟩] (by simp; scalar_tac)⟩
def callees (fx : Fixup) : CoreLink.Result Int := if fx.offset = 2 then .ok 5 else .ok 9

/-- From the relocations, `rewrite` returns the body with short numbers. -/
theorem rewritten (bits : 2^34 ≤ Std.Usize.max) : ∃ out loc,
    compress.rewrite (core.iter.traits.collect.IntoIteratorSharedVec bald_wasm_object.object.Reloc) called relocs (alloc.vec.Vec.new _) true = ok (.Ok (out, loc)) ∧
      fillFields true calls (relocs.val.map spot).toArray callees = .ok (bytes out.val) := by
  have run : ∃ r, compress.rewrite (core.iter.traits.collect.IntoIteratorSharedVec bald_wasm_object.object.Reloc) called relocs (alloc.vec.Vec.new _) true = ok (.Ok r) := by
    refine ⟨?_, ?_⟩
    rotate_left
    · set_option maxRecDepth 100000 in
      forward [called, relocs, sort_run]
      rfl
  obtain ⟨⟨out, loc⟩, run⟩ := run
  have list : relocs.val = [⟨0#u8, 2#usize, 0#u32, 0#i64⟩, ⟨0#u8, 8#usize, 1#u32, 0#i64⟩] := Slice.from_val _ _
  have text : called.val = [0#u8, 16#u8, 133#u8, 128#u8, 128#u8, 128#u8, 0#u8, 16#u8, 137#u8, 128#u8, 128#u8, 128#u8, 0#u8, 11#u8] := Slice.from_val _ _
  refine ⟨out, loc, run, rewrite_ok _ (by rw [text]; decide) bits rfl (core.iter.traits.iterator.Iterator.Yields.ofSlice relocs.slice 0) ?_ ?_ run⟩
  · intro r mem
    change r ∈ relocs.val at mem
    rw [list] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  · show Filled calls _ callees 0 (relocs.val.map spot)
    rw [list]
    refine (filled calls callees _ 0 ByteArray.empty _ rfl ?_ (by simp) ?_ ?_ ?_).2
    · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, List.not_mem_nil, List.Pairwise.nil, and_true, false_implies, implies_true, forall_eq]
      intro r is
      cases Option.some.inj is
      decide
    · intro fx mem r is
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> (cases Option.some.inj is; decide)
    · intro fx mem v _ six
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> cases six
    · rw [text]; rfl

/-! ## Where functions start -/

open bald_ragged_table compress.locations WasmLocations

/-- The first object's second function starts at 12, and the only one of the second object at 20. The other is dead. -/
def table : RaggedTable Std.U32 := ⟨.from [0#usize, 2#usize, 3#usize] (by simp; scalar_tac), ⟨.from [0#u32, 12#u32, 20#u32] (by simp; scalar_tac)⟩⟩

theorem fine : Fine (.Simple table) := by
  have a : table.starts.val = [0#usize, 2#usize, 3#usize] := Slice.from_val _ _
  have b : table.entries.val = [0#u32, 12#u32, 20#u32] := Slice.from_val _ _
  show WasmRaggedRows.Good _
  unfold WasmRaggedRows.Good
  rw [a, b]
  exact ⟨by simp, by simp⟩

theorem places : view (.Simple table) 0 0 = none ∧ view (.Simple table) 0 1 = some (12, []) ∧ view (.Simple table) 1 0 = some (20, []) := by
  have a : table.starts.val = [0#usize, 2#usize, 3#usize] := Slice.from_val _ _
  have b : table.entries.val = [0#u32, 12#u32, 20#u32] := Slice.from_val _ _
  have entry_ (r c : Nat) : view (.Simple table) r c = (WasmRaggedRows.entry table r c).bind simple := rfl
  simp only [entry_, WasmRaggedRows.entry, a, b]
  exact ⟨rfl, rfl, rfl⟩

def both : Slice (Std.Usize × Std.Usize) := .from [(0#usize, 1#usize), (1#usize, 0#usize)] (by simp; scalar_tac)

/-- Two bytes are put before both functions. -/
theorem shifted : ∃ l, Locations.try_shift (.Simple table) both 2#u32 = ok (some (), l) ∧ Fine l ∧
    view l 0 0 = none ∧ view l 0 1 = some (14, []) ∧ view l 1 0 = some (22, []) := by
  obtain ⟨o, l, run, is⟩ := shift_exact fine both 2#u32
  have keys : both.val = [(0#usize, 1#usize), (1#usize, 0#usize)] := Slice.from_val _ _
  obtain ⟨a, b, c⟩ := places
  have at1 : view (.Simple table) (0#usize : Std.Usize).val (1#usize : Std.Usize).val = some (12, []) := b
  have at2 : view (.Simple table) (1#usize : Std.Usize).val (0#usize : Std.Usize).val = some (20, []) := c
  rw [keys] at is
  simp [moved, at1, at2] at is
  obtain ⟨rfl, good, after⟩ := is
  refine ⟨l, run, good, ?_⟩
  rw [after]
  simp [a]

/-- The dead function gets a place after all, with four bytes that went away after its first five. The others keep theirs. -/
theorem inserted : ∃ l, Locations.insert (.Simple table) (0#usize, 0#usize) ⟨40#u32, .from [(5#usize, 4#i64)] (by simp; scalar_tac)⟩ = ok l ∧ Fine l ∧
    view l 0 0 = some (40, [(5#usize, 4#i64)]) ∧ view l 0 1 = some (12, []) ∧ view l 1 0 = some (20, []) := by
  obtain ⟨a, b, c⟩ := places
  obtain ⟨l, run, good, -, after⟩ := insert_exact fine 0#usize 0#usize ⟨40#u32, .from [(5#usize, 4#i64)] (by simp; scalar_tac)⟩ (by
    have a : table.starts.val = [0#usize, 2#usize, 3#usize] := Slice.from_val _ _
    have b : table.entries.val = [0#u32, 12#u32, 20#u32] := Slice.from_val _ _
    show (WasmRaggedRows.entry table 0 0).isSome = true
    simp only [WasmRaggedRows.entry, a, b]
    rfl)
  refine ⟨l, run, good, ?_⟩
  simp only [after]
  exact ⟨by simp [Slice.from_val], b, c⟩

/-- What the compact table lends, and what it says of a function. -/
theorem found : (∃ o, Locations.get (.Simple table) (0#usize, 1#usize) = ok o ∧ o.map (fun v => (v.start.val, v.removed.val)) = some (12, [])) ∧
    ∃ o back, Locations.unchanged_row (.Simple table) 1#usize = ok (o, back) ∧ ∀ s ∈ o, (s.val[0]?).bind simple = some (20, []) := by
  obtain ⟨o, run, is⟩ := get_exact fine 0#usize 1#usize
  obtain ⟨o', back, run', -, row⟩ := row_exact fine 1#usize
  exact ⟨⟨o, run, is.trans places.2.1⟩, o', back, run', fun s m => ((row s m).1 0).trans places.2.2⟩

#print axioms shortens
#print axioms rewritten
#print axioms shifted
#print axioms inserted
#print axioms found

end WasmCompressExample
