import WasmPatch
import WasmFieldRange
import WasmLinkRecordsProofs

/-! What Bald's patcher reads, as `Records`. Each table is what its lookup returns, so nothing here depends on how it is stored. -/
open Aeneas Aeneas.Std Result bald_wasm_patch
namespace WasmPatch

/-- What a call returns, if it does. -/
def look {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

@[simp] theorem look_ok {α : Type} (x : α) : look (ok x) = some x := rfl

/-- The same for a lookup that may find nothing. -/
def find {α : Type} (r : Result (Option α)) : Option α := (look r).join

def index (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

@[simp] theorem index_val (i : Std.Usize) : index i.val = i := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat _ i.val).toNat = i.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt i.hBounds

def number (n : Nat) : Std.U64 := ⟨BitVec.ofNat _ n⟩

@[simp] theorem number_val (i : Std.U64) : number i.val = i := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat _ i.val).toNat = i.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt i.hBounds

abbrev Key := Std.Usize × Std.Usize
def key (t : WasmLink.Meaning.Row) : Key := (index t.1, index t.2)
def row (k : Key) : WasmLink.Meaning.Row := (k.1.val, k.2.val)
@[simp] theorem key_row (k : Key) : key (row k) = k := by simp [key, row]

variable {σ : Type} [Foreign σ] [Calls σ]

/-- A lookup in one of the maps from symbols to imports or globals. -/
def global (m : alloc.collections.btree.map.BTreeMap Key Std.U32 alloc.alloc.Global) (k : Key) : Result (Option Std.U32) :=
  alloc.collections.btree.map.BTreeMap.get core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Key)
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) m k

def symbol? (p : Patcher) (t : WasmLink.Meaning.Row) : Option (bald_wasm_object.object.Object × bald_wasm_object.object.Symbol) := do
  let o ← p.inputs.objects.val[t.1]?
  return (o, ← o.symbols.val[t.2]?)

/-- What the patcher asks of a symbol. The flags are those of the object file. -/
def resolved (o : bald_wasm_object.object.Object) (s : bald_wasm_object.object.Symbol) : WasmLink.Meaning.Resolved :=
  let undefined := s.flags.val &&& 0x10 ≠ 0
  let placed := s.kind.val = 1 ∧ ¬undefined ∧ s.flags.val &&& 3 ≠ 3 ∧ s.flags.val &&& 0x200 = 0
  { func := s.kind.val = 0, undefined, missing := s.kind.val = 1 ∧ undefined, placed,
    threadLocal := placed ∧ (o.data.val[s.index.val]?).any (·.tls), marked := s.flags.val &&& 0x100 ≠ 0,
    absolute := s.kind.val = 1 ∧ s.flags.val &&& 0x200 ≠ 0 }

def records (p : Patcher) (object : Nat → Nat) : WasmLink.Meaning.Records where
  object
  type o n := ((p.inputs.rows.val[o]?).bind (·.val[n]?)).map (·.val)
  resolve t := ((look (Patcher.resolve p (key t))).map row).getD t
  symbol t := ((symbol? p t).map fun x => resolved x.1 x.2).getD default
  -- With the import that calls go through, if there is one, or `value`.
  call t := (find (Patcher.function_value p (key t))).map (·.val)
  value t := (find (bald_wasm_values.values.SymbolValues.get p.values (key t))).map (·.val)
  got t := (find (global p.got (key t))).map (·.val)
  dynamic t := (find (global p.dynamic_got (key t))).isSome
  slot _ n := (find (bald_wasm_values.values.TableIndices.get p.table_ids (number n))).map (·.val)
  stub n := (look (Patcher.is_stub p (number n))).getD false
  address o s := (find do
    let s' ← bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index p.data_addrs (index o)
    let x ← Slice.index_usize s' (index s)
    ok x).map (·.val)
  limit := p.address_limit.val
  tlsBase := p.tls_base.val
  tableBase := p.opts.module.table_base.val
  pic := (look (bald_wasm_options.Options.pic p.opts)).getD false
  shared := (look (bald_wasm_options.Options.shared_memory p.opts)).getD false
  threads := (look (bald_wasm_options.Options.multithreaded p.opts)).getD false

end WasmPatch
