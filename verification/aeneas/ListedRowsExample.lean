import ListedRows
import EvaluateSorts

/-! The list of a member with each kind of symbol. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_extract_walks
namespace ListedRowsExample
open ListedRows
open bald_input_facts.member (LazySym LazyKind GsymMeta LazyRows)

def list {T : Type} (l : List T) (h : l.length ≤ 100 := by simp) : Slice T := .from l (by scalar_tac)
def vec {T : Type} (l : List T) (h : l.length ≤ 100 := by simp) : alloc.vec.Vec T := .from l (by scalar_tac)
def letter (c : Std.U8) : Slice Std.U8 := list [c]
def symbols : Slice LazySym := list [.StrongUndef (letter 97#u8),.Def (letter 98#u8),.WeakUndef (letter 99#u8),.Common (letter 100#u8),.StrongDef (letter 101#u8)]
scoped instance : Foreign Unit := by constructor <;> intros <;> exact Unit
@[instance_reducible] scoped instance : Calls Unit := by
  constructor <;> first
  | exact fun (x : LazyRows (σ := Unit)) => (match x with | .Ready s => ok s | .Deferred _ => fail .undef : Result (Slice LazySym))
  | (intros; first | exact ok none | exact ok () | exact ok (.Ok ()) | exact ok false | exact ok 0#usize | exact fail .undef)

/-- Only the first two symbols have metadata, and only the first has its kind there. -/
def with_kind : GsymMeta := ⟨1#u32,0x200000#u32,0#u64,0#u64⟩
def without : GsymMeta := ⟨1#u32,0#u32,0#u64,0#u64⟩
run_def first_kind : GsymMeta.lazy_kind with_kind
run_def second_kind : GsymMeta.lazy_kind without
def facts : Slice GsymMeta := list [with_kind,without]
def entry (n : Std.Usize) (h : n.val ≠ 0 := by scalar_tac) : Entry_ := ⟨⟨⟨n,by scalar_tac⟩⟩,()⟩
def entries : Slice (Option Entry_) := list [some (entry 1#usize),some (entry 2#usize),none,some (entry 3#usize),some (entry 4#usize)]
def order : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder := ⟨vec [],none,vec [],vec [],false,false,false,false⟩
def table : bald_resolve_lazy_table.LazyTable :=
  { default_guards := ⟨[]⟩, default_plain := ⟨[]⟩, plain_versions := ⟨[]⟩, queries := none, slots := ⟨vec [],vec []⟩, shards := vec [], key_ranges := none, shard_mask := 0#usize, bloom := vec [],
    providers := ⟨[]⟩, later_definers := none, order }
def rows : LazyRows (σ := Unit) := .Ready symbols
run_def listing : lists.list table (rows,facts,entries) ⟨vec [],vec [],vec []⟩

theorem kinds_agree : Kinds symbols facts := by
  intro i m k x hm hk hx
  match i, hm, hx with
  | 0, hm, hx =>
    cases (show some with_kind = some m from hm)
    cases (show some (LazySym.StrongUndef (letter 97#u8)) = some x from hx)
    have := AppendRows.ok_inj (hk.symm.trans first_kind_run)
    cases this; rfl
  | 1, hm, hx =>
    cases (show some without = some m from hm)
    have := AppendRows.ok_inj (hk.symm.trans second_kind_run)
    cases this
  | n+2, hm, _ => cases hm

/-- The list has the three definitions, and the places of the two symbols that ask for something. -/
theorem five_rows : listing.2.rows.val = [(entry 2#usize,.Weak),(entry 3#usize,.Common),(entry 4#usize,.Real)] ∧ listing.2.references.val.map (·.val) = [0,3] := by
  obtain ⟨-,rows,r,refs,places⟩ := list_exact (syms := symbols) rfl kinds_agree rfl (by decide) listing_run
  exact ⟨rows.trans rfl,(congrArg (List.map (·.val)) refs).trans (places.trans (by decide))⟩

#print axioms five_rows
end ListedRowsExample
