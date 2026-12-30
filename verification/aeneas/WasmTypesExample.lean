import WasmTypeWriters

/-! A file with two function types, of which the second refers to the first, and the linker's own type of functions without parameters or results. -/
open Aeneas Aeneas.Std Result bald_wasm_types LinkBytes WasmTypeKeys WasmTypeGroups WasmTypeMerge WasmTypeWriters
namespace WasmTypesExample

/-- The first takes an `i32`, the second a nullable reference to the first. -/
def number : bald_wasm_rec_types.FuncType := ⟨.from [127#u32] (by simp; scalar_tac),1#usize⟩
def reference : bald_wasm_rec_types.FuncType := ⟨.from [32867#u32] (by simp; scalar_tac),1#usize⟩
def file : List WasmLink.FuncType := [func number,func reference]

theorem read : file = [⟨[.i32],[]⟩,⟨[.ref true 0],[]⟩] := by decide +kernel

theorem good_number : Good number := ⟨by decide,by simp [number],by simp [number],fun v m => by
  obtain rfl := List.mem_singleton.mp (show v ∈ [127#u32] from m)
  exact .inl (by decide)⟩
theorem good_reference : Good reference := ⟨by decide,by simp [reference],by simp [reference],fun v m => by
  obtain rfl := List.mem_singleton.mp (show v ∈ [32867#u32] from m)
  exact .inr (.inr (.inl (by decide)))⟩

def members (f : bald_wasm_rec_types.FuncType) : alloc.vec.Vec bald_wasm_rec_types.SubType := .from [alone f] (by simp; scalar_tac)

/-- What the reader keeps of the file. -/
theorem parsed : ∃ a b, types.Group.new 0#u32 (members number) = ok (.Ok a) ∧ types.Group.new 1#u32 (members reference) = ok (.Ok b) ∧
    Reads ⟨.from [a,b] (by simp; scalar_tac),.new _,false⟩ file := by
  obtain ⟨a,ra,ha⟩ := group_new_holds 0#u32 (members number) number rfl good_number (by
    rw [show refs (all (func number)) = [] by decide +kernel]; nofun)
  obtain ⟨b,rb,hb⟩ := group_new_holds 1#u32 (members reference) reference rfl good_reference (by
    rw [show refs (all (func reference)) = [0] by decide +kernel]; simp)
  refine ⟨a,b,ra,rb,rfl,fun i g t hg ht => ?_⟩
  match i, hg, ht with
  | 0, hg, ht => cases hg; cases ht; exact ha
  | 1, hg, ht => cases hg; cases ht; exact hb

/-- **Moved by three,** the second type refers to type 3. -/
theorem shifted : ∃ input w, Reads input file ∧ types.InputTypes.shifted_section input 3#u32 = ok (.Ok w) ∧
    bytes w.val = WasmLink.Tables.funcType.vec.put #[⟨[.i32],[]⟩,⟨[.ref true 3],[]⟩] := by
  obtain ⟨a,b,_,_,reads⟩ := parsed
  obtain ⟨w,run,wrote⟩ := shifted_section_put _ file [⟨[.i32],[]⟩,⟨[.ref true 3],[]⟩] reads 3#u32 (by simp [file]) (by simp [file]) (by rw [read]; rfl)
    (Nat.le_trans (show _ ≤ 100 by decide +kernel) (by scalar_tac))
  exact ⟨_,w,reads,run,wrote⟩

def own : WasmLink.FuncType := ⟨[],[]⟩
def first : WasmLink.FuncType := ⟨[.i32],[]⟩
/-- The second type refers to place 1, where the first one goes. -/
def second : WasmLink.FuncType := ⟨[.ref true 1],[]⟩

/-- What the reference has after the linker's own type, and after the file. -/
def before : WasmLink.Tables.Interned := ⟨#[own],({} : Std.HashMap WasmLink.FuncType Nat).insert own 0⟩
def after : WasmLink.Tables.Interned := ⟨#[own,first,second],(before.index.insert first 1).insert second 2⟩

open WasmLink.Tables (Interned intern mergeFile) in
theorem intern_new {s : Interned} {t : WasmLink.FuncType} (new : s.index[t]? = none) : intern s t = (⟨s.types.push t,s.index.insert t s.types.size⟩,s.types.size) := by
  simp [intern,new]
open WasmLink.Tables (Interned intern mergeFile) in
theorem intern_old {s : Interned} {t : WasmLink.FuncType} {i : Nat} (old : s.index[t]? = some i) : intern s t = (s,i) := by
  simp [intern,old]

theorem apart : ¬own = first ∧ ¬own = second ∧ ¬first = second ∧ ¬second = first := by decide

theorem own_first : WasmLink.Tables.intern {} own = (before,0) := intern_new (by simp)

/-- One step of the reference, for a type whose new form is known. -/
theorem merge_step {s u : WasmLink.Tables.Interned} {places : Array Nat} {t t' : WasmLink.FuncType} {i : Nat} (ts : List WasmLink.FuncType) (moves : WasmLink.Tables.rename places t = .ok t')
    (is : WasmLink.Tables.intern s t' = (u,i)) : WasmLink.Tables.mergeFile s places (t :: ts) = WasmLink.Tables.mergeFile u (places.push i) ts := by
  rw [WasmLink.Tables.mergeFile,moves]
  show WasmLink.Tables.mergeFile (WasmLink.Tables.intern s t').1 (places.push (WasmLink.Tables.intern s t').2) ts = _
  rw [is]

theorem merge_once : WasmLink.Tables.mergeFile before #[] file = .ok (after,#[1,2]) := by
  rw [read,merge_step (t' := first) (i := 1) _ rfl (intern_new (by simp [before,apart])),
    merge_step (t' := second) (i := 2) _ rfl (intern_new (by simp [before,apart]))]
  rfl

theorem merge_again : WasmLink.Tables.mergeFile after #[] file = .ok (after,#[1,2]) := by
  rw [read,merge_step (t' := first) (i := 1) _ rfl (intern_old (by
    show ((before.index.insert first 1).insert second 2)[first]? = some 1
    rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]; rfl)),
    merge_step (t' := second) (i := 2) _ rfl (intern_old (by simp [after]))]
  rfl

/-- **Two links of the file** after the linker's own type: its types get places 1 and 2, both times. -/
theorem merged : ∃ input T1 T2 T3 m n, Reads input file ∧ types.Types.intern ⟨([] : Table),.new _,0#u32⟩ (.from [96#u8,0#u8,0#u8] (by simp; scalar_tac)) = ok (.Ok 0#u32,T1) ∧
    types.Types.intern_input T1 input = ok (.Ok m,T2) ∧ types.Types.intern_input T2 input = ok (.Ok n,T3) ∧
    WasmValues.places (alloc.vec.Vec.deref m) = #[1,2] ∧ WasmValues.places (alloc.vec.Vec.deref n) = #[1,2] := by
  obtain ⟨a,b,_,_,reads⟩ := parsed
  obtain ⟨r,T1,one,is⟩ := intern_stands _ {} stands_empty (.from [96#u8,0#u8,0#u8] (by simp; scalar_tac)) own ⟨by decide,by decide,by simp [own,all]⟩ rfl (by decide +kernel)
  cases r with
  | Err _ => exact absurd is.2.2 (by decide)
  | Ok i =>
    simp only [own_first] at is
    obtain ⟨zero,stands⟩ := is
    obtain rfl : i = 0#u32 := UScalar.eq_of_val_eq zero
    obtain ⟨m,T2,run,places,stands⟩ := intern_input_merges T1 _ _ stands _ file reads (by simp [file]) _ merge_once (by simp [after])
    obtain ⟨n,T3,again,places',_⟩ := intern_input_merges T2 _ _ stands _ file reads (by simp [file]) _ merge_again (by simp [after])
    exact ⟨_,T1,T2,T3,m,n,reads,one,run,again,places,places'⟩

/-! ## The order of types -/

def groups : alloc.vec.Vec (alloc.vec.Vec Std.U8) := .from [.from [7#u8] (by simp; scalar_tac),.from [8#u8] (by simp; scalar_tac),.from [9#u8] (by simp; scalar_tac)] (by simp; scalar_tac)

/-- **The last of three types is used first.** Then all three have a place, and the last is in front. -/
theorem reordered : ∃ o0 o1 o2 r g, types.TypeGroups.flat_order groups = ok o0 ∧ types.FlatOrder.register o0 2#u32 = ok o1 ∧ types.FlatOrder.complete o1 = ok o2 ∧
    types.TypeGroups.retain_in_order groups o2 = ok (r,g) ∧ o2.order.val.head? = some 2#u32 ∧ (∀ t < 3, ∃ u ∈ o2.order.val, u.val = t) ∧ g.val.length = o2.order.val.length := by
  obtain ⟨o0,r0,h0,none_,size0⟩ := flat_order_ordered groups (by simp [groups])
  have size0 : o0.inverse.val.length = 3 := size0
  obtain ⟨o1,r1,h1,size1,first⟩ := register_ordered o0 h0 2#u32 (by rw [size0]; decide)
  obtain ⟨o2,r2,h2,size2,front,all_⟩ := complete_ordered o1 h1
  obtain ⟨r,g,r3,size3,_⟩ := retain_in_order_moves groups o2 h2 (by rw [size2,size1,size0]; rfl)
  refine ⟨o0,o1,o2,r,g,r0,r1,r2,r3,?_,fun t ht => all_ t (by rw [size1,size0]; exact ht),size3⟩
  rw [none_] at first
  obtain ⟨rest,is⟩ := front
  rw [← is,first]
  rfl

/-- A table of at least 1 and at most 9 functions. -/
theorem table_written (out : Buffer) : Puts out (WasmLink.Tables.tableType.put ⟨.ref true (-16),⟨1,some 9,false,false,none⟩⟩)
    (table_type.TableType.write ⟨112#u32,false,1#u64,some 9#u64⟩ out) :=
  (table_type_put out ⟨112#u32,false,1#u64,some 9#u64⟩ (.inr (.inl (by decide)))).as (by rfl)

#print axioms shifted
#print axioms merged
#print axioms reordered
#print axioms table_written
end WasmTypesExample
