import InputCacheImage

/-! One input: its places, its entry and path, and its tables. Each of the three plain tables counts as 8 bytes. -/
open Aeneas Aeneas.Std Result bald_input_cache_image
namespace ImagePlaceCases

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none

instance : Foreign Unit := by constructor <;> exact Unit
instance : Calls Unit where
  function0 _ := ok 8#usize
  function1 := ok
  function2 := ok
  function3 {_ B} _ _ _ := ok (Slice.new B)

def record : bald_input_cache_records.Record (σ := Unit) :=
  { path := toStr "ab", size := 1#u64, mtime_ns := 2#u64, stamp := 3#u32, nsyms := 4#u32, first_global := 5#u32, strtab_len := 6#u64, symtab_hash := 7#u64,
    «meta» := Slice.new _, sig := Slice.new _, seclens := Slice.new _, gcpre := none, mergescan := alloc.vec.Vec.new _, data := Slice.new _, jobs := alloc.vec.Vec.new _,
    «opaque» := Slice.new _, deletions := alloc.vec.Vec.new _, sym_slots := alloc.vec.Vec.new _, fde_slots := alloc.vec.Vec.new _, dynsym_slots := alloc.vec.Vec.new _ }
def one : Slice (bald_input_cache_records.Record (σ := Unit)) := .from [record] (by simp; scalar_tac)
/-- 1 byte of the GC table, 2 of merged fragments and 3 of the patch. -/
def encoded : core.ops.function.FnMut Unit (bald_input_cache_records.Record (σ := Unit)) (Option (Encoded Unit)) :=
  { FnOnceInst := ⟨fun _ _ => ok (some ⟨(),1#usize,2#usize,3#usize⟩)⟩, call_mut := fun _ _ => ok (some ⟨(),1#usize,2#usize,3#usize⟩,()) }
def places (paths : Std.Usize) := place (σ := Unit) encoded one paths ()
def zeros (n : Nat) : Slice Std.U8 := .from ((List.replicate n 0#u8).take 9000) (by have := List.length_take_le 9000 (List.replicate n 0#u8); scalar_tac)
def bytes (d : Slice Std.U8) (a n : Nat) : List Nat := ((d.val.drop a).take n).map (·.val)

/-- Where the last table ends. -/
def ImageOrder := got do
  let o ← places 100#usize
  ok (o.map (·.2.val))

/-- Where the entry says that the merged fragments are, and the path. -/
def ImageEntry := got do
  let o ← places 8608#usize
  match o with
  | none => ok none
  | some (rows,_) =>
    let (o,d) ← write_entries (σ := Unit) (zeros 8700) one rows.deref 8608#usize
    ok (o.map fun _ => (bytes d (8456 + 120) 3,bytes d 8608 2))

def fills : core.ops.function.FnOnce Nat (Slice Std.U8) (Option Unit × Slice Std.U8) :=
  ⟨fun n t => ok (some (),.from (t.val.map fun _ => ⟨BitVec.ofNat 8 n⟩) (by simp))⟩
/-- The encoded tables in the part of the file that starts at 8616. -/
def ImageCopy := got do
  let o ← places 8608#usize
  match o.bind fun x => x.1.val.head? with
  | none => ok none
  | some row =>
    let (o,d) ← fill (σ := Unit) fills fills fills (zeros 48) 8616#usize record row 7 8 9
    ok (o.map fun _ => bytes d 24 20)

end ImagePlaceCases
