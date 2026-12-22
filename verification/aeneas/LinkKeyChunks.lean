import LinkKeyMark

/-! After the workers join, Rust groups the bytes into arrays of eight,
then groups those arrays into words. Recover the byte at any offset in
a word-aligned slice, including words far from the start of the table. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 2600000

private def eight {α : Type} (f : Nat → α) : Std.Array α 8#usize :=
  .from ((List.range 8).map f) (by simp)

def groupAt (xs : List Std.U8) (i : Nat) : Group :=
  eight fun j => eight fun k => xs.getD (i*64 + (j*8+k)) 0#u8

def groupsAt (xs : List Std.U8) (start : Nat) (count : Std.Usize) : Groups :=
  .from ((List.range count.val).map fun i => groupAt xs (start+i)) (by simp; scalar_tac)

theorem groups_length (xs : List Std.U8) (start : Nat) (count : Std.Usize) :
    (groupsAt xs start count).val.length = count.val := by simp [groupsAt]

private theorem blocks {α : Type} (n m : Nat) (f : Nat → α) :
    (List.range n).flatMap (fun i => (List.range m).map fun j => f (i*m+j)) =
      (List.range (n*m)).map f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih,Nat.succ_mul,List.range_add]
    simp [Function.comp_def]

def bytesOf (gs : List Group) : List Std.U8 :=
  gs.flatMap fun g => g.val.flatMap fun c => c.val

theorem grouped (xs : List Std.U8) (start : Nat) (count : Std.Usize) :
    bytesOf (groupsAt xs start count).val = (List.range (count.val*64)).map
      (fun j => xs.getD (start*64+j) 0#u8) := by
  rw [bytesOf,← blocks]
  simp only [groupsAt,Slice.from_val,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  have eq := blocks 8 8 (fun j => xs.getD ((start+i)*64+j) 0#u8)
  simp only [groupAt,eight,Std.Array.from_val,List.flatMap_map]
  rw [eq]
  simp [Nat.add_mul,Nat.add_assoc]

theorem flags_from_bytes (gs : List Group) :
    (bytesOf gs).map (· == 1#u8) = cells gs := by
  simp [bytesOf,cells,List.map_flatMap]
  rfl

variable {n : Std.Usize} {qs : List Label} {is : List Nat} {xs : List Std.U8}

theorem binary_at
    (run : Marks is (List.replicate n.val 0#u8) xs) (start : Nat) (count : Std.Usize) :
    ∀ g ∈ (groupsAt xs start count).val, BinaryWord g := by
  intro g hg c hc x hx
  have h : x ∈ bytesOf (groupsAt xs start count).val :=
    List.mem_flatMap.mpr ⟨g,hg,List.mem_flatMap.mpr ⟨c,hc,hx⟩⟩
  rw [grouped] at h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  rw [List.getD_eq_getElem?_getD,run.effect.2,List.getElem?_replicate]
  split_ifs <;> simp

theorem present_at (order : is.Perm (touched qs))
    (run : Marks is (List.replicate n.val 0#u8) xs) {start j : Nat} {count : Std.Usize}
    (inside : j < count.val*64) :
    (cells (groupsAt xs start count).val)[j]? = some true ↔ start*64+j ∈ touched qs := by
  rw [← flags_from_bytes,grouped,List.getElem?_map,List.getElem?_map,List.getElem?_range inside]
  rw [Option.map_some,List.getD_eq_getElem?_getD,run.effect.2,List.getElem?_replicate]
  simp only [order.mem_iff]
  split_ifs <;> simp_all

end LinkReference.Keys
