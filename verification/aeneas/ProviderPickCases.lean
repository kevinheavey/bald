import ResolveLazyTable

/-! Two archives in one group and a later one that provide the same name. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_table
open bald_resolve_lazy_providers
namespace ProviderPickCases

def words (l : List Std.U32) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec Std.U32 := alloc.vec.Vec.from l h

/-- Input `n - 1`. -/
def member (n : Std.U32) (h : n.val ≠ 0 := by decide) : MemberIndex := ⟨⟨n,by scalar_tac⟩⟩

/-- Input 0 is an object, 1 and 2 belong to archives in one group, and 3 to a later archive. -/
def order : bald_resolve_scan_order.ScanOrder :=
  ⟨words [2#u32,4#u32,4#u32,10#u32],none,alloc.vec.Vec.from [] (by scalar_tac),words [0#u32,1#u32,2#u32,3#u32],
    false,false,false,false⟩

/-- Only the later two have a strong definition. -/
def providers : Slice Provider :=
  Slice.from [⟨member 2#u32,none⟩,⟨member 3#u32,some (member 3#u32)⟩,⟨member 4#u32,some (member 4#u32)⟩] (by scalar_tac)

/-- Entry 0 has the listed providers, and entry 1 only the last. -/
def table : LazyTable where
  default_guards := ⟨[]⟩
  default_plain := ⟨[]⟩
  plain_versions := ⟨[]⟩
  queries := none
  slots := ⟨alloc.vec.Vec.from [] (by scalar_tac),
    alloc.vec.Vec.from [some ⟨member 2#u32,some (member 3#u32)⟩,some ⟨member 4#u32,none⟩] (by scalar_tac)⟩
  shards := alloc.vec.Vec.from [] (by scalar_tac)
  key_ranges := none
  shard_mask := 0#usize
  bloom := alloc.vec.Vec.from [] (by scalar_tac)
  providers := ⟨[(1#usize,providers)]⟩
  later_definers := none
  order := order

def entry (n : Std.Usize) (h : n.val ≠ 0 := by scalar_tac) : EntryRef := ⟨⟨⟨n,by scalar_tac⟩⟩,()⟩

def shared : EntryRef := entry 5#usize
def alone : EntryRef := entry 8#usize

def number (m : MemberIndex) : Nat := m.inner.val.val - 1

def picked (e : EntryRef) (r : Std.Usize) : Option Nat :=
  match (table.pick e r).match with
  | .ok m => some (number m)
  | _ => none

def upgraded (e : EntryRef) (r : Std.Usize) : Option (Option Nat) :=
  match (table.pick_strong e r).match with
  | .ok m => some (m.map number)
  | _ => none

def PickFirst := [picked shared 0#usize,picked shared 2#usize,picked shared 3#usize]
def PickOnly := (picked alone 0#usize,upgraded alone 0#usize)
def PickUpgrade := [upgraded shared 0#usize,upgraded shared 1#usize,upgraded shared 3#usize]

end ProviderPickCases
