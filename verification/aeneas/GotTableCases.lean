import LayoutIfuncAliases

/-! Tables of the GOT with one key of each index, a key of two words and a repeat. -/
open Aeneas Aeneas.Std Result bald_layout_ifunc_aliases bald_layout_ifunc_aliases.bald_got_types
namespace GotTableCases

private def global (n : Nat) : bald_input_types.GlobalId := ⟨BitVec.ofNat 32 n⟩
private def address (n : Nat) : bald_got_key.GotEntry := .Addr (.Global (global n))

private def table (dense : Option local.Addresses) : GotTable :=
  ⟨⟨[]⟩,dense,.from [] (by simp),0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩

private def shown (t : GotTable) : List Nat × Nat := (t.entries.val.map (·.2.val),t.size.val)

/-- A thread-local index takes two words. The second use of a key adds nothing. -/
def GotRepeats : Option (List Nat × Nat) :=
  match (do
    let t ← GotTable.add (table none) (address 3)
    let t ← GotTable.add t (.TlsIndex (.Global (global 3)))
    let t ← GotTable.add t (address 3)
    GotTable.add t (address 4)).match with
  | .ok t => some (shown t)
  | _ => none

/-- A stream of addresses, of which the first has a slot already. -/
def GotStreamed : Option (Bool × List Nat × Nat) :=
  match (do
    let t ← GotTable.add (table (some (.Global (.from [vacant,vacant,vacant] (by simp; scalar_tac))))) (address 1)
    GotTable.extend_global_addresses all t (.from ([1,2,0,2].map address) (by simp; scalar_tac)) ()).match with
  | .ok (taken,t) => some (taken,shown t)
  | _ => none
where
  vacant : Std.U64 := core.num.U64.MAX
  all : core.ops.function.Fn Unit bald_input_types.GlobalId Bool :=
    let once : core.ops.function.FnOnce Unit bald_input_types.GlobalId Bool := ⟨fun _ _ => ok true⟩
    ⟨⟨once,fun _ _ => ok (true,())⟩,fun _ _ => ok true⟩

/-- The second of two thread-local offsets. -/
def GotThreads : Option (Option Nat) :=
  match (do
    let t ← GotTable.add (table (some (.ThreadOffsets (.from [core.num.U64.MAX,core.num.U64.MAX] (by simp; scalar_tac))))) (offset 0)
    let t ← GotTable.add t (offset 1)
    GotTable.get t (offset 1)).match with
  | .ok o => some (o.map (·.val))
  | _ => none
where offset (n : Nat) : bald_got_key.GotEntry := .TpOff (.Global (global n))

/-- Two names of one IFUNC whose addresses are taken, of which the second gave the slot its key. -/
def IfuncAliases : Option (Bool × List Nat × List (Option Nat)) :=
  match (do
    let (taken,t) ← split_direct_slots ⟨⟨[(target 1,0#u32),(target 2,0#u32),(target 3,1#u32)]⟩,.from [target 2,target 3] (by simp; scalar_tac),⟨[]⟩,⟨[]⟩⟩ (.from [target 1,target 2] (by simp; scalar_tac))
    let slots ← [1,2,3].mapM fun n => std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket _) bald_got_key.GotTarget.Insts.CoreCmpEq t.slots (target n)
    ok (taken,t.keys.val.map number,slots.map row)).match with
  | .ok r => some r
  | _ => none
where
  target (n : Nat) : bald_got_key.GotTarget := .Global (global n)
  row (s : Option bald_iplt_table.IpltSlotId) : Option Nat := s.map fun (s : Std.U32) => s.val
  number (t : bald_got_key.GotTarget) : Nat := match t with
    | .Global g => g.val
    | _ => 0

end GotTableCases
