import LayoutIfuncAliases

/-! Tables of the GOT with one key of each index, a key of two words and a repeat, and the slots and aliases of IFUNCs. -/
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

/-- Three names of which the first two are one IFUNC. Code uses the second. -/
def IfuncAliases : Option (List Bool × List Nat) :=
  match (do
    let t : bald_iplt_table.IpltTable := ⟨⟨[(target 1,0#u32),(target 2,0#u32),(target 3,1#u32)]⟩,.from [target 1,target 3] (by simp; scalar_tac),⟨[]⟩,⟨[]⟩⟩
    let stubs ← mark_stubs t (.from [target 2] (by simp; scalar_tac)) (.from [false,false] (by simp; scalar_tac))
    let all ← share_stubs t (.from [target 1,target 2,target 3] (by simp; scalar_tac)) stubs ⟨[]⟩
    ok (stubs.val,all.keys.map number)).match with
  | .ok r => some r
  | _ => none
where
  target (n : Nat) : bald_got_key.GotTarget := .Global (global n)
  number (t : bald_got_key.GotTarget) : Nat := match t with
    | .Global g => g.val
    | _ => 0

private def target (n : Nat) : bald_got_key.GotTarget := .Global (global n)
private def number : bald_got_key.GotTarget → Nat
  | .Global g => g.val
  | _ => 0

/-- What a file notes that uses this IFUNC. `taken` says whether its code computes the address. -/
private def notes (n : Nat) (taken : Bool) : bald_reloc_scan.ScanResult :=
  ⟨none,.new _,none,false,false,false,.from [target n] (by simp; scalar_tac),if taken then some (.from [target n] (by simp; scalar_tac)) else none,.new _,.new _,false,false,0#u8,false,false,.new _,none⟩

/-- Three files, each with a name of its own. The first two are one IFUNC, and only the second file computes an address. -/
def LinkShares : Option (List Nat) :=
  match (stubs.share_marked ⟨⟨[(target 1,0#u32),(target 2,0#u32),(target 3,1#u32)]⟩,.from [target 1,target 3] (by simp; scalar_tac),⟨[]⟩,⟨[]⟩⟩
      (.from [notes 1 false,notes 2 true,notes 3 false] (by simp; scalar_tac)) ⟨[target 2]⟩).match with
  | .ok c => some (c.keys.map number)
  | _ => none

/-- What the case does not look into. -/
private instance nothing : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

private def empty {α : Type} : alloc.vec.Vec α := .from [] (by simp)

/-- The input symbol of name 1, which is an alias of name 0, and that of name 2, which nothing defines. -/
def IfuncOrigins : List (Option (Option (Nat × Nat))) := [1,2].map fun n =>
  match (lld.origin resolution (global n)).match with
  | .ok o => some (o.map fun s => (s.file.val,s.sym.val))
  | _ => none
where
  entry (defined : bald_resolve_types.Definition) : bald_resolve_types.Global :=
    ⟨Slice.from [] (by simp),0#u32,defined,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩
  resolution : bald_resolve_types.Resolution :=
    ⟨empty,empty,empty,(),.from [entry (.Section ⟨4#u32,7#u32⟩),entry .LinkerDefined,entry .WeakUndef] (by simp; scalar_tac),empty,empty,⟨empty,none⟩,
      empty,empty,empty,empty,false,false,empty,0#usize,empty,empty,empty,empty,empty,
      .from [⟨false,global 1,0#u8,.Evaluated,some (global 0)⟩] (by simp; scalar_tac),empty,empty,.Resolved,⟨[]⟩,none,⟨[]⟩,⟨[]⟩,none,none,empty,empty,none,none,empty⟩

/-- Two files in LLD mode with an IFUNC each, and only the code of the first computes the address: the names with a stub, those whose address is their stub, and
the flags of the names. The first name is no IFUNC for others any more. -/
def LinkGathers : Option (List Nat × List Nat × List Nat) :=
  match (stubs.gather (.from [notes 1 true,notes 2 false] (by simp; scalar_tac)) (.from [] (by simp),⟨IfuncOrigins.resolution,⟨[]⟩⟩) ⟨true,false,false,false⟩
      (.from [0#u8,16#u8,16#u8] (by simp; scalar_tac)) ⟨⟨[]⟩,.new _,⟨[]⟩,⟨[]⟩⟩ ⟨[]⟩).match with
  | .ok (some _,flags,t,_) => some (t.keys.val.map number,t.canonical.keys.map number,flags.val.map (·.val))
  | _ => none

private instance : ForeignCalls Unit := ⟨fun _ _ _ _ _ => fail .panic⟩

/-- Two files whose second uses an address again that the first uses. A file between them needs no GOT. -/
def LinkWords : Option (List Nat × Nat) :=
  let asks (l : alloc.vec.Vec bald_got_key.GotEntry) : bald_reloc_scan.ScanResult := { notes 1 false with got := l }
  let once : core.ops.function.FnOnce Unit bald_input_types.GlobalId Bool := ⟨fun _ _ => ok false⟩
  let none_ : core.ops.function.Fn Unit bald_input_types.GlobalId Bool := ⟨⟨once,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩
  match (got.merge_files none_ (table none) (.from [asks (.from [address 3,.TlsIndex (.Global (global 3))] (by simp; scalar_tac)),notes 1 false,asks (.from [address 3,address 4] (by simp; scalar_tac))] (by simp; scalar_tac))
      (.from [] (by simp),IfuncOrigins.resolution,.from [0#u8,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac),⟨⟨[]⟩,.new _,⟨[]⟩,⟨[]⟩⟩) (.X86_64,false,false,false,false) ()).match with
  | .ok (.Ok (),t) => some (shown t)
  | _ => none

/-- Three names with a slot each, of which the first and the last have one origin: the slots of the names, and the first names of the slots. -/
def SlotsJoined : Option (List Nat × List Nat) :=
  let origin : bald_got_key.GotTarget → Option Std.U32 := fun t => if number t = 2 then some 5#u32 else some 4#u32
  let finds : core.ops.function.FnMut Unit bald_got_key.GotTarget (Option Std.U32) := ⟨⟨fun _ t => ok (origin t)⟩,fun _ t => ok (origin t,())⟩
  let numbers : core.cmp.Eq Std.U32 := ⟨⟨fun a b => ok (decide (a = b)),fun a b => ok (decide (a ≠ b))⟩,fun _ => ok ()⟩
  match (lld.unify_origins numbers ⟨fun _ _ s => ok s⟩ finds ⟨⟨[(target 1,0#u32),(target 2,1#u32),(target 3,2#u32)]⟩,.from [target 1,target 2,target 3] (by simp; scalar_tac),⟨[]⟩,⟨[]⟩⟩ ()).match with
  | .ok t => some (t.slots.entries.map (·.2.val),t.keys.val.map number)
  | _ => none

/-- First discovery through a script edge must publish both slot and flags. -/
def IfuncAssigned : Option (List Nat × List Nat) :=
  let t : bald_iplt_table.IpltTable := ⟨⟨[(target 0,0#u32)]⟩,.from [target 0] (by simp; scalar_tac),⟨[target 0]⟩,⟨[]⟩⟩
  match (assign t (.from [3#u8,255#u8] (by simp; scalar_tac)) (global 1) 0#u32 false).match with
  | .ok (_,u,flags) => some (u.slots.entries.map (fun e => number e.1),flags.val.map (·.val))
  | _ => none

set_option linter.unusedTactic false in
private def bare : bald_input_types.ObjectFile (σ := Unit) := by
  repeat' first
  | exact none
  | exact false
  | exact 0#usize
  | exact 0#u64
  | exact 0#u32
  | exact 0#u16
  | exact 0#u8
  | exact ()
  | exact Array.repeat _ 0#u32
  | exact .from [] (by simp)
  | constructor!

/-- Local names 0 and 1 are distinct input symbols in one place.
The others have the same value in a different section or file. -/
def IfuncExported : Option (List Nat) :=
  let a : bald_elf_abi.Sym := ⟨1#u32,10#u8,0#u8,1#u16,0#u64,0#u64⟩
  let b : bald_elf_abi.Sym := ⟨2#u32,10#u8,0#u8,2#u16,0#u64,0#u64⟩
  let obj := {bare with symbols := .from [a,a,b] (by simp; scalar_tac)}
  let keys : List bald_got_key.GotTarget := [.Local 0#u32 0#u32,.Local 0#u32 1#u32,.Local 0#u32 2#u32,.Local 1#u32 0#u32]
  let t : bald_iplt_table.IpltTable := ⟨⟨keys.zip [0#u32,1#u32,2#u32,3#u32]⟩,.from keys (by simp [keys]; scalar_tac),⟨[]⟩,⟨[]⟩⟩
  match (exported.mark_words (.from [obj,obj] (by simp; scalar_tac)) ⟨IfuncOrigins.resolution,⟨[]⟩⟩
      (.from [⟨0#u32,0#u32⟩] (by simp; scalar_tac)) t).match with
  | .ok u => some (u.resolver_words.keys.map fun k => match k with
    | .Local f i => 10 * f.val + i.val
    | .Global _ => 99)
  | _ => none

end GotTableCases
