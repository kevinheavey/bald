import LinkFields
import MachoDylib

/-! A small dylib and a small export trie that Bald takes apart. -/
open Aeneas Aeneas.Std Result bald_macho_dylib bald_macho_types
namespace MachoDylibReadCases

/-! ## The functions that the translation leaves open

As in MachoInputCases, every record is read from 80 bytes, so commands are longer than that and the file ends in zeros. -/

def num (s : Slice Std.U8) (p n : Nat) : Nat := Stub.unsigned (Stub.field s.val p n)
def u8 (s : Slice Std.U8) (p : Nat) : Std.U8 := ⟨BitVec.ofNat _ (num s p 1)⟩
def u16 (s : Slice Std.U8) (p : Nat) : Std.U16 := ⟨BitVec.ofNat _ (num s p 2)⟩
def u32 (s : Slice Std.U8) (p : Nat) : Std.U32 := ⟨BitVec.ofNat _ (num s p 4)⟩
def u64 (s : Slice Std.U8) (p : Nat) : Std.U64 := ⟨BitVec.ofNat _ (num s p 8)⟩
def i32 (s : Slice Std.U8) (p : Nat) : Std.I32 := ⟨BitVec.ofNat _ (num s p 4)⟩
def text (s : Slice Std.U8) (p : Nat) : Std.Array Std.U8 16#usize := .make 16#usize ((List.range 16).map fun i => u8 s (p+i)) (by simp)

unsafe def readRun {T : Type} (pod : bytemuck.anybitpattern.AnyBitPattern T) (s : Slice Std.U8) : Result T :=
  match pod.zeroableZeroableInst.tag with
  | "Std.U32" => ok (unsafeCast (u32 s 0))
  | "bald_macho_types.MachHeader64" => ok (unsafeCast (⟨u32 s 0,i32 s 4,i32 s 8,u32 s 12,u32 s 16,u32 s 20,u32 s 24,u32 s 28⟩ : MachHeader64))
  | "bald_macho_types.LoadCommand" => ok (unsafeCast (⟨u32 s 0,u32 s 4⟩ : LoadCommand))
  | "bald_macho_types.SegmentCommand64" => ok (unsafeCast (⟨u32 s 0,u32 s 4,text s 8,u64 s 24,u64 s 32,u64 s 40,u64 s 48,i32 s 56,i32 s 60,u32 s 64,u32 s 68⟩ : SegmentCommand64))
  | "bald_macho_types.Section64" =>
    ok (unsafeCast (⟨text s 0,text s 16,u64 s 32,u64 s 40,u32 s 48,u32 s 52,u32 s 56,u32 s 60,u32 s 64,u32 s 68,u32 s 72,u32 s 76⟩ : Section64))
  | "bald_macho_types.SymtabCommand" => ok (unsafeCast (⟨u32 s 0,u32 s 4,u32 s 8,u32 s 12,u32 s 16,u32 s 20⟩ : SymtabCommand))
  | "bald_macho_types.Nlist64" => ok (unsafeCast (⟨u32 s 0,u8 s 4,u8 s 5,u16 s 6,u64 s 8⟩ : Nlist64))
  | "bald_macho_types.DylibCommand" => ok (unsafeCast (⟨u32 s 0,u32 s 4,u32 s 8,u32 s 12,u32 s 16,u32 s 20⟩ : DylibCommand))
  | _ => fail .undef

@[implemented_by readRun]
def read {T : Type} (_ : bytemuck.anybitpattern.AnyBitPattern T) (_ : Slice Std.U8) : Result T := fail .undef

def size (_ : Type) : Result Std.Usize := ok 80#usize

instance : Foreign Unit where

-- The functions are found by their types, whatever their numbers are. The other ones only run for a broken file.
instance : Calls Unit := by
  constructor
  all_goals first
    | exact size
    | exact read
    | (intros; exact fail .undef)

/-! ## The files -/

def slice (l : List Nat) : Slice Std.U8 := if h : l.length ≤ Std.Usize.max then .from (l.map fun v => ⟨BitVec.ofNat _ v⟩) (by simpa using h) else .from [] (by scalar_tac)

def octets (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) : List (List Nat) := v.val.map fun x => x.val.map (·.val)

/-- All names, those of weak definitions, and those of thread-local variables. -/
def names (b : List Nat) : Option (List (List (List Nat))) :=
  match (bald_macho_export_trie.decode (slice b)).match with
  | .ok (.Ok n) => some ([n.all,n.weak,n.tlv].map octets)
  | _ => none

/-- `a` is weak, `ac` below it is plain and `b` is thread-local. -/
def trie : Option (List (List (List Nat))) := names
  [0,2, 97,0,8, 98,0,15, 2,4,16,1, 99,0,19, 2,1,32,0, 2,0,48,0]

def DylibTrieWeak := trie
def TriePrefix := trie

def le (n v : Nat) : List Nat := (List.range n).map fun i => v/256^i%256
def word (v : Nat) : List Nat := le 4 v
def zeros (n : Nat) : List Nat := List.replicate n 0

/-- A command with a name at 80. -/
def called (code letter : Nat) : List Nat := word code ++ word 96 ++ word 80 ++ word 0 ++ word 0x20000 ++ word 0x10000 ++ zeros 56 ++ [letter] ++ zeros 15

def commands : List Nat :=
  called 0xd 97 ++ called 0x8000001f 98 ++ called 0x14 99 ++
  word 0x19 ++ word 152 ++ zeros 56 ++ word 1 ++ word 0 ++ zeros 64 ++ word 0x13 ++ zeros 12 ++
  word 2 ++ word 96 ++ word 568 ++ word 2 ++ word 600 ++ word 7 ++ zeros 72

/-- A dylib called `a` without a trie. It passes on `b`, only `c` may link it, and it has the thread-local `_t` and the weak `_w`. -/
def file : List Nat :=
  word 0xfeedfacf ++ word 0x0100000c ++ word 0 ++ word 6 ++ word 5 ++ word commands.length ++ word 0 ++ word 0 ++ commands ++
  word 1 ++ [0x0f,1] ++ le 2 0 ++ le 8 0 ++ word 4 ++ [0x0f,2] ++ le 2 0x80 ++ le 8 0 ++ [0,95,116,0,95,119,0] ++ zeros 80

def run : Option (List String × List (List (List Nat))) := match (read_dylib (σ := Unit) (.from [] (by scalar_tac)) (slice file) ⟨BitVec.ofNat _ 0x0100000c⟩).match with
  | .ok (.Ok d) => some (d.install_name :: (d.reexported.val ++ d.allowable_clients.val),[d.exports,d.weak_exports,d.thread_local_exports].map octets)
  | _ => none

def DylibPasses := run
def DylibOldWeak := run
def DylibThread := run


/-- Two run paths, `d` and `e`. -/
def DylibPath : Option (List (List Nat)) := match (run_paths (σ := Unit) (slice (word 0xfeedfacf ++ word 0x0100000c ++ word 0 ++ word 6 ++ word 2 ++ word 192 ++ word 0 ++ word 0 ++ called 0x8000001c 100 ++ called 0x8000001c 101 ++ zeros 80))).match with
  | .ok (.Ok ps) => some (octets ps)
  | _ => none

/-! Follow the libraries that a small stub passes on. -/

/-- The file also describes the libraries `b` and `d`. -/
def find (s : Str) : Result (Option Std.Usize) := ok (if s.val = [98#u8] then some 0#usize else if s.val = [100#u8] then some 1#usize else none)
def finder : core.ops.function.Fn Unit Str (Option Std.Usize) := { FnMutInst := { FnOnceInst := { call_once := fun _ => find }, call_mut := fun _ s => do let o ← find s; ok (o,()) }, call := fun _ => find }

/-- `b` passes on `c` and the first library, `r`. `d` passes on `e`. -/
def edges : Slice String := .from ["c","r","e"] (by simp; scalar_tac)
def ranges : Slice (core.ops.range.Range Std.Usize) := .from [⟨0#usize,2#usize⟩,⟨2#usize,3#usize⟩] (by simp; scalar_tac)
def pending : alloc.vec.Vec String := ⟨.from ["b"] (by simp; scalar_tac)⟩

/-- `r` passes on `b`, and nobody `d`. -/
def TbdRoot : Option (List Nat × List String) :=
  match (bald_macho_tbd_policy.graph.reachable finder (toStr "r") 2#usize () edges ranges pending).match with
  | .ok ((kept,external),_) => some (kept.val.map (·.val),external.val)
  | _ => none

/-! The driver's record of a stub. -/

def list {T : Type} (l : List T) (h : l.length ≤ 255 := by decide) : alloc.vec.Vec T := .from l (by scalar_tac)

/-- `a` passes on `b` of the same file, which passes on `c` from outside. Nobody passes on `d`. -/
def stub : bald_macho_tbd_lines.Stub :=
  let made (title : String) (own out : Std.Usize) : bald_macho_tbd_lines.Library :=
    { install_name := title, current_version := 65536#u32, compatibility_version := 65536#u32, exports := own, weak_exports := 0#usize, thread_local_exports := 0#usize,
      reexported := out, clients := false, app_extension_unsafe := false }
  { lists := { exports := list [list [97#u8],list [98#u8],list [100#u8]], weak_exports := list [], thread_local_exports := list [], reexported := list ["b","c","e"] },
    libraries := list [made "a" 0#usize 0#usize,made "b" 1#usize 1#usize,made "d" 2#usize 2#usize], clients := list [], umbrella := none }

/-- The other libraries with their places and whether they are passed on, and what is passed on from outside. -/
def DylibStubEdges : Option (List (String × Nat × Nat × Bool) × List String) := match (yaml.record stub).match with
  | .ok d => some (d.inlined.val.map fun i => (i.install_name,i.exports.start.val,i.exports.«end».val,i.reexported),d.reexported.val)
  | _ => none
def DylibStubSplit := DylibStubEdges

end MachoDylibReadCases
