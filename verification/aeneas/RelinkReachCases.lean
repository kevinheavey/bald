import ElfReplaceReach

/-! A few owners in two archives, single relocation rows, pairs of definitions, and one section with a note. -/
open Aeneas Aeneas.Std Result bald_elf_replace_reach
namespace RelinkReachCases

def push (s : List Std.Usize) (x : Std.Usize) : Result (List Std.Usize) := ok (x :: s)
def pop : List Std.Usize → Result (Option Std.Usize × List Std.Usize)
  | [] => ok (none,[])
  | x :: xs => ok (some x,xs)
def stack : bald_gc_edges.walk.Stack (List Std.Usize) Std.Usize := ⟨⟨ok []⟩,push,pop⟩

/-- A callback that answers from a function. -/
def answer {A B : Type} (f : A → B) : core.ops.function.Fn Unit A B where
  FnMutInst := { FnOnceInst := ⟨fun _ a => ok (f a)⟩, call_mut := fun _ a => ok (f a,()) }
  call _ a := ok (f a)

/-- One reference per owner. Owner zero is an object at place zero and the other two are members. -/
def scan (places : Option (Std.Usize × Std.Usize)) (asks : Std.Usize → Option Std.Usize) : List Nat :=
  match (archive.select stack (answer fun _ => 1#usize) (answer fun p => asks p.1) 1#usize
      (.from [false,false,false] (by simp; scalar_tac))
      (places.map fun p => .from [0#usize,p.1,p.2] (by simp; scalar_tac)) () ()).match with
  | .ok (o,s) => (match o with | none => 9 | some b => b.toNat) :: s.val.map Bool.toNat
  | _ => []

def chain (i : Std.Usize) : Option Std.Usize := if i.val = 0 then some 1#usize else some 2#usize
/-- Member two is in an archive that the scan has passed when member one asks for it. -/
def BackwardMember := scan (some (2#usize,1#usize)) chain
def PassedMember := BackwardMember
def SameArchive := scan (some (1#usize,1#usize)) chain
def MissingProvider := scan none fun i => if i.val = 0 then some 2#usize else none

/-- What a row asks for, with 7 for its global name and the section for a local one. -/
def row (info : Std.U8) (kind : Std.U32) (global : Option Std.Usize) : Option (List Nat) :=
  let symbol : bald_elf_replace_elf.Symbol := ⟨0#u32,info,0#u8,if info.val / 16 = 0 then 5#u32 else 0#u32,0#u64,0#u64⟩
  let ask : core.ops.function.FnMut (List Nat) Std.Usize Unit := ⟨⟨fun _ _ => ok ()⟩,fun l n => ok ((),n.val :: l)⟩
  match (input.edge core.marker.CopyUsize (T1 := Unit) (T2 := Unit) ⟨fun _ i => ok (some i)⟩ ⟨fun _ _ => ok global⟩ ask
      ⟨0#u64,0#u32,kind,0#i64⟩ (.from [symbol] (by simp; scalar_tac)) () () []).match with
  | .ok (some _,l) => some l
  | _ => none

def LocalRow := row 0#u8 2#u32 (some 7#usize)
def WeakRow := row 0x20#u8 1#u32 none
def StrongRow := row 0x10#u8 1#u32 none

def owner (a b : archive.ordered.Binding) : Option Nat :=
  match (archive.ordered.Definition.with ⟨1#usize,a⟩ ⟨2#usize,b⟩).match with
  | .ok (some d) => some d.owner.val
  | _ => none
def WeakLater := owner .Strong .Weak
def StrongTwice := owner .Strong .Strong

/-- A record without files. -/
def record : Reach := ⟨.from [] (by simp),0#usize,⟨[]⟩⟩
def never : Dyn (fun D => core.ops.function.Fn D Std.U32 Bool) := ⟨Unit,answer fun _ => false,()⟩
def nothing : Dyn (fun D => core.ops.function.Fn D (Std.U32 × Std.Usize) Bool) := ⟨Unit,answer fun _ => false,()⟩

/-- Whether a section is held that has this note already. -/
def noteRead (note : Std.U8) : Option Bool :=
  match (record.follow 0#u32 never (.from [note] (by simp; scalar_tac)) (alloc.vec.Vec.new FlatSection)).match with
  | .ok (held,_) => some held
  | _ => none
def ReachNoted := [noteRead 1#u8,noteRead 2#u8]

/-- What is noted of a section that nothing keeps. -/
def ReachNotes := match (record.settle (.from [0#u32] (by simp; scalar_tac)) false nothing (.from [0#u8] (by simp; scalar_tac))).match with
  | .ok (_,notes) => some (notes.val.map UScalar.val)
  | _ => none

/-- Behind a header of 32 bytes, two files with a section each: the file of section 1. -/
def words : List Std.U8 := [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,1#u8,2#u8].flatMap fun b => [b,0#u8,0#u8,0#u8]
def ReachFile := match ((Reach.mk (.from words (by simp [words]; scalar_tac)) 2#usize ⟨[]⟩).file_of 1#u32).match with
  | .ok (some file) => some file.val
  | _ => none

end RelinkReachCases
