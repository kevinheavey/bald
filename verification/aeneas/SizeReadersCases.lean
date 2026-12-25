import SizeReaders

/-! Symbols and tables with names of one byte. -/
open Aeneas Aeneas.Std Result bald_size_readers
namespace SizeReadersCases

private def said (n : Std.U8) : Slice Std.U8 := .from [n] (by simp; scalar_tac)

private def stream (T : Type) : core.iter.traits.iterator.Iterator (List T) T := { next := fun l => ok (l.head?,l.tail) }

private def calls {A B : Type} : core.ops.function.Fn (A → Result B) A B :=
  ⟨⟨⟨fun f a => f a⟩,fun f a => do let b ← f a; ok (b,f)⟩,fun f a => f a⟩

private def run {A B : Type} (r : Result A) (f : A → B) : Option B := match r.match with | .ok a => some (f a) | _ => none

def ReadsWide := run (reads_size .X86_64 33#u32) id

/-- The size of 1 stays, that of 2 changes, and none is known for 3. -/
def SizeUnknown := run (resized (stream _) calls [(said 1#u8,8#u64),(said 2#u8,8#u64),(said 3#u8,8#u64)]
  (fun s => ok (if s.val = [1#u8] then some 8#u64 else if s.val = [2#u8] then some 4#u64 else none)))
  fun v => v.val.map fun s => s.val.map (·.val)

/-- What is known of a name with two definitions, and of one with one. -/
def SingleTwice := run (single ⟨stream (Slice Std.U8 × Nat),fun l => ok l⟩ [(said 1#u8,5),(said 2#u8,6),(said 1#u8,7)])
  fun m => [1#u8,2#u8].map fun n => (m.entries.find? fun e => e.1.val = [n]).map (·.2)

private def asked (spelled : Nat → Option (Slice Std.U8)) := run (tables ⟨⟨fun x => ok x,fun _ x => ok x⟩⟩ (stream _) (stream _) calls calls [said 1#u8]
  (fun _ => ok [(4#usize,0),(2#usize,1),(4#usize,2)]) (fun e => ok (spelled e.2))) fun v => v.map fun v => v.val.map (·.val)

def TablesOnce := asked fun _ => some (said 1#u8)
def TablesSpelled := asked fun e => some (said (if e = 1 then 2#u8 else 1#u8))
def TablesUnread := asked fun e => if e = 1 then none else some (said 1#u8)

end SizeReadersCases
