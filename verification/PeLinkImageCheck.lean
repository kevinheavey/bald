import PeLinkImageImport
import PeLinkImageExport
import PeLinkImageReloc

/-! The checker for finished PE files. It reads only the file. `Sound`
says what the view it returns has to do with the bytes. The exception
directory and thread-local storage are left empty here, and
`PeLinkImageRuntime` fills them in. -/
namespace PeLink
open CoreLink Relr

namespace View

/-- The import address slots of the DLLs loaded at startup, or later. -/
def slots (v : View) (delayed : Bool) : List Nat :=
  (v.imports.toList.filter (·.delayed == delayed)).flatMap fun x => x.slots.toList.map (·.1)

/-- Every pointer that importing may write, at startup or for a delayed DLL. -/
def pointers (v : View) : List Nat :=
  v.slots false ++ v.slots true ++ v.handles.toList

/-- What the loader writes before the program starts. -/
def startupWrites (v : View) : List Nat := v.relocations.toList.map (·.1) ++ v.slots false

end View

/-- The finished file `b` means `v` to the loader. -/
structure Sound (b : ByteArray) (v : View) : Prop where
  framed : Framed b v
  placed : Placed b v
  directories : Directories b v
  imports : Imports (v.mapped b) v
  exports : Exports (v.mapped b) v
  relocations : Relocations (v.mapped b) v
  /-- No two writes at startup touch the same byte. -/
  writes : (v.startupWrites.map (·,v.machine.width)).Pairwise Apart
  /-- No two imports share a slot, or a DLL's handle. -/
  slots : (v.pointers.map (·,v.machine.width)).Pairwise Apart
  /-- Moving the image keeps delayed slots pointing at their code. -/
  delayed : v.fixed = false → ∀ a ∈ v.slots true, (a,v.machine.rebase) ∈ v.relocations.toList

/-- Add what the tables say to what the headers say. -/
def View.fill (h : View) (imports : List Import) (handles : List Nat) (name : Option String) (exports : List Export)
    (relocations : List (Nat × Nat)) : View :=
  { h with imports := imports.toArray, handles := handles.toArray, exportName := name, exports := exports.toArray
           relocations := relocations.toArray }

theorem headers_frame (b : ByteArray) (m : Machine) :
    (headers b m).frame = headers b (headers b m).machine := rfl

theorem Framed.fill {b : ByteArray} {h : View} (f : Framed b h) {i d n e r} : Framed b (h.fill i d n e r) :=
  ⟨f.dos,f.aligned,f.magic,f.machine,f.width,f.room,f.read,f.complete,f.fits,f.reserved,f.sum,f.symbols⟩

theorem Placed.fill {b : ByteArray} {h : View} (p : Placed b h) {i d n e r} : Placed b (h.fill i d n e r) :=
  ⟨p.aligns,p.header,p.adjacent,p.stored,p.separate,p.base,p.commits,p.entry⟩

theorem Directories.fill {b : ByteArray} {h : View} (t : Directories b h) {i d n e r} :
    Directories b (h.fill i d n e r) := ⟨t.each,t.debug⟩

private theorem Imports.fill {b : ByteArray} {h : View} {now : List Import} {later : List (Import × Nat)} {n e r}
    (a : Listed (h.mapped b) (Startup (h.mapped b) h.machine.width (h.directory 12)) 20 (h.directory 1) now)
    (c : Listed (h.mapped b) (Delayed (h.mapped b) h.base h.machine.width) 32 (h.directory 13) later) :
    Imports ((h.fill (now ++ later.map (·.1)) (later.map (·.2)) n e r).mapped b)
      (h.fill (now ++ later.map (·.1)) (later.map (·.2)) n e r) :=
  ⟨now,later,rfl,rfl,a,c⟩

private theorem Exports.fill {b : ByteArray} {h : View} {i d r} {n : Option String} {e : List Export}
    (ok : match n with
      | none => h.directory 0 = (0,0) ∧ e = []
      | some name => h.directory 0 ≠ (0,0) ∧ ∃ ts ns, Exported (h.mapped b) (h.directory 0) name e ts ns) :
    Exports ((h.fill i d n e r).mapped b) (h.fill i d n e r) := by
  cases n <;> exact ok

/-- Read and check a finished file. -/
def inspect (b : ByteArray) : Result {v // Sound b v} := do
  -- Repeated below, but the machine is not worth reading without them.
  let _ ← rule (Elf.number b 0 2 = 0x5a4d) "no DOS signature"
  let _ ← rule (64 ≤ signature b ∧ 4 ∣ signature b) "misplaced PE header"
  let _ ← rule (Elf.number b (signature b) 4 = 0x4550) "no PE signature"
  let code := Elf.number b (signature b+4) 2
  let some machine := [Machine.i386,.x64,.arm64].find? (·.code == code) | throw s!"unsupported machine {code}"
  -- A damaged count could ask for billions of rows.
  let _ ← rule (Elf.number b (optional b+76+4*machine.width) 4 ≤ 16) "too many directories"
  let h := headers b machine
  let framed ← framed b h (headers_frame b machine)
  let placed ← placed b h
  let directories ← directed b h
  let m := h.mapped b
  let w := machine.width
  let ⟨now,hn⟩ ← importList m 20 (h.directory 1) "import directory" (startup m w (h.directory 12))
  let ⟨later,hl⟩ ← importList m 32 (h.directory 13) "delayed import directory" (delayed m h.base w)
  let ⟨(name,exports),he⟩ ← (if none_ : h.directory 0 = (0,0) then .ok ⟨(none,[]),none_,rfl⟩ else do
    let ⟨x,hx⟩ ← exported m (h.directory 0)
    return ⟨(some x.1,x.2),none_,hx⟩ : Result {x : Option String × List Export // match x.1 with
      | none => h.directory 0 = (0,0) ∧ x.2 = []
      | some name => h.directory 0 ≠ (0,0) ∧ ∃ ts ns, Exported m (h.directory 0) name x.2 ts ns})
  let ⟨relocations,hr⟩ ← blocks m ((h.directory 5).1+(h.directory 5).2) ((h.directory 5).2/8+1) (h.directory 5).1
  let v := h.fill (now ++ later.map (·.1)) (later.map (·.2)) name exports relocations
  let pointers ← rule (∀ r ∈ v.relocations.toList, r.2 = v.machine.rebase ∧
    ((m.region r.1 v.machine.width).bind (·.position r.1 v.machine.width)).isSome)
    "a base relocation has the wrong type or is not in stored memory"
  let fixed ← rule (v.fixed → v.relocations.toList = [] ∧ v.protections.testBit 6 = false)
    "an image without relocations has some or asks to be moved"
  let writes ← apart (v.startupWrites.map (·,v.machine.width)) "base relocations and imports overlap"
  let slots ← apart (v.pointers.map (·,v.machine.width)) "two imports share a slot or a handle"
  let delayed ← rule (v.fixed = false → ∀ a ∈ v.slots true, (a,v.machine.rebase) ∈ v.relocations.toList)
    "a delayed import address is not rebased"
  return ⟨v,framed.down.fill,placed.down.fill,directories.down.fill,Imports.fill hn hl,
    Exports.fill he,⟨hr,pointers.down,fixed.down⟩,writes.down,slots.down,delayed.down⟩

end PeLink
