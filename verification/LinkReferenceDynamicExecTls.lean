import LinkReferenceDynamicPack

/-! Final TLS bindings in an x86-64 executable. A regular definition is
not preemptible, even if the caller was compiled for initial-exec.
Keep its original instruction and share one immutable offset per target. -/
namespace LinkReference.Dynamic.ExecTls
open Relr.Elf LinkLayout

structure Direct where
  source : String
  offset : Nat
  anchor : Anchor
  addend : Int
  wide : Bool

structure Indirect where
  offset : Nat
  anchor : Anchor
  opcode : List Nat

inductive Use where
  | direct (r : Direct)
  | indirect (r : Indirect)

def Use.start : Use → Nat
  | .direct r => r.offset
  | .indirect r => r.offset-3

def Use.stop : Use → Nat
  | .direct r => r.offset + if r.wide then 8 else 4
  | .indirect r => r.offset+4

def Use.source : Use → String
  | .direct r => r.source
  | .indirect _ => ".text"

def read (b : ByteArray) (s : Objects.Section) (x : Packing.Piece) (t : Anchor)
    (p : Nat) : Except String Use := do
  let k := number b (p+8) 4
  let off := number b p 8
  let a := signed64 (number b (p+16) 8)
  let source := Batch.family x.part
  need ([".text",".rodata",".data",".data.rel.ro"].contains source && off+(if k == 18 then 8 else 4) ≤ s.size)
    "out-of-section executable TLS use"
  if k == 22 then
    -- A compiler can combine loading the thread offset with adding it
    -- to a register that already holds the thread pointer.
    let q := s.start+off
    need (source == ".text" && off ≥ 3 && a == -4 && number b q 4 == 0 &&
      [0x48,0x4c].contains (bytes b (q-3)) && [0x8b,0x03].contains (bytes b (q-2)) &&
      bytes b (q-1) &&& 0xc7 == 5) "invalid executable GOTTPOFF instruction"
    return .indirect ⟨x.addr+off,t,Relr.Store.read (bytes b) (q-3) 3⟩
  need (k == 23 || k == 18) "expected executable TPOFF or GOTTPOFF"
  return .direct ⟨source,x.addr+off,t,a,k == 18⟩

def indirect (uses : List Use) :=
  uses.filterMap fun u => match u with
    | .direct _ => none
    | .indirect r => some r

def slots (uses : List Use) := ((indirect uses).map Indirect.anchor).eraseDups

def label := ".got.tpoff"

def reserve (uses : List Use) : List Piece :=
  let size := 8*(slots uses).length
  if size == 0 then [] else [⟨label,⟨0,1,2,0,size,0,0,0⟩,8,List.replicate size 0⟩]

def slot (uses : List Use) (m : Map) (a : Anchor) :=
  addr m label + 8*(slots uses).idxOf a

def slotField (uses : List Use) (m : Map) (tp : Nat) (a : Anchor) : Field :=
  let p := slot uses m a
  ⟨.abs64,p,p,a.address m,-(tp : Int)⟩

def Direct.field (m : Map) (tp : Nat) (r : Direct) : Field :=
  let p := addr m r.source + r.offset
  ⟨if r.wide then .abs64 else .signed32,p,p,r.anchor.address m,signed64 (r.addend-tp)⟩

def Indirect.field (uses : List Use) (m : Map) (r : Indirect) : Field :=
  let p := addr m ".text" + r.offset
  ⟨.pc32,p,p,slot uses m r.anchor,-4⟩

def Use.field (uses : List Use) (m : Map) (tp : Nat) : Use → Field
  | .direct r => r.field m tp
  | .indirect r => r.field uses m

def fields (uses : List Use) (m : Map) (tp : Nat) :=
  uses.map (Use.field uses m tp) ++ (slots uses).map (slotField uses m tp)

/-- PT_TLS can overlap the file position of the next writable section
at its NOBITS tail. Patch only the contributing file bytes. -/
def patch (m : Map) (fs : List Field) (p : Piece) : Piece :=
  let start := addr m p.label
  let ws := fs.filterMap fun f =>
    if start ≤ f.file && f.file + f.width ≤ start+p.content.length then
      some {f.write with offset := f.file-start} else none
  if ws.isEmpty then p else
    let data := Relr.Store.queue (fun i => p.content.getD i 0) ws
    {p with content := Relr.Store.read data 0 p.content.length}

def Protected (o : Relr.Dynamic.Dso) (n position width : Nat) :=
  Relr.Mapping.mapRange o.dir.ss n position width = some position ∧
    ∀ r ∈ o.rs, r.site+8 ≤ position ∨ position+width ≤ r.site

instance (o n p w) : Decidable (Protected o n p w) := by
  unfold Protected
  infer_instance

def Checked (uses : List Use) (m : Map) (tp : Nat) (fs : List Field)
    (safe : Nat → Nat → Prop) (b : ByteArray) :=
  (∀ f ∈ fields uses m tp, f ∈ fs ∧ safe f.file f.width) ∧
  ∀ r ∈ indirect uses,
    let p := addr m ".text" + r.offset
    let dest := slot uses m r.anchor
    Relr.Store.read (bytes b) (p-3) 3 = r.opcode ∧ safe (p-3) 3 ∧
      Relr.Dynamic.PltX86.fits dest (p+4) ∧ number b p 4 = Relr.Dynamic.PltX86.disp dest (p+4)

instance (uses m tp fs safe b) [∀ p n, Decidable (safe p n)] :
    Decidable (Checked uses m tp fs safe b) := by
  unfold Checked Relr.Dynamic.PltX86.fits
  infer_instance

def Installed (uses : List Use) (m : Map) (tp : Nat) (fs : List Field)
    (o : Relr.Dynamic.Dso) (b : ByteArray) :=
  Checked uses m tp fs (Protected o b.size) b

instance (uses m tp fs o b) : Decidable (Installed uses m tp fs o b) := by
  unfold Installed
  infer_instance

end LinkReference.Dynamic.ExecTls
