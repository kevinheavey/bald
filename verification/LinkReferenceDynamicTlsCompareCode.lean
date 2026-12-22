import LinkReferenceDynamicTlsRuntime

/-! Locate each exported function independently. Compare all its bytes
outside the input TLS sequences, then decode each sequence and its
resolver from the other image's own load map and symbol table. -/
namespace LinkReference.Dynamic.TlsCompare
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic (memory)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record permission)
open Relr.Dynamic.PltX86 (rip disp fits)
open TlsUse (Use Model RowsAt viaGot resolverName loader)

def initial (o : Image) := memory o.src o.dir

def Code (o : Image) (rs : List Record) (p n : Nat) :=
  permission o p n 0 = true ∧ permission o p n 1 = false ∧ p+n < 2^64 ∧
  (Relr.Mapping.mapRange o.dir.ss o.src.bytes.size p n).isSome = true ∧
  ∀ r ∈ rs, r.offset + TlsUse.width r ≤ p ∨ p+n ≤ r.offset

instance (o rs p n) : Decidable (Code o rs p n) := by
  unfold Code
  infer_instance

def Target (o : Image) (p dst : Nat) :=
  fits dst (p+4) ∧ peek 4 (initial o) p = disp dst (p+4)

def Service (o : Image) (i : Nat) :=
  o.raw[i]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
  o.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩)

instance (o i) : Decidable (Service o i) := by
  unfold Service
  infer_instance

/-- ENDBR64 precedes the jump in a split x86-64 PLT. -/
def opcode (m : File) (p : Nat) := if peek 4 m p == 0xfa1e0ff3 then p+4 else p

theorem begins (m : File) (p : Nat) : p ≤ opcode m p := by
  unfold opcode
  split <;> omega

/-- For a direct call, include the landing instruction in the
checked range. A GOT-indirect GD call does not use a PLT entry. -/
def Resolver (o : Image) (rs : List Record) (u : Use) (p stub cell i : Nat) :=
  Service o i ∧ Code o rs (p+8) 4 ∧
  if viaGot u.callKind then
    Target o (p+8) cell ∧ Record.mk cell 6 i 0 false ∈ rs
  else
    let q := opcode (initial o) stub
    Target o (p+8) stub ∧ Code o rs stub (q+6-stub) ∧ peek 2 (initial o) q = 0x25ff ∧
    Target o (q+2) cell ∧
    (Record.mk cell 6 i 0 false ∈ rs ∨ Record.mk cell 7 i 0 true ∈ rs)

def original (u : Use) (m : File) (p : Nat) :=
  read m (p-u.before.length) u.before.length = u.before ∧
    read m (p+4) u.after.length = u.after

instance (u m p) : Decidable (original u m p) := by
  unfold original
  infer_instance

/-- GD becomes mov %fs:0,%rax followed by add name@GOTTPOFF(%rip),%rax.
The descriptor form loads the offset and replaces the call with a NOP.
The subsequent add of the thread pointer stays in the caller. -/
def Rewrite (u : Use) (m : File) (p : Nat) :=
  (u.slot.model = .gd ∧ read m (p-4) 12 =
    [0x64,0x48,0x8b,0x04,0x25,0,0,0,0,0x48,0x03,0x05]) ∨
  (u.slot.model = .desc ∧ read m (p-3) 3 = [0x48,0x8b,0x05] ∧ read m (p+4) 2 = [0x66,0x90])

structure Access where
  pc : Nat
  relaxed : Bool
  slot : Nat
  sym : Nat
  plt : Bool
  stub : Nat
  cell : Nat
  helper : Nat

def Access.model (a : Access) (u : Use) : Model := if a.relaxed then .ie else u.slot.model

def Access.field (a : Access) (u : Use) :=
  a.pc + if a.relaxed && u.slot.model == .gd then 8 else 0

def Access.Installed (a : Access) (o : Image) (rs : List Record) (u : Use) (pie := false) :=
  (if a.relaxed then Rewrite u (initial o) a.pc else original u (initial o) a.pc) ∧
  Code o rs (a.field u) 4 ∧ Target o (a.field u) a.slot ∧
  a.sym ≠ 0 ∧ o.raw[a.sym]? = some ⟨u.slot.name,0x16,0,0,0⟩ ∧
  o.ver.entries[a.sym]? = some none ∧ RowsAt (a.model u) a.slot a.sym a.plt rs ∧
  -- DF_STATIC_TLS is required on a DSO with IE accesses. A PIE's
  -- direct dependencies already belong to the startup TLS set.
  (a.model u = .ie → (pie || ((o.dir.ts.lookup 30).getD 0).testBit 4) = true) ∧
  (a.model u = .gd → Resolver o rs u a.pc a.stub a.cell a.helper)

instance (a : Access) (o rs u pie) : Decidable (a.Installed o rs u pie) := by
  unfold Access.Installed original Rewrite Resolver Target fits
  infer_instance

def covers (f : Export) (u : Use) :=
  f.value ≤ u.start && u.stop ≤ f.value+f.size

def Body (x : TlsUse.Image) (text : Piece) (f : Export) (entry : Nat) (m : File) :=
  ∀ i ∈ List.range f.size, text.content[f.value+i]? = some (m (entry+i)) ∨
    ∃ u ∈ x.sites, covers f u ∧ u.start ≤ f.value+i ∧ f.value+i < u.stop

instance (x text f entry m) : Decidable (Body x text f entry m) := by
  unfold Body
  infer_instance

def Caller (x : TlsUse.Image) (o : Image) (rs : List Record) (u : Use) (pc : Nat) :=
  (x.job.pieces.find? (·.label == ".text")).any fun text =>
    x.job.exports.any fun f => f.info == 0x12 && f.other == 0 && f.sect == text.sec.index &&
      f.value+f.size ≤ text.content.length && covers f u &&
      o.raw.indexed.any fun (i,d) =>
        d.name == f.name && d.info == 0x12 && d.visibility == 0 && d.shndx > 0 &&
        d.shndx < 0xff00 && o.size i == f.size && o.ver.entries[i]? == some none &&
        pc == d.value + (u.field-f.value) && decide (Code o rs d.value f.size) &&
        decide (Body x text f d.value (initial o))

def atPC (o : Image) (rs : List Record) (u : Use) (pc : Nat) : Access :=
  let m := initial o
  let relaxed := !decide (original u m pc)
  let sym := o.raw.findIdx (·.name == u.slot.name)
  let helper := o.raw.findIdx (·.name == resolverName)
  let dest := fun p => rip (p+4) (peek 4 m p)
  let a : Access := ⟨pc,relaxed,0,sym,false,0,0,helper⟩
  let slot := dest (a.field u)
  let stub := dest (pc+8)
  let cell := if viaGot u.callKind then stub else dest (opcode m stub+2)
  let plt := rs.any fun r => r.offset == slot && r.plt
  {a with slot,plt,stub,cell}

def locate (x : TlsUse.Image) (o : Image) (rs : List Record) (u : Use) :
    Except String Access := do
  let [f] := x.job.exports.filter (fun e => e.kind == 2 && covers e u)
    | throw "expected one sized TLS caller"
  let some d := o.raw.find? (·.name == f.name) | throw "missing TLS caller"
  let pc := d.value + (u.field-f.value)
  return atPC o rs u pc

end LinkReference.Dynamic.TlsCompare
