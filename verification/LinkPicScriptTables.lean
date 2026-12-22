import LinkPicAudit
import LinkPicDynamic
import DynHash

/-! Recover generated tables for an external scripted PIE. Their names
come from the ELF ABI. The dynamic directory, hash sizes and actual GOT
uses determine their extents independently of the reference producer. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkPlan Relr.Elf

namespace Tables

structure Row where
  part : Part
  base : Base

private def mapped (j : Job) (b : ByteArray) (id : Nat) (name : String)
    (addr size flags align : Nat) : ResultOf Row := do
  let some off := Relr.Mapping.mapRange (segments b) b.size addr size
    | throw s!"unmapped {name} in scripted PIE"
  let p := synthetic j (freshId j + id) name size flags align
  return ⟨p,⟨p.block.id,addr,off⟩⟩

private def required (ts : Tags) (tag : Nat) : ResultOf Nat := do
  let some value := ts.lookup tag | throw s!"missing dynamic tag {tag}"
  return value

/-- The SysV nchain or the checked extent of the dynamic symbol table
bounds the chains in GNU hash. Treat only mapped bytes as table data. -/
private def metadata (j : Job) (b : ByteArray) : ResultOf (Nat × List Row) := do
  let (w,ss,d,ts) ← Relr.Elf.directory b
  need (w == 8 && ts.lookup 11 == some 24) "expected ELF64 dynamic symbols"
  let (n,hashes) ← Relr.Dynamic.HashIndex.decode b ss ts
  let mut rows := [
    ← mapped j b 3 ".dynamic" d.vaddr d.filesz 3 8,
    ← mapped j b 5 ".dynstr" (← required ts 5) (← required ts 10) 2 1,
    ← mapped j b 6 ".dynsym" (← required ts 6) (24*n) 2 8]
  for h in hashes do
    match h.format with
    | .sysv =>
      let size := 8 + 4*(h.heads.size + h.limit)
      rows := rows ++ [← mapped j b 7 ".hash" (← required ts 4) size 2 4]
    | .gnu bloom _ =>
      let size := Relr.Dynamic.HashIndex.gnuPrefixSize bloom.size h.heads.size + 4*h.chains.size
      rows := rows ++ [← mapped j b 8 ".gnu.hash" (← required ts 0x6ffffef5) size 2 8]
  if let some t ← table b ss ts 36 35 37 8 then
    rows := rows ++ [← mapped j b 2 ".relr.dyn" t.address t.size 2 8]
  if let some t ← table b ss ts 7 8 9 24 then
    rows := rows ++ [← mapped j b 4 ".rela.dyn" t.address t.size 2 8]
  return (d.vaddr,rows)

private def expected (src : String) (j : Job) (size id : Nat) : Option Nat := do
  let p ← Packing.ScriptLayout.replay src j size
  p.groups.findSome? fun g => do
    let start ← g.requested
    let x ← (Packing.place start g.parts g.padding).find? fun x => x.part.block.id == id
    return x.addr

/-- A script that places the GOT may order slots differently. Account
for the whole dense range, with every slot recovered from its own use.
For an explicit GOTPLT, verify all three reserved x86-64 words at the
address computed by the script. There is no DT_PLTGOT in this subset. -/
def read (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) (src : String)
    (empty : Bool) : ResultOf (List Row) := do
  let some commands := Relr.Dynamic.Script.script src | throw "invalid PIE script"
  let rules := j.options.fileRules j.source.input commands
  let selected := fun p : Part => (Relr.Dynamic.Script.first rules p.scriptInput).isSome
  let keys := gotKeys j relax
  let got := synthetic j (freshId j) ".got" (8*keys.length) 3 8
  let plt := synthetic j (freshId j + 9) ".got.plt" 24 3 8
  need (!empty || (keys.isEmpty && selected got)) "nonempty GOT"
  let (dyn,tables) ← metadata j b
  let mut rows := tables.filter fun r => selected r.part
  if empty then
    -- LLD retains the zero-size output after relaxing the last GOT
    -- use. GNU mode can omit it. Both choices must place the reserved
    -- words, dynamic table and all original inputs at their actual VMAs.
    let rest := rows.map Row.part ++ (if selected plt then [plt] else [])
    let job := {j with parts := j.parts ++ [got] ++ rest}
    let some v := expected src job (Packing.ScriptLayout.tableSize b) got.block.id
      | throw "no requested empty GOT address"
    rows := ⟨got,⟨got.block.id,v,0⟩⟩ :: rows
  else if selected got then
    let addresses := (keys.map fun k => (x.slot k).address).mergeSort (· ≤ ·)
    if let some base := addresses.head? then
      need (addresses == List.range' base keys.length 8) "sparse scripted GOT"
      rows := (← mapped j b 0 ".got" base (8*keys.length) 3 8) :: rows
  if selected plt then
    let job := {j with parts := j.parts ++ rows.map Row.part ++ [plt]}
    let some v := expected src job (Packing.ScriptLayout.tableSize b) plt.block.id
      | throw "no requested GOTPLT address"
    let r ← mapped j b 9 ".got.plt" v 24 3 8
    need (number b r.base.file 8 == dyn && number b (r.base.file+8) 16 == 0)
      "wrong reserved GOTPLT words"
    rows := rows ++ [r]
  return rows

/-- Replay the same script for the input and generated contributions.
In particular, changing a requested address fails even if all original
input bytes and all relocation results are unchanged. -/
def Placed (j : Job) (b : ByteArray) (x : Placement) (rows : List Row) :=
  let out := {j with parts := j.parts ++ rows.map Row.part}
  let l := x.layout ++ rows.map Row.base
  let size := Packing.ScriptLayout.tableSize b
  DynamicMapped (loads b) ∧
  (∀ r ∈ rows, LinkReference.Placement (loads b) r.part r.base) ∧
  Positioned out l size ∧ Packing.PhysicalAt out (loads b) size ∧ ScriptFill.Matches out (loads b) b

instance (j b x rows) : Decidable (Placed j b x rows) := by unfold Placed; infer_instance

end Tables

def ScriptMapping (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :=
  match j.options.script with
  | none => Positioned j x.layout (Packing.ScriptLayout.tableSize b)
  | some src => ∃ empty ∈ [false,true],
      ∃ rows ∈ (Tables.read j b x relax src empty).toOption, Tables.Placed j b x rows

instance (j b x relax) : Decidable (ScriptMapping j b x relax) := by
  unfold ScriptMapping
  split <;> infer_instance

end LinkReference.Pic.Audit
