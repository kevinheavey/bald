import LinkTargetRecord
import LinkTargetScan

/-! Pair the translated resolver's target with the relocation via
Rela::resolve, then run the generated apply with those exact arguments.
The caller supplies no kind, addend or write offset. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Resolved := _root_.bald_elf_replace_reloc.Target

def copyTarget : core.marker.Copy Resolved := { cloneInst := { clone := fun t => ok t } }

/-- Materialize just the selected slot of the target array. -/
def slots {n : Nat} (size : n ≤ Std.Usize.max) (i : Nat) (t : Target) :
    Slice (Option Resolved) :=
  Slice.from ((List.replicate n none).set i (some (exportTarget t))) (by simpa using size)

def staticMode : bald_elf_replace_reloc.Context := ⟨false,false,false,false,none⟩

noncomputable def patchRecord {n : Nat} (size : n ≤ Std.Usize.max) (row : Raw) (q : Query) (s : Sym)
    (buffer : Buffer) (addr : Std.U64) (exec : Bool) : Result (Option LinkRepair.Extracted.Reply) := do
  let computed ← q.run s
  match computed with
  | .Err _ => ok none
  | .Ok t =>
    let resolved ← bald_elf_replace_elf.Rela.impl.resolve copyTarget row (slots size row.sym.val t)
    match resolved with
    | none => ok none
    | some (args,chosen) =>
      let result ← bald_elf_replace_reloc.apply buffer addr exec args chosen staticMode
      ok (some result)

theorem patch_slot {n : Nat} (size : n ≤ Std.Usize.max) {row : Raw} (idx : row.sym.val < n)
    {q : Query} {s : Sym} {u : Use} (mode : u.context = staticMode)
    (kind : row.kind = code u.kind) (off : row.offset = u.offset) (add : row.addend = u.addend)
    {t : Target} (run : q.run s = ok (.Ok t)) {dst : Buffer}
    (stored : execute q s u = ok (.ok (.Ok none,dst))) :
    patchRecord size row q s u.buffer u.base u.exec = ok (some (.Ok none,dst)) := by
  rw [execute,run,bind_ok] at stored
  rw [patchRecord,run,bind_ok]
  have get : (slots size row.sym.val t).val[row.sym.val]? = some (some (exportTarget t)) := by
    simp [slots,idx]
  simp only [rela_resolve,get,Option.join_some,Option.map_some,bind_ok,kind,off,add,← mode]
  cases app : bald_elf_replace_reloc.apply u.buffer u.base u.exec
      (code u.kind,u.offset,u.addend) (exportTarget t) u.context <;>
    simp [app] at stored ⊢
  exact stored

end LinkReference.Binding
