import LinkReferenceScriptInputs

/-! Section names select conventional input families and script rules.
Section type and flags determine which ones can be laid out as bytes. -/
namespace LinkReference
open LinkObjects

/-- The default static layout keeps application-defined names, including
punctuation. Do not reinterpret reserved table or metadata names as blobs,
or let an incompatible type through by treating a standard name as custom. -/
private def application (name : String) : Bool :=
  !name.isEmpty && ![".text", ".rodata", ".data", ".bss", ".tdata", ".tbss",
    ".eh_frame", ".eh_frame_hdr", ".preinit_array", ".init_array", ".fini_array",
    ".ctors", ".dtors", ".gnu.linkonce", ".note", ".dynamic", ".interp", ".dynsym",
    ".dynstr", ".got", ".plt", ".rel", ".rela", ".relr", ".symtab", ".strtab",
    ".shstrtab"].any fun base => name == base || name.startsWith (base ++ ".")

def ordinarySection (rs : Packing.ScriptLayout.Rules) (n : List Nat) (flags kind : Nat) (machine : Nat) : Bool :=
  let riscv := machine == 243
  let name := String.ofList (n.map Char.ofNat)
  let family := fun (base : String) => name == base || name.startsWith (base ++ ".")
  let custom := (machine == 62 && (sectionIdentifier n || LinkResolve.LinkOnce.ordinary n flags kind ||
      (rs.isNone && application name))) ||
    (!n.isEmpty && Packing.ScriptLayout.named rs name)
  match flags &&& 0x407, kind with
  | 0x403, 1 => family ".tdata"
  | 0x403, 8 => family ".tbss"
  | 6, 1 => family ".text" || (rs.isNone && startup n flags) || custom
  | 2, 1 => family ".rodata" || (riscv && family ".srodata") || isUnwind n || custom
  | 2, 0x70000001 => isUnwind n
  | 2, 8 => machine == 62 && (family ".rodata" || custom)
  | 2, 7 => LinkNote.family n && (rs.isNone || (rs.any Prod.snd && Packing.ScriptLayout.named rs name))
  | 3, 1 => (machine == 62 && (LinkArrays.legacy n).isSome) || family ".data" || (riscv && family ".sdata") ||
    (machine == 21 && name == ".toc") || custom
  | 3, 14 | 3, 15 | 3, 16 => machine == 62 && (LinkArrays.family n).any (·.kind == kind)
  | 3, 8 => family ".bss" || (riscv && family ".sbss") || custom
  | _, _ => false

/-- A name match cannot grant write and execute access together or
turn uninitialized storage into executable code. -/
theorem ordinary_permissions {rs n flags kind machine}
    (ok : ordinarySection rs n flags kind machine) :
    (flags &&& 0x407 = 6 ∧ kind = 1) ∨
    (flags &&& 0x407 = 2 ∧ (kind = 1 ∨ kind = 7 ∨ kind = 8 ∨ kind = 0x70000001)) ∨
    (flags &&& 0x407 = 3 ∧ (kind = 1 ∨ kind = 8 ∨ LinkArrays.isArray kind)) ∨
    (flags &&& 0x407 = 0x403 ∧ (kind = 1 ∨ kind = 8)) := by
  unfold ordinarySection at ok
  dsimp only at ok
  split at ok <;> simp_all [LinkArrays.isArray]

end LinkReference
