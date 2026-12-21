import LinkReferenceScriptInputs

/-! Section names select conventional input families and script rules.
Section type and flags determine which ones can be laid out as bytes. -/
namespace LinkReference
open LinkObjects

/-- Only ASCII C identifiers admit automatic section bounds. -/
def identifier : List Nat → Bool
  | [] => false
  | c :: cs =>
    let alpha := fun n : Nat => n == 95 || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)
    alpha c && cs.all fun n => alpha n || (48 ≤ n && n ≤ 57)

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
  let custom := (machine == 62 && (identifier n || (rs.isNone && application name))) ||
    (!n.isEmpty && Packing.ScriptLayout.named rs name)
  match flags &&& 0x407, kind with
  | 0x403, 1 => family ".tdata"
  | 0x403, 8 => family ".tbss"
  | 6, 1 => family ".text" || custom
  | 2, 1 => family ".rodata" || (riscv && family ".srodata") || isUnwind n || custom
  | 2, 0x70000001 => isUnwind n
  | 3, 1 => family ".data" || (riscv && family ".sdata") || custom
  | 3, 14 | 3, 15 | 3, 16 => machine == 62 && (LinkArrays.family n).any (·.kind == kind)
  | 3, 8 => family ".bss" || (riscv && family ".sbss") || custom
  | _, _ => false

/-- A name match cannot grant write and execute access together or
turn uninitialized storage into executable code. -/
theorem ordinary_permissions {rs n flags kind machine}
    (ok : ordinarySection rs n flags kind machine) :
    (flags &&& 0x407 = 6 ∧ kind = 1) ∨
    (flags &&& 0x407 = 2 ∧ (kind = 1 ∨ kind = 0x70000001)) ∨
    (flags &&& 0x407 = 3 ∧ (kind = 1 ∨ kind = 8 ∨ LinkArrays.isArray kind)) ∨
    (flags &&& 0x407 = 0x403 ∧ (kind = 1 ∨ kind = 8)) := by
  unfold ordinarySection at ok
  dsimp only at ok
  split at ok <;> simp_all [LinkArrays.isArray]

end LinkReference
