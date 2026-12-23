import PeLinkResolve
import PeLinkExports

/-! MinGW linkers export every definition of a DLL when nothing chooses
what to export. The names left out are those of LLD: what the compiler's
own libraries and startup files define, and what importing makes. -/
namespace PeLink.Link
open CoreLink
open Std

private def ownLibraries : List String :=
  ["libc++","libc++abi","libclang_rt.builtins","libclang_rt.builtins-x86_64","libclang_rt.builtins-i386","libclang_rt.builtins-aarch64",
   "libclang_rt.builtins-arm","libclang_rt.profile","libclang_rt.profile-x86_64","libclang_rt.profile-i386","libclang_rt.profile-aarch64",
   "libclang_rt.profile-arm","libcygwin","libflang_rt.runtime","libg2c","libgcc","libgcc_s","libgcj","libmingw32","libmingwex","libmsvcrt",
   "libmsvcrt-os","libmsys-2.0","libobjc","libpthread","libstdc++","libsupc++","libucrt","libucrtapp","libucrtbase","libunwind","libwinpthread"]

private def ownObjects : List String :=
  ["crt0.o","crt1.o","crt1u.o","crt2.o","crt2u.o","crtbegin.o","crtend.o","dllcrt1.o","dllcrt2.o","gcrt0.o","gcrt1.o","gcrt2.o"]

private def ownPrefixes : List String :=
  [".","__IMPORT_DESCRIPTOR_","__builtin_","__imp_","__nm_","__os_arm64x_","__profc_","__profd_","__profvp_","__rtti_","_head_"]

private def ownNames : List String :=
  ["DllEntryPoint","DllMain","DllMainCRTStartup","__NULL_IMPORT_DESCRIPTOR","__chpe_metadata","__dso_handle","_fmode","_impure_ptr",
   "_load_config_used","_pei386_runtime_relocator","do_pseudo_reloc","environ","impure_ptr"]

/-- Whether the name itself allows an export. -/
def exportable (name : String) : Bool :=
  !ownNames.contains (Offered.killAt name) && !ownPrefixes.any (name.startsWith ·) && !name.endsWith "_iname" && !name.endsWith "_NULL_THUNK_DATA"

private def fileName (path : String) : String := (path.splitOn "/").getLast?.getD path

/-- Whether what a file defines can be exported. `privates` names libraries, or `ALL` of them. -/
def shares (privates : Array String) (path : String) : Bool :=
  if path.startsWith "<" then false else
  match (if path.endsWith ")" then path.splitOn "(" else [path]) with
  | archive::_::_ =>
    let name := fileName archive
    let stem := ".".intercalate (name.splitOn ".").dropLast
    !ownLibraries.contains stem && !privates.any fun p => p == "ALL" || p == name || p == stem
  | _ => !ownObjects.contains (fileName path)

/-- Every definition of the link that can be exported, by name. -/
def exportAll (m : Machine) (excluded privates : Array String) (r : Resolved) : Array Offered :=
  let excluded := HashSet.ofList excluded.toList
  -- The name without the underscore of i386.
  let plain := fun (s : String) => if s.startsWith "_" then (s.drop 1).toString else s
  let shared := r.files.map fun
    | .object o => shares privates o.path
    | .import _ => false
  let all := r.table.globals.toList.filterMap fun g => do
    let d ← g.chosen
    let .object o ← r.files[d.file]? | none
    let kind ← match d.claim with
      | .common _ => some ImportKind.data
      | .regular | .comdat .. =>
        match o.symbols[d.symbol]!.location with
        | .inside n => some (if o.sections[n]!.flags &&& 0x20000000 != 0 then .code else .data)
        | _ => none
      | _ => none
    let e : Offered := { name := if m == .i386 then plain g.name else g.name, symbol := g.name, link := g.name, kind }
    if shared[d.file]! && exportable e.name && g.name != "__NULL_IMPORT_DESCRIPTOR" && !ownPrefixes.any (g.name.startsWith ·) && !excluded.contains e.name && (r.table.find? ("__imp_" ++ g.name)).isNone then
      some e
    else none
  (all.mergeSort fun a b => decide (a.name ≤ b.name)).toArray

end PeLink.Link
