import PeLinkMachine

/-! What a DLL that exports every definition leaves out all the same. The claim about whole links and the Lean linker share these rules, which
are those of LLD 23 and GNU ld. See clanker-docs/pe-link-claim.md.

Both lists are the ones that Bald's filter has (`bald-pe-auto-export`), which names `AutoExporter` of LLD and `autofilter_symbollist_i386` of BFD as its sources. Every
name of them is also a string in the programs of LLD 23.1.1 and GNU ld 2.41.90. `shared` in pe_link_claim.py compares all of them with what the
linkers do, and that test decides, since a mistake here doesn't show between the claim and the Lean linker. -/
namespace PeLink

/-- What no DLL exports on its own, since it belongs to the linker or to the runtime of C and C++. -/
structure Reserved where
  names : List String
  prefixes : List String
  suffixes : List String := ["_NULL_THUNK_DATA","_iname"]
  /-- Without what follows the dot. -/
  libraries : List String
  objects : List String
  /-- GNU ld ends the name of a library at its first dot, and has no name without one. Its `objects` count in a library too. -/
  bfd : Bool := false

/-- The rule of LLD, for names as they are in symbol tables. -/
def lldReserved (m : Machine) : Reserved where
  names := if m == .i386 then "_DllEntryPoint@12 _DllMain@12 _DllMainCRTStartup@12 __NULL_IMPORT_DESCRIPTOR ___dso_handle __fmode __impure_ptr \
      __load_config_used __pei386_runtime_relocator _do_pseudo_reloc _environ _impure_ptr".splitOn " "
    else "DllEntryPoint DllMain DllMainCRTStartup __NULL_IMPORT_DESCRIPTOR __chpe_metadata __dso_handle _fmode _impure_ptr _load_config_used \
      _pei386_runtime_relocator do_pseudo_reloc environ impure_ptr".splitOn " "
  prefixes := m.decorate "_head_" :: ". __IMPORT_DESCRIPTOR_ __builtin_ __imp_ __nm_ __os_arm64x_ __profc_ __profd_ __profvp_ __rtti_".splitOn " "
  libraries := ["builtins","profile"].flatMap (fun n => ["","-x86_64","-i386","-aarch64","-arm"].map (s!"libclang_rt.{n}" ++ ·)) ++
    "libc++ libc++abi libcygwin libflang_rt.runtime libg2c libgcc libgcc_s libgcj libmingw32 libmingwex libmsvcrt libmsvcrt-os libmsys-2.0 \
     libobjc libpthread libstdc++ libsupc++ libucrt libucrtapp libucrtbase libunwind libwinpthread".splitOn " "
  objects := "crt0.o crt1.o crt1u.o crt2.o crt2u.o crtbegin.o crtend.o dllcrt1.o dllcrt2.o gcrt0.o gcrt1.o gcrt2.o".splitOn " "

/-- The rule of GNU ld, for names as C has them. It exports what libraries for threads and `libunwind` define. -/
def gnuReserved (m : Machine) : Reserved where
  names := "cygwin_crt0 cygwin_premain0 cygwin_premain1 cygwin_premain2 cygwin_premain3 \
      _NULL_IMPORT_DESCRIPTOR _pei386_runtime_relocator do_pseudo_reloc impure_ptr _impure_ptr _fmode environ __dso_handle".splitOn " " ++
    if m == .i386 then "DllEntryPoint@0 DllMain@12 DllMainCRTStartup@12 cygwin_attach_dll _cygwin_dll_entry@12 _cygwin_crt0_common@8 _cygwin_noncygwin_dll_entry@12".splitOn " "
    else "DllEntryPoint DllMain DllMainCRTStartup _cygwin_dll_entry _cygwin_crt0_common _cygwin_noncygwin_dll_entry".splitOn " "
  prefixes := ". __rtti_ __builtin_ __nm_ _head_ _IMPORT_DESCRIPTOR_".splitOn " "
  libraries := "libgcc libgcc_s libstdc++ libmingw32 libmingwex libg2c libsupc++ libobjc libgcj libmsvcrt libmsvcrt-os libucrt libucrtbase \
    libcygwin".splitOn " "
  objects := "crt0.o crt1.o crt2.o dllcrt1.o dllcrt2.o gcrt0.o gcrt1.o gcrt2.o crtbegin.o crtend.o".splitOn " "
  bfd := true

def Reserved.has (r : Reserved) (name : String) : Bool := r.names.contains name || r.prefixes.any (name.startsWith ·) || r.suffixes.any (name.endsWith ·)

def Reserved.of (m : Machine) (bfd : Bool) : Reserved := if bfd then gnuReserved m else lldReserved m

/-- Whether a file belongs to the runtime: a member of the library `archive`, or none of any library. The names are without directories. -/
def Reserved.keeps (r : Reserved) (archive : Option String) (file : String) : Bool :=
  match archive with
  | none => r.objects.contains file
  | some a =>
    let parts := a.splitOn "."
    if r.bfd then parts.length > 1 && r.libraries.contains parts.head! || r.objects.contains file
    else r.libraries.contains (if parts.length > 1 then ".".intercalate parts.dropLast else a)

/-- The names in a list of an option. Only GNU ld ends them at a colon too. -/
def listItems (bfd : Bool) (s : String) : List String :=
  ((s.splitOn ",").flatMap fun s => if bfd then s.splitOn ":" else [s]).filter (!·.isEmpty)

/-- The library and the name of a file, where a member of a library is `libx.a(member.o)`. -/
def origin (path : String) : Option String × String :=
  let parts := path.splitOn "("
  if path.endsWith ")" && parts.length > 1 then (some ("(".intercalate parts.dropLast),(parts.getLast!.dropEnd 1).toString) else (none,path)

/-- What defines a name does not share it: the runtime, or a library that `privates` names (`--exclude-libs` of GNU ld). LLD shares all of the
libraries `wholes`, those of `--whole-archive`. -/
def Reserved.hides (r : Reserved) (privates wholes : Array String) (path : String) : Bool :=
  let name := fun (path : String) => (path.splitOn "/").getLast!
  let (archive,file) := origin path
  !(!r.bfd && archive.any (wholes.contains ·)) && r.keeps (archive.map name) (name file) ||
    r.bfd && archive.any fun a => privates.any fun p => p.toLower == "all" || p == name a

end PeLink
