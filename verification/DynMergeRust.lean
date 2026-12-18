-- Section naming, ordering and growth contract checked against Aeneas.
import Std

namespace Relr.Dynamic.Merge
abbrev Name := List Nat
def str (s : String) := s.toUTF8.data.toList.map UInt8.toNat
def dotted (a b : Name) := a == b || (a ++ [46]).isPrefixOf b

namespace Rust

def nops : List Name := [[144],
    [102, 144],
    [15, 31, 0],
    [15, 31, 64, 0],
    [15, 31, 68, 0, 0],
    [102, 15, 31, 68, 0, 0],
    [15, 31, 128, 0, 0, 0, 0],
    [15, 31, 132, 0, 0, 0, 0, 0],
    [102, 15, 31, 132, 0, 0, 0, 0, 0],
    [102, 46, 15, 31, 132, 0, 0, 0, 0, 0]]

def stems : List Name := [str ".text",
    str ".tbss",
    str ".tdata",
    str ".data.rel.ro",
    str ".data",
    str ".rodata",
    str ".srodata",
    str ".bss",
    str ".init_array",
    str ".fini_array",
    str ".gcc_except_table",
    str ".ldata",
    str ".lrodata",
    str ".lbss"]

def linkonce : List (Name × Name) := [(str "t",str ".text"),
    (str "td",str ".tdata"),
    (str "tb",str ".tbss"),
    (str "r",str ".rodata"),
    (str "d",str ".data"),
    (str "s",str ".data"),
    (str "b",str ".bss"),
    (str "sb",str ".bss"),
    (str "l",str ".ldata"),
    (str "lr",str ".lrodata"),
    (str "lb",str ".lbss"),
    (str "wi",str ".debug_info"),
    (str "armexidx",str ".ARM.exidx"),
    (str "armextab",str ".ARM.extab")]

def canonical (name : Name) : Name := Id.run do
  if name == str "LARGE_COMMON" then return str ".lbss"
  if name == str ".tcommon" then return str ".tbss"
  if let some stem := stems.find? (fun s => dotted s name) then return stem
  for s in [str ".ARM.exidx",str ".ARM.extab"] do
    if s.isPrefixOf name then return s
  if dotted (str ".gnu.linkonce.d.rel.ro") name then return str ".data.rel.ro"
  let base := str ".gnu.linkonce."
  if base.isPrefixOf name then
    return (linkonce.lookup ((name.drop base.length).takeWhile (· != 46))).getD name
  return name

def ranked (name : Name) (fallback : Nat) (rows : List (Name × Bool × Nat)) :=
  ((rows.find? fun (s,starts,_) => if starts then s.isPrefixOf name else name == s).map
    fun r => r.2.2).getD fallback

def roRows : List (Name × Bool × Nat) := [(str ".interp",false,3),
    (str ".note",true,4),
    (str ".hash",false,5),
    (str ".gnu.hash",false,5),
    (str ".dynsym",false,6),
    (str ".dynstr",false,7),
    (str ".gnu.version",true,8),
    (str ".rela.dyn",false,13),
    (str ".rela.plt",false,13),
    (str ".relr.dyn",false,13),
    (str ".relr.auth.dyn",false,13),
    (str ".rel.dyn",false,13),
    (str ".rel.plt",false,13),
    (str ".dynamic",false,14),
    (str ".got",false,14),
    (str ".lrodata",false,15),
    (str ".eh_frame_hdr",false,29),
    (str ".eh_frame",false,29),
    (str ".rodata",true,27),
    (str ".rodata.",true,27),
    (str ".gcc_except_table",true,28)]

def ro (name : Name) := ranked name 27 roRows

def rxRows : List (Name × Bool × Nat) := [(str ".init",false,20),
    (str ".plt",false,21),
    (str ".glink",false,21),
    (str ".text",false,22),
    (str ".fini",false,26)]

def rx (name : Name) := ranked name 24 rxRows

def zeroRows : List (Name × Bool × Nat) := [(str ".data.rel.ro",false,34),
    (str ".bss.rel.ro",false,34),
    (str ".lbss",false,42)]

def zero (name : Name) := ranked name 40 zeroRows

def rwRows : List (Name × Bool × Nat) := [(str ".preinit_array",false,31),
    (str ".init_array",false,32),
    (str ".fini_array",false,33),
    (str ".ctors",false,33),
    (str ".dtors",false,33),
    (str ".jcr",false,33),
    (str ".dynamic",false,34),
    (str ".data.rel.ro",false,34),
    (str ".bss.rel.ro",false,34),
    (str ".got",false,34),
    (str ".toc",false,34),
    (str ".got2",false,34),
    (str ".got.plt",false,35),
    (str ".plt",false,35),
    (str ".iplt",false,35),
    (str ".data",false,36),
    (str ".ldata",false,41)]

def rw (name : Name) := ranked name 37 rwRows

def rank (n : Name) (flags kind : Nat) : Nat :=
  if flags &&& 2 == 0 then 100
  else if flags &&& 0x10000404 == 0x10000000 then
    if flags &&& 1 == 0 then 15 else if kind == 8 then 42 else 41
  else if flags &&& 1 == 0 then (if flags &&& 4 == 0 then ro n else rx n)
  else if flags &&& 1024 != 0 then (if kind == 8 then 30 else 29)
  else if kind == 8 then zero n
  else if flags &&& 4 != 0 && [str ".plt",str ".iplt"].contains n then 37
  else rw n

def reserve (size : Nat) :=
  if size == 0 || size > 2^63-32 then size else
  let need := size + size/2 + 48
  let base := 2^(need-1).log2
  let mid := base+base/2
  if need ≤ mid then mid else base*2

def eligible (kind flags : Nat) (out : Name) :=
  kind == 1 && flags &&& 4 != 0 && (str ".text").isPrefixOf out

def room (kind flags : Nat) (out : Name) (size : Nat) :=
  if eligible kind flags out then reserve size else size

def traps (lld : Bool) (name : Name) := lld && ![str ".init", str ".fini"].contains name

def bytes (size deleted : Nat) := size - deleted
def advance (start reserved : Nat) := start + reserved

end Rust
end Relr.Dynamic.Merge
