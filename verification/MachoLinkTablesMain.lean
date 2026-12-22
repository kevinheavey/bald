import MachoLinkTablesChain
import MachoLinkTablesExport
import MachoLinkTablesSign
import MachoLinkTablesStubs
import MachoLinkTablesUnwind

/-! Read the tables of a linked image, print what they say and write them
again. The test gives the places of the tables, and puts the new ones into
an image for LLVM's tools and a dyld emulator to read. -/
open MachoLink MachoLink.Tables CoreLink

def origin : Origin → String
  | .library i => s!"library {i}"
  | .self => "self"
  | .main => "main"
  | .flat => "flat"
  | .weak => "weak"

def hex (b : ByteArray) : String :=
  String.join (b.toList.map fun c =>
    let d := String.ofList (Nat.toDigits 16 c.toNat)
    if c < 16 then "0" ++ d else d)

def pointerLine (p : Pointer) : String :=
  let word := match p.word with
    | .rebase a => s!"rebase {a}"
    | .bind o n a optional => s!"bind {origin o} {n} {a}{if optional then " optional" else ""}"
  let auth := match p.auth with
    | none => ""
    | some a => s!" key {a.key} diversity {a.diversity}{if a.address then " address" else ""}"
  s!"pointer {p.address} high {p.high} {word}{auth}"

def exportLine (e : Export) : String :=
  let target := match e.target with
    | .regular a => s!"regular {a}"
    | .absolute v => s!"absolute {v}"
    | .threadLocal a => s!"thread-local {a}"
    | .reexport l n => s!"reexport {l} {n}"
    | .resolver s f => s!"resolver {s} {f}"
  s!"export {e.name} {target}{if e.weak then " weak" else ""}"

def unwindLine (u : Unwind) : String :=
  let optional := fun | none => "none" | some (a : Nat) => toString a
  s!"unwind {u.start} {u.encoding} {optional u.personality} {optional u.lsda}"

def nat (s : String) : IO Nat :=
  match s.toNat? with
  | some n => return n
  | none => throw (.userError s!"not a number: {s}")

/-- A segment as address,size,offset,stored. -/
def region (s : String) : IO Region := do
  match ← (s.splitOn ",").mapM nat with
  | [address,size,offset,stored] => return ⟨"",address,size,offset,stored,true,true,true⟩
  | _ => throw (.userError s!"bad segment {s}")

/-- Read the table in `file` at `p`, print it, and write a new one. -/
def table (image : Image) (file : ByteArray) (out kind : String) (numbers : List Nat) : IO Unit := do
  let show_ := fun (lines : List String) => IO.println ("\n".intercalate lines)
  let save := fun (b : ByteArray) => IO.FS.writeBinFile (System.FilePath.mk out / kind) b
  match kind, numbers with
  | "exports", [p,n] =>
    let all ← get (readExports image.base (← get (slice file p n)))
    show_ (all.map exportLine)
    save (← get (writeExports image.base all))
  | "fixups", [p,n] =>
    let all ← get (readFixups image (← get (slice file p n)) file)
    show_ (all.map pointerLine)
    let (b,words) ← get (writeFixups image all)
    unless apart file.size words do throw (.userError "words overlap")
    save (Tables.file b)
    IO.FS.writeBinFile (System.FilePath.mk out / "image") (putAll file words)
  | "unwind", [p,n] =>
    let t ← get (readUnwind image.base (← get (slice file p n)))
    show_ (t.rows.map unwindLine ++ [s!"unwind end {t.finish}"])
    save (Tables.file (← get (writeUnwind image.base t)))
  | "stubs", [p,address,n] =>
    let slots ← get (readStubs image.arch file n p address)
    show_ (slots.map fun s => s!"stub {s}")
    save (Tables.file (← get (writeStubs image.arch address slots)))
  | "signature", [p,n] =>
    let s ← get (readSignature (← get (slice file p n)))
    unless sealed file s.signature do throw (.userError "a page does not match its hash")
    let g := s.signature
    show_ [s!"signature {g.identifier} {g.flags} {g.limit} {g.page} {s.execBase} {s.execLimit} {s.execFlags}"]
    show_ (g.hashes.toList.map fun h => s!"page {hex h}")
    save (Tables.file (← get (writeSignature s)))
  | _, _ => throw (.userError s!"unknown table {kind}")

/-- One export of each kind, with names that share beginnings. Linkers
seldom write some of them. -/
def samples (base : Nat) : List Export := [
  ⟨"_name",.regular (base+0x1000),false⟩, ⟨"_names",.regular (base+0x4000),true⟩,
  ⟨"_na",.absolute 0xfedcba9876543210,false⟩, ⟨"_local",.threadLocal (base+0x2000),false⟩,
  ⟨"_lo",.reexport 0 "_lo",false⟩, ⟨"_long",.reexport 0 "_puts",true⟩,
  ⟨"_chosen",.resolver (base+0x3000) (base+0x3010),false⟩, ⟨"other",.regular base,false⟩]

def main : List String → IO UInt32
  | "sign" :: file :: out :: name :: numbers => do
    match ← numbers.mapM nat with
    | [flags,base,limit,kind] =>
      IO.FS.writeBinFile out (← get (sign (← IO.FS.readBinFile file) name flags base limit kind))
      return 0
    | _ => throw (.userError "bad signature fields")
  | ["samples",out,base] => do
    let base ← nat base
    IO.FS.writeBinFile out (← get (writeExports base (samples base)))
    IO.println ("\n".intercalate ((samples base).map exportLine))
    return 0
  | "tables" :: file :: out :: arch :: base :: segments :: tables => do
    let arch ← match arch with
      | "x86_64" => pure Arch.x64
      | "arm64" => pure Arch.arm64
      | "arm64e" => pure Arch.arm64e
      | a => throw (.userError s!"unknown architecture {a}")
    let image := { arch, base := ← nat base, segments := ← (segments.splitOn ":").mapM region : Image }
    let file ← IO.FS.readBinFile file
    for t in tables do
      match t.splitOn "=" with
      | [kind,at_] => table image file out kind (← (at_.splitOn ",").mapM nat)
      | _ => throw (.userError s!"bad table {t}")
    return 0
  | _ => do
    IO.eprintln "usage: tables FILE OUT ARCH BASE SEGMENTS KIND=PLACE... | sign FILE OUT NAME FLAGS BASE LIMIT KIND | samples OUT BASE"
    return 2
