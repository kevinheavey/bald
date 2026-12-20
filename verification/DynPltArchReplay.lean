import DynPltArch
import DynParityProof

open Relr Relr.Dynamic Relr.Dynamic.Abi Relr.Dynamic.PltArch Relr.Elf Relr.Store

private def chars (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def compareEntry (s : Source) (plt size got gp sec : Nat) : Except String Unit := do
  let o ← Parity.parseObject s
  let t := o.hdr.arch
  let m := o.hdr.machine
  let [r] ← Parity.requests o true | throw "expected one PLT relocation"
  let site := r.row.site
  let some sym := o.symbols[r.index]? | throw "out of range JUMP_SLOT symbol"
  need (r.row.raw == t.jump && sym.name == chars "choose" && sym.versionName == some (chars "PARITY"))
    "wrong JUMP_SLOT or version"
  let v1 := m == 21 && !t.wordJump
  let n := t.width == 4
  let reserve := if m == 21 then (if v1 then 24 else 16)
    else if m == 243 || m == 258 then 2*t.width else 3*t.width
  need (site == (if m == 43 then plt+128 else gp+reserve)) "incorrect GOT slot"
  let header := match m with
    | 3 => if size == 80 then 48 else 16
    | 40 => 20 | 42 => 28 | 4 => 18 | 20 => 64 | 21 => if v1 then 80 else 64
    | 43 => 128 | _ => 32
  let e := plt+header
  need (Parity.executable o e && e < plt+size) "entry outside executable segment"
  let pc := Int.ofNat e
  let slot := Int.ofNat site
  let take := fun addr len big => Int.ofNat (value (order big (read o.mem addr len)))
  let be := t.be && ![40,183,243].contains m
  let words := fun addr count => (List.range count).map fun i => take (addr+4*i) 4 be
  let code := words e 4
  let a := code[0]!
  let b := code[1]!
  let initial := word t o.mem site
  if m != 43 && m != 21 && m != 3 then
    let lazy := if m == 42 then e+10 else if m == 22 then e+14 else plt
    need (initial == lazy) "lazy GOT landing address"
  match m with
  | 3 =>
    let u := fun p => take p 4 false
    if size == 80 then
      need (take e 2 false == 0xa150 && u (e+2) == slot &&
        [u (e+7),u (e+12),u (e+22)] == Rust.retpoline false plt pc &&
        o.mem (e+6) == 0xe8 && o.mem (e+11) == 0xe9 && o.mem (e+21) == 0xe9 &&
        initial == e+16 && o.mem initial == 0x68 && u (e+17) == 0) "i386 retpoline"
    else
      let separate := sec != 0
      let jmp := if separate then sec+4 else e
      let push := if separate then e+4 else e+6
      if separate then
        need (u e == 0xfb1e0ff3 && u sec == 0xfb1e0ff3 && initial == e) "split IBT pads"
      else need (initial == push) "classic lazy entry"
      let xs := [take jmp 1 false,take (jmp+1) 1 false,u (jmp+2),take push 1 false,
        u (push+1),take (push+5) 1 false,u (push+6)]
      need (xs == Rust.x86 false gp 0 plt pc (Rust.x86Size separate separate) &&
        x86Decode gp xs[1]! xs[2]! == slot) "i386"
  | 243 =>
    need (code == Rust.rv n pc slot && rvDecode pc a b == slot) "RISC-V"
    let h := words plt 8
    need (rvDecode plt h[0]! h[2]! == gp) "RISC-V resolver"
  | 258 =>
    need (code == Rust.la n pc slot && laDecode pc a b == slot) "LoongArch"
    let h := words plt 8
    need (laDecode plt h[0]! h[2]! == gp) "LoongArch resolver"
  | 183 =>
    need (code == Rust.a64 pc slot && a64Decode pc a b == slot &&
      page pc a + code[2]!/1024%4096 == slot) "AArch64"
    let h := words (plt+4) 3
    need (a64Decode (plt+4) h[0]! h[1]! == gp+16) "AArch64 resolver"
  | 40 =>
    let long := size == 40
    let xs := words e (if long then 5 else 4)
    let i := if long then 2 else 1
    need (xs == Rust.arm long pc slot && armDecode pc (if long then b else 0)
      xs[i]! xs[i+1]! xs[i+2]! == slot) "ARM"
    need ((plt+16+word t o.mem (plt+16))%4294967296 == gp) "ARM resolver literal"
  | 20 =>
    let xs := words (e+16) 5
    need (code == [0x7c0802a6,0x429f0005,0x7d8802a6,0x7c0803a6] &&
      xs == Rust.p32 pc slot ++ [0x818b0000,0x7d8903a6,0x4e800420] &&
      powerDecode (pc+8) xs[0]! xs[1]! % 4294967296 == slot) "PowerPC32"
  | 21 =>
    let base := Int.ofNat got + 32768
    let c := code[2]!
    let tail := code[3]!
    need (a == (if v1 then 0xf8410028 else 0xf8410018) &&
      [b,c] == Rust.toc v1 base slot && powerDecode base b c == slot &&
      tail == Rust.branch (pc+12) plt && branchDecode (pc+12) tail == plt) "PowerPC64"
    let shared := if v1 then [0xe98b0000,0xe84b0008,0x7d8903a6,0x4e800420] else [0x7d8903a6,0x4e800420]
    need (words plt shared.length == shared) "PowerPC64 tail"
    if !v1 then
      let twin := words (e+16) 4
      need (twin == Rust.power10 (pc+16) slot ++ shared &&
        prefixDecode (pc+16) twin[0]! twin[1]! == slot) "Power10"
  | 43 =>
    need ([a,b] == Rust.sparc plt pc && sparcDecode pc b == plt+32 &&
      words (e+8) 6 == List.replicate 6 0x01000000) "SPARC"
  | 42 =>
    let xs := [take e 2 be,take (e+20) 4 be,take (e+24) 4 be]
    need (xs == Rust.sh false gp 0 && shDecode false gp xs[1]! == slot &&
      take (e+16) 4 be == plt) "SH-4"
  | 22 =>
    let xs := [take e 1 be,take (e+1) 1 be,take (e+2) 4 be]
    need (xs == Rust.s390 pc slot && zDecode pc xs[2]! == slot &&
      zDecode (pc+22) (take (e+24) 4 be) == plt) "s390x"
  | 4 =>
    let d := take (e+10) 4 be
    need (((read o.mem (e+6) 4).map Int.ofNat ++ [d]) == Rust.m68 pc slot &&
      m68Decode pc d == slot) "m68k"
  | _ => throw "unexpected machine"

private def pack (xs : List Int) (base : Int) := xs.foldr (fun x v => x + base*v) 0

private def checkWriter (name : String) (data : List Int) : Except String Unit := do
  let i::plt::got::toc::slot::pc::xs := data | throw "bad writer report"
  let le := fun off => pack ((xs.drop off).take 4) 256
  let be := fun off => pack ((xs.drop off).take 4).reverse 256
  let ok := match name with
    | "X86" =>
      let fields := [xs[4]!,xs[5]!,le 6,xs[14]!,le 15,xs[19]!,le 20]
      fields == Rust.x86 true got i plt pc (Rust.x86Size true false) &&
        x86Decode got fields[1]! fields[2]! == slot &&
        le 0 == 0xfb1e0ff3 && le 10 == 0xfb1e0ff3
    | "Riscv32" | "Riscv32Be" => xs == Rust.rv true pc slot
    | "Riscv64" | "Riscv64Be" => xs == Rust.rv false pc slot
    | "LoongArch32" | "LoongArch64" => xs == Rust.la (name == "LoongArch32") pc slot
    | "Aarch64" | "Aarch64Be" =>
      xs == [0xd503245f] ++ (Rust.a64 (pc+4) slot).take 3 ++ [0xd503219f,0xd61f0220]
    | "ArmFar" =>
      xs[0]! == 0x46c04778 && ([0xe28fc,0xe24fc] : List Int).contains (xs[1]!/4096) &&
      ([0xe28cc,0xe24cc] : List Int).contains (xs[2]!/4096) && ([0xe5bcf,0xe53cf] : List Int).contains (xs[3]!/4096) &&
      armFarDecode pc xs[1]! xs[2]! xs[3]! == slot
    | "Arm" | "ArmBe" => xs == Rust.arm true pc slot
    | "Ppc32" => xs == Rust.p32 (pc-16) slot
    | "Ppc64" | "Ppc64Be" | "Ppc64V1" =>
      let v1 := name == "Ppc64V1"
      xs == [if v1 then 0xf8410028 else 0xf8410018] ++ Rust.toc v1 toc slot ++ [Rust.branch (pc+12) plt]
    | "Sh4" | "Sh4Be" =>
      let u := fun off =>
        let pair := (xs.drop off).take 2
        pack (if name == "Sh4Be" then pair.reverse else pair) 65536
      [xs[0]!,u 10,u 12] == Rust.sh true got i && shDecode true got (u 10) == slot
    | "Sparc64" => xs == Rust.sparc plt pc && slot == pc
    | "S390x" => [xs[0]!,xs[1]!,be 2] == Rust.s390 pc slot &&
      zDecode (pc+22) (be 24) == plt && be 28 == i*24
    | "M68k" => (xs.drop 6).take 4 ++ [be 10] == Rust.m68 pc slot && be 2 == i*12
    | _ => false
  need ok s!"{name} mismatch {data}"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture path")
  let dir := System.FilePath.mk root
  let rows := (← IO.FS.readFile (dir / "index")).trimAscii.toString.splitOn "\n"
  unless rows.length == 24 && (rows.map (fun r => (r.splitOn " ").head!)).eraseDups.length == 24 do
    throw (IO.userError "incomplete PLT matrix")
  for row in rows do
    let path :: rest := row.splitOn " " | throw (IO.userError "invalid path")
    let some [plt,size,got,gp,sec,changed] := rest.mapM String.toNat? | throw (IO.userError "invalid layout")
    let bytes ← IO.FS.readBinFile (dir / path)
    let src := Source.mk bytes 0 (some (chars "main"))
    if let .error e := compareEntry src plt size got gp sec then throw (IO.userError s!"{path} {e}")
    let bad := {src with bytes := bytes.set! changed (bytes[changed]! ^^^ 1)}
    if let .ok _ := compareEntry bad plt size got gp sec then throw (IO.userError s!"{path} accepted corrupt PLT")
  let samples := (← IO.FS.readFile (dir / "writers")).trimAscii.toString.splitOn "\n"
  unless samples.length == 370 do throw (IO.userError "incomplete writer sample")
  for sample in samples do
    let name :: raw := sample.splitOn " " | throw (IO.userError "missing writer")
    let some data := raw.mapM String.toInt? | throw (IO.userError "bad writer word")
    if let .error e := checkWriter name data then throw (IO.userError e)
  IO.println "Matched 24 linked stubs and 370 production PLT entries on 20 targets, rejected 24 mutations"
