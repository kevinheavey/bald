import PeLinkRelocProofs

/-! Links single fields for `pe_link_reloc.py`. Each line gives a dialect,
a machine, a relocation type, B, P, S, whether S is absolute, O, N, the
addend of the record and the field's contents. The answer is the new
contents and its base relocation, or why there are none. -/
open CoreLink PeLink PeLink.Reloc

def maybe (s : String) : Result (Option Int) :=
  if s == "-" then .ok none else (s.toInt?).elim (.error s!"bad number {s}") (.ok ∘ some)

def answer (line : String) : Result String := do
  let [d,m,code,base,field,rva,absolute,origin,number,extra,word] :=
    (line.trimAscii.toString.splitOn " ") | .error "expected eleven words"
  let nat (s : String) : Result Nat := (s.toNat?).elim (.error s!"bad number {s}") .ok
  let int (s : String) : Result Int := (s.toInt?).elim (.error s!"bad number {s}") .ok
  let dialect ← match d with
    | "microsoft" => .ok Dialect.microsoft
    | "gnu" => .ok .gnu
    | _ => .error s!"bad dialect {d}"
  let machine ← match m with
    | "x64" => .ok Machine.x64
    | "i386" => .ok .i386
    | "arm64" => .ok .arm64
    | _ => .error s!"bad machine {m}"
  let place : Place := ⟨← nat base,← nat field⟩
  let target : Target := ⟨← int rva,absolute == "1",← maybe origin,(← maybe number).map Int.toNat⟩
  let extra ← int extra
  let word ← nat word
  match entry dialect machine (← nat code) with
  | .none => return "none"
  | .refused reason => return s!"refused {reason}"
  | .rule r =>
    match r.apply place target extra word with
    | .error e => return s!"error {e}"
    | .ok out =>
      let move := match r.rebase target with
        | .ok none => "-"
        | .ok (some k) => toString k
        | .error _ => "fixed"
      return s!"ok {r.field.width} {out} {move}"

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match answer line with
    | .ok s => IO.println s
    | .error e => IO.eprintln s!"{line.trimAscii}: {e}"; return 1
  return 0
