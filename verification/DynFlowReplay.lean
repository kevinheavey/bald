import DynFlow

open Relr.Dynamic Relr.Dynamic.Flow

private def mixed (mode : Nat) : List Entry :=
  let imported := fun kind slot => Entry.mk kind slot true 3 7 32 0 false false
  let hidden := fun kind slot => Entry.mk kind slot true 2 8 33 0 false false
  let loc := fun kind slot => Entry.mk kind slot false 0 0 10 0 false false
  [imported .addr 24, imported .tp 32, hidden .tp 40, loc .tp 48,
   imported .dtp 56, hidden .dtp 64, imported .gd 72, hidden .gd 88,
   loc .ld 104, imported .desc 120, loc .desc 136,
   ⟨.tpAt,152,true,3,7,32,2^64-9,true,mode != 1⟩,
   ⟨.dtpAt,160,true,3,7,32,11,true,mode != 2⟩, loc .gd 168]

private def table (mode : Nat) : List Entry :=
  if mode < 3 then mixed mode else
  (List.range (if mode == 3 then 63 else if mode == 4 then 64 else 65)).map fun i =>
    let slot := 24 + 8*i + (if mode == 6 && i == 64 then 8 else 0)
    if mode == 8 && i == 64 then ⟨.dtp,slot,true,3,7,32,0,false,false⟩
    else ⟨.tp,slot,true,if mode == 7 && i == 64 then 0 else 3,7+i,32+i,0,false,false⟩

private def hexDigit (n : Nat) := Char.ofNat (if n < 10 then n+48 else n+87)

private def other (mode : Nat) : List Nat :=
  let inDyn := mode == 12 || mode == 15
  let standalone := mode == 16
  let plt := mode ≥ 14
  let ps : List Primary := [⟨8192,8,false⟩,⟨8200,9,true⟩]
  let aliases : List (Alias ps) := [⟨⟨1,by decide⟩,10,false⟩,⟨⟨1,by decide⟩,11,true⟩]
  let cfg : Cfg := ⟨4096,64,false,false,false,false,false⟩
  let tls := run cfg false 8 72 2048 [⟨.gd,32,true,3,7,32,0,false,false⟩]
  let dispatch := CfgMir.dispatch true false (mode == 13) false false
  let rows := if plt then
      if CfgMir.iplt true false true inDyn standalone false then
        [.iplt 0 0 123,.iplt 0 1 456] else []
    else if dispatch.isEmpty then []
    else copyRows ps aliases ++ tls.rows ++
      (if CfgMir.dyn false true inDyn then [.ifunc 0 0 123,.ifunc 0 1 456] else [])
  let imports := if plt ∨ dispatch.isEmpty then []
    else if CfgMir.importAction true false false = .emit then [CfgMir.glob 4096 24 7 0] else []
  let data := (imports ++ rows.map Emit.Mir.fields).flatMap (Relr.serialize 8 false)
  let start := if plt then 24 else 0
  List.replicate start 165 ++ data ++ List.replicate (2048-start-data.length) 165

private def dense (mode : Nat) : List Offer :=
  let indexed := (List.range 65).flatMap fun i =>
    let kind := if mode == 19 then Kind.tp else Kind.addr
    let e : Entry := ⟨kind,24+8*i,true,3,7+i,32+i,0,false,false⟩
    [Offer.mk e true true false true,Offer.mk e true true true false]
  if mode == 18 then indexed ++ [⟨⟨.tp,544,true,3,7,32,0,false,false⟩,false,true,false,true⟩]
  else indexed

private def result (mode bits : Nat) : String :=
  let has := fun mask => bits &&& mask != 0
  let cfg : Cfg := ⟨4096,64,has 16,has 8,has 2,has 1,has 4⟩
  let cap := if mode == 10 then 24+65*24-1 else if mode == 20 then 71 else 2048
  let start := if mode == 11 || mode == 21 then 2^64-1 else 24
  let storage := if mode == 19 then 2 else 0
  let indexed := mode ≥ 17 && mode < 20 && shortcut true true storage (dense mode)
  let t := run cfg indexed (if mode == 9 then 4 else 8) start cap
    (if mode ≥ 20 then [⟨.gd,24,true,3,7,32,0,false,false⟩]
     else if mode ≥ 17 then allocated storage (dense mode) else table mode)
  let rows := copied cap start t.rows
  let status := if rows.length < t.rows.length then 2 else if t.failed then 1 else 0
  let data := (Emit.Mir.stores start rows).flatMap Writer.Copy.bytes
  let combined := mode ≥ 12 && mode < 17
  let offset := if cfg.plt || combined then start else start + data.length
  let out := if combined then other mode else
    List.replicate (min start cap) 165 ++ data ++ List.replicate (cap-start-data.length) 165
  let hex := String.ofList (out.flatMap fun b => [hexDigit (b/16),hexDigit (b%16)])
  s!"{mode} {bits} {status} {offset} {if indexed then 1 else 0} {hex}"

def main : IO Unit := do
  for mode in [:22] do
    for bits in [:(if mode < 3 then 32 else 1)] do
      IO.println (result mode bits)
