import LinkDemandSource
import LinkDemandRetry
import LinkRoundEvidence

/-! Replay the Rust producer rows, two size scans, adoption and final
publication. The ordinary image check follows the planner decision. -/
open LinkObjects LinkDemand LinkAdoption LinkReaders LinkRounds Relr.Elf
open LinkLayout Relr.Store

private abbrev Lines := List (List String)

private def rows (lines : Lines) (tag : String) :=
  lines.filterMap fun line => match line with
    | "BALD_DEMAND" :: event :: fields => if event == tag then some fields else none
    | _ => none

private def spelling (s : String) := key (s.toUTF8.data.toList.map UInt8.toNat)

private def definition (fields : List String) : ResultOf Definition := do
  let [name,addr,room,shared,goes,placed,size,published] := fields | throw "missing publication"
  let r : Definition := ⟨spelling name,⟨← LinkRounds.number addr,← LinkRounds.number room,← bit shared⟩,
    none,← bit goes,← LinkRounds.number placed,← LinkRounds.number size⟩
  need (r.entry.1 == (← LinkRounds.number published)) "public address"
  return r

private def frame (data : List ByteArray) (out : ByteArray) (lines : Lines) (lld : Bool) :
    ResultOf Snapshot := do
  let x ← LinkDemand.Elf.decode data
  let l ← placements x.job out
  need (decide (LinkDemand.Elf.Separated x l)) "overlapping input sections"
  let jumps ← (rows lines "jump").mapM fun r => do
    let [addr,dest] := r | throw "bad forwarding entry"
    let entry ← LinkRounds.number addr
    let some file := Forward.executable out entry 5 | throw "missing executable mapping"
    return Jump.mk (← LinkRounds.number dest) entry file
  let some j := LinkDemand.Elf.build x l lld out.size jumps | throw "unresolved live use"
  need (j.sizes.length == 2 && decide (Routes j)) "missing SIZE or invalid jump layout"
  return j

private def indexFor (f : Files) : Index :=
  let fp := fun n => (n % 3,0,0)
  let metadata := fun i => ((f.objects[i]?.map LinkClosure.names).getD []).map fp
  -- Every index hash collides. Exact name confirmation must still
  -- exclude the untouched third file.
  ⟨f.objects,metadata,fun i => f.edited.contains i,fp,fun _ => 0,fun _ => false⟩

private def scan (lines : Lines) (p : Attempt) (seen : List Nat) : ResultOf Unit := do
  let actual ← (rows lines "scan").mapM fun r => do
    let [name,n,prev] := r | throw "bad size scan"
    let old ← if prev == "-" then pure none else some <$> LinkRounds.number prev
    return (spelling name,← LinkRounds.number n,old)
  let want := (p.defs.filter fun r => !seen.contains r.key).map fun r => (r.key,r.size,p.previous r.key)
  need (actual == want) "previous image size or pending definitions"

private def check (a b : Snapshot) (old now headerBytes : ByteArray)
    (previousFiles data : List ByteArray) (lines : Lines) :
    ResultOf Unit := do
  let rounds := lines.filterMap fun xs => if xs.head? == some "BALD_ROUND" then some xs.tail else none
  let f : Files := ⟨["_start.o","entry.o","extra.o"],data,b.source.input.regular,[1],old.size⟩
  let t ← step f none rounds
  let header :: before :: _ :: required :: moving :: _ := rounds | throw "missing retry"
  let ["begin",_,_,rust,ordinary,x86,pie,dynamic] := header | throw "bad retry header"
  let start ← state f (← phase "before" before)
  let ks := LinkRounds.names (← phase "addresses" moving)
  let env : Env := ⟨old.size,← bit rust,← bit ordinary,← bit x86,← bit pie,← bit dynamic,true,true,
    LinkRounds.names (← phase "required" required),fun i => data[i]!.size,fun _ => none⟩
  let prev := LinkDemand.Elf.previous (← LinkDemand.Elf.globals old)
  let [[logged]] := rows lines "flag" | throw "missing SIZE cache bit"
  let some flag := LinkDemand.Elf.cacheFlag headerBytes | throw "cache header"
  need (flag && flag == (← bit logged)) "cache/header disagreement"
  let first := lines.takeWhile fun xs => xs.head? != some "BALD_ROUND"
  let last := lines.drop (first.length + rounds.length)
  let p : Attempt := ⟨← (rows first "row").mapM definition,prev,true⟩
  scan first p []
  need (ask p [] == some ks) "wrong movement request"
  let defs ← (rows last "row").mapM definition
  let planner : Planner := ⟨indexFor f,env,start,flag,prev,fun s =>
    if s.rounds == 0 then p.defs else defs⟩
  let some (generated,final) := planner.loop (initial start) 3 | throw "retry generation failed"
  need (generated.map (fun r => r.move.keys) == [ks] &&
    same final.toObjects t.toObjects && final.names == t.names) "computed rounds differ from Rust"
  let w := planner.evidence generated final
  scan last (w.attempt true) t.names
  let emitted ← (rows last "defined").mapM fun xs => do
    let [name,addr,n] := xs | throw "invalid final definition"
    return (spelling name,← LinkRounds.number addr,← LinkRounds.number n)
  need (emitted == defs.map fun r => (r.key,r.entry.1,r.size)) "definition table"
  for r in defs do
    need (LinkClosure.address b.source b.layout r.key == some r.placed) "body placement"
  let some accepted := certify a b true w | throw "planner evidence rejected"
  need (same accepted.final.toObjects t.toObjects && accepted.final.names == t.names &&
    !t.whole.contains 2) "incorrect final adoption"
  need ((certify a b true {w with rounds := []}).isNone) "missed retry accepted"
  need ((certify a b true {w with definitions := []}).isNone) "lost producer accepted"
  let request : LinkDemand.Elf.Request :=
    ⟨⟨previousFiles,a.layout,a.jumps⟩,⟨data,b.layout,b.jumps⟩,old,headerBytes,now.size,b.lld,
      w.index,env,start,w.rounds,defs⟩
  let some result := LinkDemand.Elf.run request | throw "patch refused"
  need (LinkDemand.Elf.run { request with cache := headerBytes.set! Mir.sizeByte 0 }).isNone
    "lost SIZE bit accepted"
  need (decide (Valid result) && result.fields.all fun g =>
    read result.bytes g.file g.width == read (bytes now) g.file g.width) "stale payload"
  need (b.sizes.all fun s => recover result (b.field s) == b.symbolSize s.key) "size read-back"

/-- Compare actual reads with those of a separate, differently based cold
link. Resolve both through the input symbols, then compare aliasing. -/
private def compareCold (b c : Snapshot) (out cold : ByteArray) : ResultOf Unit := do
  let i : Image := ⟨out.size,b.fields,bytes out⟩
  let j : Image := ⟨cold.size,c.fields,bytes cold⟩
  need (decide (Valid j) && decide (Valid i)) "invalid linked fields"
  need (decide (b.layout ≠ c.layout)) "expected different cold layout"
  for s in b.sizes do
    need (recover i (b.field s) == recover j (c.field s)) "different SIZE"
  let uses := (LinkClosure.liveSites b.source).filter fun s => s.key.isSome
  for s in uses do
    let some k := s.key | throw "no symbol"
    let some d := LinkPlan.oracle b.source.input k | throw "missing winner"
    let hot := recover i (b.reloc s)
    let fresh := recover j (c.reloc s)
    need (follow b i hot == some (LinkPlan.target b.layout d : Int) &&
      fresh == LinkPlan.target c.layout d) "incorrect destination"
    for t in uses do
      need ((hot == recover i (b.reloc t)) == (fresh == recover j (c.reloc t))) "alias mismatch"

def main (args : List String) : IO Unit := do
  let [dir,driver] := args | throw (IO.userError "expected directory and driver")
  let root := System.FilePath.mk dir
  let caller ← IO.FS.readBinFile (root / "_start.o")
  let extra ← IO.FS.readBinFile (root / "extra.o")
  let mut prior := none
  for n in [:5] do
    let out ← IO.FS.readBinFile (root / s!"{n}.elf")
    let data := [caller,← IO.FS.readBinFile (root / s!"{n}.o"),extra]
    let lines := (← IO.FS.lines (root / s!"{n}.log")).toList.map fun s => s.trimAscii.toString.splitOn " "
    let b ← IO.ofExcept (frame data out lines (driver == "ld.lld"))
    if let some (a,old,headerBytes,files) := prior then
      IO.ofExcept (check a b old out headerBytes files data lines)
    let cold ← IO.FS.readBinFile (root / s!"{n}.cold")
    let c ← IO.ofExcept (frame data cold [] (driver == "ld.lld"))
    IO.ofExcept (compareCold b c out cold)
    let headerBytes ← IO.FS.readBinFile (root / s!"{n}.header")
    prior := some (b,out,headerBytes,data)
  IO.println s!"{driver} checked four SIZE retries, forwarded entries and five rebased cold links."
