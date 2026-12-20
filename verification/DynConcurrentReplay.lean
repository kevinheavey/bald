import IndexedList
import DynConcurrentGroup

/-! Replay overlapping native IFUNC calls. Resolver and implementation
addresses are derived from the files independently of the observed GOT. -/

open Relr Relr.Dynamic Relr.Dynamic.Concurrent

private def name (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def fields (line : String) : IO (List Nat) := do
  let some ns := (line.splitOn " ").mapM String.toNat? | throw (IO.userError s!"bad row {line}")
  return ns

private def target (exports : Ifunc.Exports) (label : String) : IO Nat := do
  let some (s,2) := exports.find? (fun e => e.1.name == name label)
    | throw (IO.userError s!"missing function {label}")
  return s.addr

private def check (c : GroupConfig Nat) (s : Machine Nat) (es : List GroupEvent)
    (site n first second : Nat) :=
  let after := es.foldl (progress c) s
  permits c s es && after.world == n && Elf.peek 8 after.slot.mem site == first &&
    Elf.peek 8 after.slot.mem (site+8) == second

private def checkCode (mem : Store.File) (exports : Ifunc.Exports) (resolver b even odd : Nat) : IO Unit := do
  -- Inspect the xadd and both RIP-relative LEAs in this fixture. The
  -- implementation immediates identify which target each caller entered.
  let m := mem
  let r := resolver - b
  let some (ctrl,_) := exports.find? (fun e => e.1.name == name "bald_race_control")
    | throw (IO.userError "missing counter")
  ensure (Elf.peek 5 m r == 0x1b8 && Elf.peek 5 m (r+5) == 0x05c10f48f0 &&
    resolver+14+Elf.peek 4 m (r+10) == ctrl.addr && ctrl.addr % 8 == 0 &&
    Elf.peek 3 m (r+14) == 0x0d8d48 && resolver+21+Elf.peek 4 m (r+17) == ctrl.addr+8 &&
    Elf.peek 8 m (r+21) == 0x90f3097308f88348 &&
    Elf.peek 7 m (r+29) == 0xf77400c13c8348 && Elf.peek 2 m (r+36) == 0x01a8 &&
    Elf.peek 3 m (r+38) == 0x058d48 && resolver+45+Elf.peek 4 m (r+41) == even &&
    Elf.peek 3 m (r+45) == 0x0d8d48 && resolver+52+Elf.peek 4 m (r+48) == odd &&
    Elf.peek 5 m (r+52) == 0xc3c1450f48 &&
    Elf.peek 6 m (even-b) == 0xc300000029b8 && Elf.peek 6 m (odd-b) == 0xc300000049b8)
    "unexpected counter or implementation"

private def prepare (dir : System.FilePath) (a b site : Nat) : IO (Machine Nat × Nat × Nat × Nat) := do
  let root := Source.mk (← IO.FS.readBinFile (dir / "bald_race_root.so")) a none
  let lib := Source.mk (← IO.FS.readBinFile (dir / "bald_race_lib.so")) b none
  let ⟨o,_⟩ ← IO.ofExcept (readLazyObject root)
  let dep ← IO.ofExcept (Ifunc.certify lib [] (fun _ _ => 0))
  let exports := Ifunc.scope dep.root dep.libs
  let [⟨p,.jump ref⟩,⟨q,.jump alias⟩] := o.rs | throw (IO.userError "expected two JUMP_SLOTs")
  ensure (o.dir.needed == [dep.root.dir.soname] && dep.parsed.isEmpty &&
    o.vers.requirements.isEmpty &&
    o.symbols.all (fun s => !s.defined || (s.name != ref.name && s.name != alias.name)) &&
    root.machine == 62 && !Lazy.eager {} o.dir.ts && Lazy.ready {} (exports.map Prod.fst) o &&
    site == p && q == p+8 && alias.name == name "bald_race_alias" && (a+p) % 8 == 0 &&
    ref.name == name "bald_race_choose") "invalid race group"
  let some ⟨.invoke resolver,0⟩ := Ifunc.dispatch exports 0 (.named ref 0)
    | throw (IO.userError "expected IFUNC resolver")
  let even ← target exports "bald_race_even"
  let odd ← target exports "bald_race_odd"
  checkCode dep.root.mem exports resolver b even odd
  let plan := Ifunc.Plan.mk (.invoke resolver) 0
  ensure (Ifunc.dispatch exports 0 (.named alias 0) == some plan) "alias resolver mismatch"
  let st := Lazy.start {} (exports.map Prod.fst) o
  let cells := [p,q].map fun u => Runtime.Cell.mk u (.jump (Elf.peek 8 st.mem u) (some plan))
  ensure (Runtime.valid cells && st.pending p && st.pending q) "bad joint slot layout"
  return (startGroup o.mem cells [] 0,resolver,even,odd)

private def replay (path : System.FilePath) : IO Unit := do
  let some dir := path.parent | throw (IO.userError "missing directory")
  let mode :: header :: rows := (← IO.FS.lines path).toList
    | throw (IO.userError "missing concurrent history")
  let [a,b,site,count,pair,word,second] ← fields header | throw (IO.userError "bad bases")
  let (initial,resolver,even,odd) ← prepare dir a b site
  let cache := mode == "1"
  let choose := fun i : Nat => if i%2 == 0 then even else odd
  let c : GroupConfig Nat := ⟨fun _ => cache,fun _ => ⟨.invoke resolver,0⟩,
    fun _ _ _ n => (n+1,choose n)⟩
  let mut s := initial
  let mut released := 3
  ensure ((cache || mode == "0") && rows.length == 9 && pair ≤ 1 &&
    check c s [] site count word second) "unexpected startup"
  for (i,line) in rows.indexed do
    let [op,index,n,got,got2,ret] ← fields line | throw (IO.userError line)
    let t := if op == 2 then index+3 else index
    let p := if pair == 1 && index != 0 then site+8 else site
    let atSlot := fun evs : List Event => evs.map (GroupEvent.mk p)
    if op == 1 then released := index
    let addr := if ret == 41 then even else odd
    let other := if ret == 41 then odd else even
    let work : List Event := [⟨t,.miss⟩,⟨t,.resolve (choose s.world)⟩]
    let es ← if i < 3 then do
      ensure (op == 0 && t == i && ret == 0) "expected blocked invocation"
      pure work
    else do
      ensure (ret == 41 || ret == 73) "unknown return value"
      if i%2 == 1 then
        ensure (op == 1 && t < 3) "expected pending publication"
        pure [⟨t,.publish addr⟩]
      else
        ensure (op == 2 && index == released) "expected probe call"
        pure (if cache then [⟨t,.hit addr⟩] else work ++ [⟨t,.publish addr⟩])
    let batch := atSlot es
    ensure (check c s batch site n got got2) s!"{path}: inconsistent call {line}"
    -- Adverse controls cover the counter, the slot, and caller-local
    -- return values even when LD_BIND_NOT leaves the slot unchanged.
    ensure (!check c s batch site (n+1) got got2 && !check c s batch site n (got+1) got2 &&
      !check c s batch site n got (got2+1)) "accepted bad snapshot"
    if op == 1 then
      let wrong := if p == site then site+8 else site
      ensure (!permits c s (es.map (GroupEvent.mk wrong))) "accepted publication at another slot"
    if op != 0 then
      let forged := if op == 2 && cache then [⟨t,.hit other⟩]
        else (if op == 2 then work else []) ++ [⟨t,.publish other⟩]
      ensure (!permits c s (atSlot forged)) "accepted another invocation's answer"
    s := batch.foldl (progress c) s
  ensure ([site,site+8].all fun p => (List.range 6).all fun t => decide (s.phase p t = .idle))
    "unfinished invocation"

private def eager (path : System.FilePath) : IO Unit := do
  let some dir := path.parent | throw (IO.userError "missing directory")
  let [bases,row] := (← IO.FS.lines path).toList | throw (IO.userError "missing eager history")
  let [a,b,ptr,site] ← fields bases | throw (IO.userError bases)
  let [count,x,y,slot,ret,after] ← fields row | throw (IO.userError row)
  let root := Source.mk (← IO.FS.readBinFile (dir / "bald_race_eager.so")) a none
  let lib := Source.mk (← IO.FS.readBinFile (dir / "bald_race_lib.so")) b none
  let cert ← IO.ofExcept (Ifunc.certify root [lib] (fun _ _ => 0))
  let syms := Ifunc.scope cert.root cert.libs
  let even ← target syms "bald_race_even"
  let odd ← target syms "bald_race_odd"
  let xs := calls syms a cert.parsed
  let some (_,r) := xs.head? | throw (IO.userError "missing eager resolver")
  let [provider] := cert.libs | throw (IO.userError "expected one eager provider")
  checkCode provider.mem syms r b even odd
  ensure (xs == [(ptr,r),(ptr+8,r),(site,r)]) "wrong eager call order"
  let f : Handler Nat := fun _ _ n => (n+1,if n%2 == 0 then even else odd)
  let (n,answers) := collect f 0 xs
  ensure (count == n && after == n && slot == even && ret == 41 &&
    Ifunc.checkRows syms a answers cert.root.mem cert.parsed) "unexpected eager calls"
  let schedule := (cert.parsed.map (Ifunc.request syms a answers)).map Request.lower
  for ops in [schedule,schedule.reverse] do
    let mem := ops.foldl (step [] 0) cert.root.mem
    ensure ([ptr,ptr+8,site].map (Elf.peek 8 mem) == [x,y,slot]) "eager results disagree"
  let collapsed := cert.parsed.map (Ifunc.request syms a (fun _ _ => even))
  let wrong := (collapsed.map Request.lower).foldl (step [] 0) cert.root.mem
  ensure (Elf.peek 8 wrong (ptr+8) != y) "accepted cached eager answer"

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "missing concurrent traces")
  for path in paths do
    if path.endsWith "trace-eager" then eager path else replay path
