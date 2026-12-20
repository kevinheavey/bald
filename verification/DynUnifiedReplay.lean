import IndexedList
import DynUnifiedElf

/-! One live load interval, including a nested lifetime transition
between two overlapping IFUNC resolutions and their publications. -/
open Relr Relr.Dynamic Unified Elf

private def name (s : String) := s.toUTF8.data.toList.map UInt8.toNat
private def client := name "client.so"
private def owner := name "owner.so"
private def bridge := name "bridge.so"
private def side := name "side.so"

structure Files where
  root : ByteArray
  dep : ByteArray
  bridge : ByteArray
  side : ByteArray

structure Fixture where
  pkg : Package Nat
  catalog : Lifetime.Catalog
  plan : Dtv.RuntimePlan
  notify : List (Nat × Nat)
  site : Nat
  even : Nat
  odd : Nat
  gdService : Nat

private def symbol (o : Mixed.Image) (label : String) : Except String Nat := do
  let [s] := o.entries.filter (fun e => e.1.name == name label && e.1.defined)
    | throw s!"missing {label}"
  return s.1.addr

private def hooks (m : Store.File) (xs : List Lifecycle.Item) : Except String (List (Nat × Nat)) := do
  let some item := xs.getLast? | throw "no lifecycle plan"
  let [u] := item.hooks.init | throw "missing constructor"
  let [v] := item.hooks.fini | throw "missing destructor"
  [u,v].mapM fun p => do
    need (peek 1 m p == 0xbf && peek 2 m (p+5) == 0x25ff) "unexpected callback"
    return (p,peek 4 m (p+1))

private def prepare (files : Files) (header : List Nat) : Except String Fixture := do
  let [a,b,c,d,id,slot,got,mid,off,entry,arg,idx,y,gen,_,_,service,_,_,_,_,_,_] := header
    | throw "malformed header"
  let root ← Mixed.image ⟨files.root,a,none⟩
  let dep ← Mixed.image ⟨files.dep,b,none⟩
  let outer ← Mixed.image ⟨files.bridge,c,none⟩
  let inner ← Mixed.image ⟨files.side,d,none⟩
  need (root.dir.soname == client && dep.dir.soname == owner &&
    outer.dir.soname == bridge && inner.dir.soname == side &&
    root.dir.needed == [owner,bridge] && inner.dir.needed == [bridge] &&
    !Lazy.eager {} root.dir.ts && id > 0 && gen > 0 && service > 0) "wrong ELF graph"
  let [(i,seg)] := dep.dir.ss.indexed.filter (fun x => x.2.kind == 7) | throw "missing PT_TLS"
  let align := number files.dep (number files.dep 32 8+i*56+48) 8
  need (seg.filesz == 16 && seg.memsz == 8216 && align == 16 &&
    Mapping.mapRange dep.dir.ss files.dep.size seg.vaddr seg.filesz == some seg.offset)
    "unexpected TLS layout"
  let some rela ← table files.root root.dir.ss root.dir.ts 7 8 9 24 | throw "missing RELA"
  let some group := Dtv.decode files.root root.raw dep.raw rela.offset | throw "missing GD/TLSDESC"
  let p := Dtv.RuntimePlan.lower group a id entry arg gen
  need (group.site == got && p.offset == 8 && group.sym.info == 22 &&
    group.sym.shndx > 0 && group.sym.name == name "baldtls_init" &&
    arg > 0 && arg+24 ≤ 2^64 && arg%8 == 0 && entry > 0) "wrong dynamic TLS relocation"
  -- Obtain the ordinary and lazy cells, dependency order and callbacks.
  -- Use a temporary aligned TLS layout for checking symbol offsets only.
  -- Replace all three TLS records with the actual dynamic descriptor below.
  let cfg : Runtime.Config := ⟨.lazy,false,fun _ _ => 0,65536,fun _ => some (id,16384),entry⟩
  let g ← Runtime.check cfg root [dep,outer]
  let s ← Runtime.check cfg inner [outer]
  let br ← Runtime.check cfg outer []
  let lib ← Runtime.check cfg dep []
  let rootPlan ← Runtime.lifetimePlan g [] false
  let sidePlan ← Runtime.lifetimePlan s [] false
  let catalog := [(client,rootPlan),(side,sidePlan),
    (bridge,← Runtime.lifetimePlan br [] false),(owner,← Runtime.lifetimePlan lib [] false)]
  let notify := (← hooks (g.mem []) rootPlan) ++ (← hooks (s.mem []) sidePlan)
  let [u,v,w,global,gd,f,pointer] := g.batches.flatten | throw "wrong slot count"
  let .jump gdStub none := gd.action | throw "expected external GD service"
  let .jump _ (some ⟨.invoke resolver,0⟩) := f.action | throw "missing lazy IFUNC"
  need (u.site == p.site && v.site == p.site+8 && w.site == p.site+16 &&
    f.site == a+slot && gd.site+8 == f.site && f.site%8 == 0 &&
    peek 8 (g.mem []) global.site == (← symbol outer "event") &&
    resolver == (← symbol dep "bald_race_choose")) "wrong selected definition"
  let some j ← pltTable root.src root.dir | throw "missing PLT table"
  let some gdSym := root.raw[number files.root (j.offset+12) 4]? | throw "bad GD index"
  need (gdSym.name == name "__tls_get_addr" && gdSym.shndx == 0) "wrong external GD symbol"
  let even ← symbol dep "bald_race_even"
  let odd ← symbol dep "bald_race_odd"
  let m := Runtime.mapped g.os
  need (peek 5 m (resolver+5) == 0x05c10f48f0 &&
    resolver+14+peek 4 m (resolver+10) == (← symbol dep "bald_race_control") &&
    resolver+45+peek 4 m (resolver+41) == even &&
    resolver+52+peek 4 m (resolver+48) == odd &&
    peek 6 m even == 0xc300000029b8 && peek 6 m odd == 0xc300000049b8)
    "unexpected IFUNC fixture code"
  let choose := fun n : Nat => if n%2 == 0 then even else odd
  let calls : Concurrent.GroupConfig Nat := ⟨fun _ => true, fun site =>
    if site == gd.site then ⟨.direct service,0⟩ else ⟨.invoke resolver,0⟩,
    fun _ _ _ n => (n+1,choose n)⟩
  let spec : Physical.Input Nat := ⟨cfg,root,[dep,outer],g,owner,0,arg,gen,some (gd.site,service),calls,0⟩
  let some bundle := Physical.build spec | throw "ELF frame checks failed"
  let pkg := bundle.package
  let gdHost : Runtime.Cell := ⟨gd.site,.jump gdStub (some (calls.plan gd.site))⟩
  need (decide (gdHost ∈ pkg.cells) && decide (f ∈ pkg.cells) &&
    pointer.site == b+seg.vaddr && value (pkg.tls.data.take 8) == (← symbol dep "bald_race_control") &&
    (pkg.tls.data.drop 8) == (Tls.template files.dep seg).drop 8) "wrong ELF-backed frame"
  let vm := Kernel.project g.os (Kernel.plan g.os).reverse (fun _ => none)
  need (Runtime.postTemplate (bundle.post vm) b seg == pkg.tls.data &&
    peek 8 vm pointer.site != value (pkg.tls.data.take 8)) "VM relocation of PT_TLS pointer"
  let get := Dtv.RuntimePlan.fetch (Frame.cold pkg).machine.slot.mem
  need ([get p.site,get (p.site+8),get (p.site+16),get (p.site+24),
    get arg,get (arg+8),get (arg+16)] == [mid,off,entry,arg,idx,y,gen]) "wrong TLS words"
  return ⟨pkg,(fun k => catalog.lookup k),bundle.plan,notify,f.site,even,odd,service⟩

private def readFixture (dir : System.FilePath) : IO (Files × List (List Nat)) := do
  let files : Files := ⟨← IO.FS.readBinFile (dir / "client.so"),← IO.FS.readBinFile (dir / "owner.so"),
    ← IO.FS.readBinFile (dir / "bridge.so"),← IO.FS.readBinFile (dir / "side.so")⟩
  let rows ← (← IO.FS.lines (dir / "trace")).toList.mapM fun line => do
    let some ns := (line.splitOn " ").mapM String.toNat? | throw (IO.userError "malformed line")
    pure ns
  return (files,rows)

abbrev Model := Backed.State Nat

private def advance (f : Fixture) (z : Model) (ops : List (Unified.Op Nat)) :
    Except String Model := do
  -- This PT_TLS has alignment 16, so the returned malloc pointer is the block base.
  let tagged := ops.map fun op => (op,match op with
    | .demand _ e => e.base
    | _ => 0)
  let some t := Backed.run f.catalog z tagged | throw "invalid unified transition"
  return t

structure Cursor where
  z : Model
  tape : List Nat

private def dispatch (f : Fixture) (state : Cursor) (cmd : Lifetime.Op)
    (label : Nat) (mute := false) : Except String Cursor := do
  let mut z := state.z
  let mut op := cmd
  for _ in [:Lifetime.work z.life.pending+30] do
    let some (_,e) := Lifetime.step f.catalog z.life op | throw "invalid callback"
    z ← advance f z [.control op]
    op := .resume
    let next ← match e with
      | .called a => do
        let some n := f.notify.lookup a | throw "unrecognized hook address"
        pure (some n)
      | .returned => pure (some 1)
      | _ => pure none
    if let some n := next then
      need (label == n) "unexpected loader event"
      if mute then return ⟨z,state.tape⟩
      let x::xs := state.tape | throw "missing live loader event"
      need (n == x) "callback order mismatch"
      return ⟨z,xs⟩
  throw "callback not reached"

private def bindAt (f : Fixture) (site caller : Nat) (op : Concurrent.Action) : Unified.Op Nat :=
  .fix f.plan.modid f.plan.generation ⟨site,caller,op⟩

private def observe (f : Fixture) (z : Model) (ticket slot gd : Nat) : Except String Unit := do
  let some frame := z.space.find f.plan.modid f.plan.generation | throw "lost mapping"
  let m := frame.machine
  need (m.world == ticket && peek 8 (Backed.memory z) f.site == slot &&
    peek 8 (Backed.memory z) (f.site-8) == gd) "counter or GOT mismatch"

private def access (f : Fixture) (z : Model) (tp base : Nat) (descriptor cold : Bool) :
    Except String (Model × Nat × Nat) := do
  let mut next := z
  if !descriptor then
    let gd := bindAt f (f.site-8) tp
    let events := if cold then [.miss,.resolve f.gdService,.publish f.gdService]
      else [.hit f.gdService]
    next ← advance f next (events.map gd)
  next ← advance f next [.demand f.plan ⟨tp,base,descriptor⟩]
  let some x := Dtv.visible next.space.dtv tp f.plan.modid | throw "unavailable TLS"
  let addr := if descriptor then Dtv.desc x tp f.plan.offset else Dtv.gd x f.plan.offset
  let data := peek 8 (Backed.memory next) addr
  return (next,addr,data)

private def enter (f : Fixture) (z : Model) (i turn : Nat) (input : List Nat) :
    Except String Model := do
  let [tp,before,base,a,b,prior,pointer,tailSum] := input | throw "incorrect thread observation"
  need (tp > 0 && before == 0 && (Dtv.visible z.space.dtv tp f.plan.modid).isNone)
    "thread already owns allocation"
  let (t,x,first) ← access f z tp base (i%2 == 1) (i == 0)
  let (u,y,second) ← access f t tp 0 (i%2 != 1) false
  need (x == a && y == b && x == y && first == prior && first == second &&
    peek 8 (Backed.memory t) base == pointer && tailSum == 0)
    "TLS address or initializer mismatch"
  let some cell := Dtv.visible u.space.dtv tp f.plan.modid | throw "lost allocation"
  let data := cell.data.take 8 ++ Runtime.word (1000 + 10*turn + i) ++ cell.data.drop 16
  advance f u [.write f.plan.modid f.plan.generation tp data]

private def publish (f : Fixture) (z : Model) (turn : Nat) (row : List Nat) :
    Except String Model := do
  let [i,tp,_,_,_,_,_,_,_,ans,gd,desc,live,ticket,slot] := row | throw "bad publish"
  need (ans == 41 || ans == 73) "wrong returned value"
  let target := if ans == 41 then f.even else f.odd
  let t ← advance f z [bindAt f f.site tp (.publish target)]
  let (u,a,x) ← access f t tp 0 false false
  let (v,b,y) ← access f u tp 0 true false
  need (a == gd && b == desc && x == live && y == live && live == 1000 + 10*turn + i)
    "thread-local write was lost"
  observe f v ticket slot f.gdService
  return v

private def checkRound (f : Fixture) (start : Model) (turn : Nat) (batch : List (List Nat))
    (prior : List Nat) : Except String (Model × List Nat) := do
  let [header,nested,first,second,last,tape] := batch | throw "bad round"
  let [initial,gd0,_,n1,got1,gd1,n2,got2,gd2] := header.drop 14 | throw "bad slot history"
  let [ret,n3,got3,written,hit,nMid,gotMid] := last | throw "bad cached call"
  need (first[0]? == some (turn%2) && second[0]? == some (1-turn%2) &&
    first.length == 15 && second.length == 15 && nested.length == 8) "wrong release order"
  let threads := [first[1]!,second[1]!,nested[0]!]
  need (decide threads.Nodup && (turn == 0 || threads.all prior.contains))
    "lost persistent threads"
  let id := f.plan.modid
  let z ← advance f start [.control (.acquire client),.mount id f.pkg]
  let cs ← dispatch f ⟨z,tape⟩ .resume 11
  let cs ← dispatch f cs .resume 1
  let cs ← dispatch f cs (.acquire owner) 1 true
  let mut u := cs.z
  need (u.heap.length == (if turn == 0 then 0 else 3)) "lost stale blocks"
  observe f u 0 initial gd0
  let again := {f.pkg with tls.generation := f.plan.generation+1}
  let duplicate := Unified.Op.mount (id+1) again
  need ((Unified.step f.catalog u.toProcess duplicate).isSome &&
    (Backed.step f.catalog u (duplicate,0)).isNone) "duplicated frame ranges were accepted"
  if turn == 0 then
    let base := f.plan.site
    let alias := Unified.Op.demand (W := Nat) f.plan ⟨first[1]!,base,true⟩
    need ((Unified.step f.catalog u.toProcess alias).isSome &&
      (Backed.step f.catalog u (alias,base)).isNone) "heap overlapping descriptor was accepted"
  if turn > 0 then
    let old := {f.plan with generation := f.plan.generation-2}
    need ((Unified.step f.catalog u.toProcess (.demand old ⟨first[1]!,first[3]!,true⟩)).isNone &&
      (Unified.step f.catalog u.toProcess (.fix id old.generation ⟨f.site,first[1]!, .miss⟩)).isNone)
      "old incarnation still active"
  for i in [0,1] do
    let row := if first[0]! == i then first else second
    if i == 1 then
      let busy := if first[0]! == 0 then first[3]! else second[3]!
      let alias := Unified.Op.demand (W := Nat) f.plan ⟨row[1]!,busy,true⟩
      need ((Unified.step f.catalog u.toProcess alias).isSome &&
        (Backed.step f.catalog u (alias,busy)).isNone) "overlapping malloc was accepted"
    u ← enter f u i turn ((row.drop 1).take 8)
    let call := bindAt f f.site row[1]!
    let target := if i == 0 then f.even else f.odd
    need ((Unified.step f.catalog u.toProcess (call (.publish target))).isNone) "early publication"
    u ← advance f u [call .miss,call (.resolve target)]
    if i == 0 then observe f u n1 got1 gd1 else observe f u n2 got2 gd2
  -- The two blocked invocations protect the module against unmapping.
  let trial ← dispatch f ⟨u,[]⟩ (.release owner) 1 true
  need ((Unified.step f.catalog trial.z.toProcess (.control (.release client))).isNone)
    "last release crossed a busy resolver"
  let cs ← dispatch f {cs with z := u} (.acquire side) 21
  let cs ← dispatch f cs (.acquire client) 1
  let t ← enter f cs.z 2 turn nested
  let cs ← dispatch f {cs with z := t} (.release client) 1
  let cs ← dispatch f cs .resume 1
  let cs ← dispatch f cs (.release side) 22
  let cs ← dispatch f cs .resume 1
  let main := nested[0]!
  u ← publish f cs.z turn first
  need (hit == 41 || hit == 73) "wrong intermediate hit"
  let answer := if hit == 41 then f.even else f.odd
  u ← advance f u [bindAt f f.site main (.hit answer)]
  observe f u nMid gotMid f.gdService
  u ← publish f u turn second
  need (ret == 41 || ret == 73) "wrong cached result"
  let target := if ret == 41 then f.even else f.odd
  u ← advance f u [bindAt f f.site main (.hit target)]
  let (after,_,x) ← access f u main 0 true false
  need (x == written) "nested callback write disappeared"
  observe f after n3 got3 f.gdService
  let cs ← dispatch f {cs with z := after} (.release owner) 1 true
  let cs ← dispatch f cs (.release client) 12
  need ((cs.z.space.mapping id).isSome) "TLS was unmapped before finalizer"
  let address::data::tail := cs.tape | throw "missing finalizer read"
  let (alive,ptr,bytes) ← access f cs.z main 0 true false
  need (ptr == address && bytes == data && written == data) "wrong finalizer TLS"
  let cs ← dispatch f ⟨alive,tail⟩ .resume 1
  let out := cs.z
  need (out.heap.length == 3 && out.heap.all (fun d => d.owner.2.2 == f.plan.generation) &&
    cs.tape.isEmpty && out.life.pending.isEmpty && out.life.handles == [bridge] &&
    (out.space.mapping id).isNone && (out.space.dtv.live id).isNone &&
    threads.all (fun tp => (Dtv.visible out.space.dtv tp id).isNone) &&
    (Unified.step f.catalog out.toProcess (.demand f.plan ⟨main,0,true⟩)).isNone) "incomplete final retirement"
  return (out,threads)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  let (files,rows) ← readFixture dir
  unless rows.length == 18 do throw (IO.userError "bad trace length")
  let initial ← IO.ofExcept (prepare files rows[0]!)
  let opened ← IO.ofExcept (dispatch initial ⟨Backed.start Nat,[]⟩ (.acquire bridge) 1 true)
  let mut z := opened.z
  let mut threads := []
  for i in [:3] do
    let batch := (rows.drop (6*i)).take 6
    let f ← IO.ofExcept (prepare files batch[0]!)
    unless f.plan.modid == initial.plan.modid do throw (IO.userError "not reusing module ID")
    let (next,ts) ← IO.ofExcept (checkRound f z i batch threads)
    if i == 0 then
      let head := batch[0]!
      for j in [7,8,11,12] do
        if let .ok _ := prepare files (head.set j (head[j]! ^^^ 1)) then
          throw (IO.userError s!"accepted changed descriptor word {j}")
      for (r,j) in [(0,14),(0,17),(0,18),(0,19),(1,3),(1,5),(2,7),(2,8),(2,9),(2,12),
                    (2,14),(3,10),(4,0),(4,3),(4,4),(4,6),(5,2),(5,9),(5,10),(5,11)] do
        let row := batch[r]!
        let bad := batch.set r (row.set j (row[j]! ^^^ 1))
        if let .ok _ := checkRound f z i bad threads then
          throw (IO.userError s!"accepted changed trace at {r}, {j}")
    z := next
    threads := ts
  let closed ← IO.ofExcept (dispatch initial ⟨z,[]⟩ (.release bridge) 1 true)
  unless closed.z.life == {} do throw (IO.userError "bridge still live")
  let done ← IO.ofExcept (advance initial closed.z (threads.map Unified.Op.exit))
  unless done.heap.isEmpty do throw (IO.userError "thread exit leaked TLS")
  IO.println "Verified IFUNC overlap, TLS heap and nested dlopen across three incarnations, rejected 24 mutations"
