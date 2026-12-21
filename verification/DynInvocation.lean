import DynProofRows

/-! Derive the grouped archive job from the actual command and a captured
directory. The prediction consumes neither the linked image nor a report. -/
namespace Relr.Dynamic.Invocation
open Elf Flow.Input ProofInput

abbrev Files := List (String × ByteArray)

structure Request where
  argv : List String
  files : Files

structure Command where
  output : String
  job : Job

private structure Scan where
  roots : List ByteArray := []
  groups : List (List Thin.Input) := []
  collecting : Option (List Thin.Input) := none
  libraries : List ByteArray := []
  start : Option Nat := none
  report : Bool := false

def leaf (s : String) :=
  !s.isEmpty && !s.startsWith "-" && !s.startsWith "@" && !s.contains '/' &&
    s != "." && s != ".." && !s.contains (Char.ofNat 0)

private def address (s : String) : Except String Nat := do
  let digits := (s.drop "--section-start=.data=0x".length).toString
  need (!digits.isEmpty && digits.length ≤ 16) "bad data address"
  digits.toList.foldlM (fun n c => do
    let some d := "0123456789abcdef".toList.idxOf? c | throw "bad hex digit"
    return 16*n+d) 0

private def operand (fs : Files) (s : Scan) (name : String) : Except String Scan := do
  let before := s.roots.isEmpty && s.groups.isEmpty && s.collecting.isNone && s.libraries.isEmpty
  if name == "--why-extract=why" then
    need (before && !s.report) "misplaced report option"
    return {s with report := true}
  if name.startsWith "--section-start=.data=0x" then
    need (before && s.start.isNone) "misplaced start option"
    return {s with start := some (← address name)}
  if name == "--start-group" then
    need (s.collecting.isNone && s.libraries.isEmpty && !s.roots.isEmpty) "misplaced group"
    return {s with collecting := some []}
  if name == "--end-group" then
    let some g := s.collecting | throw "unmatched group end"
    need (!g.isEmpty) "empty group"
    return {s with groups := g.reverse :: s.groups, collecting := none}
  need (leaf name) "unsupported option or path"
  let some (_,b) := fs.find? (fun f => f.1 == name) | throw s!"missing input {name}"
  if Thin.magic b true || Thin.magic b false then
    need (!s.roots.isEmpty && s.libraries.isEmpty) "misplaced archive"
    let a : Thin.Input := ⟨b,Thin.magic b true,[],fs.map (fun f => (string f.1,f.2))⟩
    match s.collecting with
    | none => return {s with groups := [a] :: s.groups}
    | some g => return {s with collecting := some (a :: g)}
  need (s.collecting.isNone && 18 ≤ b.size) "expected ELF input outside a group"
  match number b 16 2 with
  | 1 =>
    need (s.groups.isEmpty && s.libraries.isEmpty) "misplaced object"
    return {s with roots := b :: s.roots}
  | 3 => return {s with libraries := b :: s.libraries}
  | _ => throw "unsupported ELF type"

/-- The data and code drivers share the same snapshot, root, archive
group and ordered library grammar. Both have already parsed the mode,
retention policy and output options at this point. -/
def collect (fs : Files) (mode policy out soname : String) (args : List String) :
    Except String Command := do
  let paths := fs.map Prod.fst
  need (leaf out && out == soname && !paths.contains out && paths.all leaf &&
    decide paths.Nodup) "ambiguous snapshot or output"
  let s ← args.foldlM (operand fs) {}
  need (!s.roots.isEmpty && s.collecting.isNone && (!s.report ||
    (out != "why" && !paths.contains "why"))) "invalid inputs or open group"
  let cmd : Link.Cmd := { lld := mode == "ld.lld", start := s.start, report := s.report }
  return ⟨out,⟨⟨cmd,true,[],policy == "--as-needed"⟩,s.roots.reverse,s.groups.reverse,
    s.libraries.reverse⟩⟩

def parse (r : Request) : Except String Command := do
  let "--flavor" :: mode :: "--gc-sections" :: policy :: rest := r.argv | throw "bad command"
  need (mode == "ld.lld" || mode == "ld.bfd") "unsupported driver"
  need (policy == "--as-needed" || policy == "--no-as-needed") "expected retention policy"
  let out :: "-o" :: soname :: "-soname" :: "--hash-style=both" :: "-shared" :: rev :=
    rest.reverse | throw "missing output options"
  collect r.files mode policy out soname rev.reverse

structure Prediction where
  plan : Link.Plan
  needed : List NameBytes
  versions : List Nat

def predict (r : Request) : Except String Prediction := do
  let c ← parse r
  let j := c.job
  let gs ← j.archives.mapM (readGroup j.opts.cmd.lld)
  let x ← input j gs
  let images ← j.libraries.mapM ProofInput.decode
  let os ← Link.units j.opts.cmd x
  let p ← Link.plan (Publish.command j.opts os) x
  let ds := libs images
  return ⟨p,(Demand.scope j.opts os ds).map Select.Library.soname,Publish.expected j.opts os ds⟩

def check (r : Request) (name : String) (b : ByteArray) : Except String Evidence := do
  let c ← parse r
  need (c.output == name) "wrong output path"
  let e ← ProofInput.check c.job b
  need (e.result.mixed.dir.soname == string name) "wrong SONAME"
  return e

theorem inputs {r name b e} (ok : check r name b = .ok e) :
    ∃ c, parse r = .ok c ∧ c.output = name ∧ ProofInput.check c.job b = .ok e ∧
      e.result.mixed.dir.soname = string name := by
  unfold check at ok
  obtain ⟨c,hc,ok⟩ := Dir.bound ok
  obtain ⟨_,hn,ok⟩ := Dir.bound ok
  obtain ⟨e',h,ok⟩ := Dir.bound ok
  obtain ⟨_,hs,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨c,hc,beq_iff_eq.mp (Thin.passed hn),h,beq_iff_eq.mp (Thin.passed hs)⟩

private theorem sourcePlan {j b e} (ok : ProofInput.check j b = .ok e) :
    j.archives.mapM (readGroup j.opts.cmd.lld) = .ok e.groups ∧
    Link.plan (Publish.command j.opts e.result.plan.os) e.inputs = .ok e.result.plan := by
  unfold ProofInput.check at ok
  obtain ⟨gs,hg,ok⟩ := Dir.bound ok
  obtain ⟨x,_,ok⟩ := Dir.bound ok
  obtain ⟨images,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨res,hr,ok⟩ := Dir.bound ok
  cases ok
  refine ⟨hg,?_⟩
  unfold Publish.verify at hr
  obtain ⟨img,_,hr⟩ := Dir.bound hr
  obtain ⟨os,hd,hr⟩ := Dir.bound hr
  dsimp only at hr
  obtain ⟨_,_,hr⟩ := Dir.bound hr
  obtain ⟨⟨p,out,rs⟩,hv,hr⟩ := Dir.bound hr
  cases hr
  have h : Link.units j.opts.cmd x = .ok p.os := (Link.verified hv).2.1.chosen
  rw [(Demand.verified hd).2.2.1] at h
  cases h
  unfold Link.verify at hv
  obtain ⟨p',hp,hv⟩ := Dir.bound hv
  obtain ⟨_,_,hv⟩ := Dir.bound hv
  obtain ⟨_,_,hv⟩ := Dir.bound hv
  obtain ⟨_,_,hv⟩ := Dir.bound hv
  obtain ⟨_,_,hv⟩ := Dir.bound hv
  obtain ⟨_,_,hv⟩ := Dir.bound hv
  cases hv
  exact hp

theorem predicted {r name b e} (ok : check r name b = .ok e) :
    ∃ vs, predict r = .ok ⟨e.result.plan,e.result.mixed.dir.needed,vs⟩ ∧
      Publish.physical e.result.mixed = some vs := by
  obtain ⟨c,hc,_,h,_⟩ := inputs ok
  have a := accepted h
  obtain ⟨hg,hp⟩ := sourcePlan h
  obtain ⟨hd,hn,hv,_⟩ := Publish.verified a.verified
  have hu := (Demand.verified hd).2.2.1
  refine ⟨_,?_,hv⟩
  simp only [predict,hc,Bind.bind,Except.bind,hg,a.index,a.inventory,hu,hp,hn]
  rfl

theorem agreement {r n b e m b' e'} (x : check r n b = .ok e) (y : check r m b' = .ok e') :
    n = m ∧ e.result.plan = e'.result.plan ∧
    e.result.mixed.dir.needed = e'.result.mixed.dir.needed ∧
    Publish.physical e.result.mixed = Publish.physical e'.result.mixed := by
  obtain ⟨c,hc,hn,_⟩ := inputs x
  obtain ⟨d,hd,hm,_⟩ := inputs y
  rw [hc] at hd
  cases hd
  obtain ⟨_,hx,vx⟩ := predicted x
  obtain ⟨_,hy,vy⟩ := predicted y
  rw [hx] at hy
  simp only [Except.ok.injEq,Prediction.mk.injEq] at hy
  exact ⟨hn.symm.trans hm,hy.1,hy.2.1,by rw [vx,vy,hy.2.2]⟩

/-- The same prediction accounts for the retention loop's result and
each physical relocation, down to its input occurrence and table entry. -/
theorem publication {r name b e} (ok : check r name b = .ok e)
    {text : String} (mir : MirExec.validate text) :
    ∃ cmd vs, parse r = .ok cmd ∧ cmd.output = name ∧
      predict r = .ok ⟨e.result.plan,e.result.mixed.dir.needed,vs⟩ ∧
      Publish.physical e.result.mixed = some vs ∧
      let j := cmd.job
      let p := e.result.plan
      let os := p.os
      let ds := libs e.providers
      let seq := Demand.marked j.opts os ds
      let c := Publish.command j.opts os
      let xs := Link.slots c os
      (∃ ids, MirExec.execute text ds.length (MirExec.usage seq) (MirExec.keys seq) = some ids ∧
        MirExec.namesAt seq ids = some e.result.mixed.dir.needed) ∧
      e.result.records.length = (os.flatMap (Link.references xs)).length ∧
      ∀ i q, e.result.records[i]? = some q →
        ∃ f ∈ (Link.extract c e.inputs).chosen, ∃ (a : Occurrence) (o : Gc.UnitFile),
          (occurrences j e.groups)[f.id-1]? = some a ∧ o ∈ os ∧
          Gc.readUnit a.b (f.id-1) true = .ok o ∧
          ∃ (t : Link.Source) (s : Backend.Site), t.table ∈ o.headers ∧ t.table.kind = 4 ∧
            t.index < t.table.size/24 ∧ Link.slotAt xs (Gc.node o.id t.table.info) = some t.slot ∧
            Link.translate c.imports os xs p.row o t = .ok s ∧
            s.address = p.row.v+t.slot.start+(relAt a.b t.table t.index).offset ∧
            q.ordinal = i ∧ q.plt = false ∧ Wire.Decoded (Wire.layout .X86_64).t
              (Link.Complete.expected s) q := by
  obtain ⟨cmd,parsed,n,h,_⟩ := inputs ok
  obtain ⟨vs,pr,words⟩ := predicted ok
  obtain ⟨_,retained,_,count,_⟩ := ProofInput.publication h mir
  exact ⟨cmd,vs,parsed,n,pr,words,retained,count,fun _ _ i => provenance h mir i⟩

end Relr.Dynamic.Invocation
