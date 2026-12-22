import LinkReferenceDynamicCaptureRows

/-! A capture lists providers before their consumers. Extend two
inventories in lockstep. Only the earlier outputs are available as
libraries and each must already have passed the same check. -/
namespace LinkReference.Dynamic.Publication.Capture
open Relr.Dynamic

structure Step where
  request : Invocation.Request
  output : String
  bytes : ByteArray

structure Pair where
  name : String
  reference : ByteArray
  native : ByteArray
  shared : Bool
  uses : Nat

abbrev History := List Pair

def inventory (xs : History) (pick : Pair → ByteArray) : Invocation.Files :=
  (xs.filter Pair.shared).map fun x => (x.name,pick x)

def lean (xs : History) := inventory xs Pair.reference
def bald (xs : History) := inventory xs Pair.native

def providers (xs : History) :=
  (bald xs).map fun (n,b) => InputFile.mk b (some (ascii n))

def decisions (ds : List Selection.Library) :=
  (Retention.marked ds).map fun d => (d.id,d.soname,d.used)

/-- Plan twice with the original arguments, once against each immutable
inventory. Neither plan can read the image about to be compared. -/
structure Checked (xs : History) (s : Step) where
  plan : Plan s.request (lean xs)
  alternate : Plan s.request (bald xs)
  fresh : s.output ∉ xs.map Pair.name
  sameName : plan.command.base.output = s.output ∧ alternate.command.base.output = s.output
  sameFiles : plan.chosen = alternate.chosen
  sameImports : plan.job.imports = alternate.job.imports
  sameOrder : decisions plan.libraries = decisions alternate.libraries
  sameNeeded : plan.job.needed = alternate.job.needed
  packed : Packed plan
  sources : ∀ u ∈ Program.uses plan.job, Source packed u
  pair : Program.Certificate plan.job s.bytes (providers xs)

def check (xs : History) (s : Step) : Except String (Checked xs s) := do
  let ⟨fresh⟩ ← (if h : s.output ∉ xs.map Pair.name then Except.ok (PLift.up h) else .error "reused output")
  let p ← predict s.request (lean xs)
  let q ← predict s.request (bald xs)
  if agree : (p.command.base.output = s.output ∧ q.command.base.output = s.output) ∧
      p.chosen = q.chosen ∧ p.job.imports = q.job.imports ∧
      decisions p.libraries = decisions q.libraries ∧ p.job.needed = q.job.needed then
    let w ← pack p
    if rows : ∀ u ∈ Program.uses p.job, Source w u then
      let pair ← Program.check p.job s.bytes (providers xs)
      return ⟨p,q,fresh,agree.1,agree.2.1,agree.2.2.1,agree.2.2.2.1,agree.2.2.2.2,w,rows,pair⟩
    throw "missing original relocation"
  throw "inconsistent outputs, ordered inputs or retention decisions"

def output {xs s} (a : Checked xs s) : Pair :=
  ⟨s.output,a.pair.reference,s.bytes,a.plan.command.loader.isNone,a.pair.lean.rows.length⟩

inductive Graph : List Step → History → Prop where
  | empty : Graph [] []
  | next {ss xs s} (past : Graph ss xs) (current : Checked xs s) :
      Graph (ss ++ [s]) (output current :: xs)

def replay (text : String) (ds : List Selection.Library) (os : List Name) : Except String Unit := do
  let seq := Retention.marked ds
  let some ids := MirExec.execute text seq.length (MirExec.usage seq) (MirExec.keys seq)
    | throw "retention fault"
  Relr.Elf.need (MirExec.namesAt seq ids == some os) "MIR retained different dependencies"

def run (text : String) (ss : List Step) : Except String {xs // Graph ss xs} :=
  go [] [] .empty ss
where
  go (done : List Step) (xs : History) (h : Graph done xs)
      (rest : List Step) : Except String {ys // Graph (done ++ rest) ys} :=
    match rest with
    | [] => .ok ⟨xs,by simpa using h⟩
    | s::tail => do
      let next ← (check xs s).mapError (fun e => s.output ++ ": " ++ e)
      replay text next.plan.libraries next.pair.left.main.dir.needed
      replay text next.alternate.libraries next.pair.right.main.dir.needed
      let ⟨ys,trace⟩ ← go (done ++ [s]) (output next :: xs) (.next h next) tail
      return ⟨ys,by simpa using trace⟩

end LinkReference.Dynamic.Publication.Capture
