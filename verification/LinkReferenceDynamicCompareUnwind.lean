import LinkReferenceDynamicCompareCode
import LinkReferenceFrameStream

/-! Compare loaded zR frames at the two text placements. GNU ld and Bald
can add frames for the generated x86-64 PLT. Check their extents and
CFA programs against PLT0, the cold continuations and the bound entries. -/
namespace LinkReference.Dynamic.Compare.Unwind
open Relr.Elf Relr.Dynamic LinkObjects.Unwind
open Frames (Live)
open Frames.Stream (Snapshot)

def move (base : Nat) (f : Live) : Live :=
  {f with span := ⟨base+f.span.start,f.span.size⟩}

/-- The CFA is rsp+16 at entry and rsp+24 after the push at PLT0.
For a stub the expression switches from rsp+8 to rsp+16 after its
push. PC modulo 16 identifies the point of the transition. -/
def pltRulesFor (ibt : Bool) : List Nat :=
  [0,0x0e,16,0x46,0x0e,24,0x4a,0x0f,11,0x77,8,0x80,0,0x3f,0x1a,
    if ibt then 0x39 else 0x3b,0x2a,0x33,0x24,0x22]

def pltRules := pltRulesFor false

def plt (o : Dso) : Except String Live := do
  let js := jumps o
  let (site,_) :: _ := js | throw "no PLT for extra frame"
  let base := peek 8 o.mem site - 22
  need (base % 16 == 0) "unaligned PLT frame"
  let n := 16*(js.length+1)
  let code := fetch o o.mem
  let _ ← code base n
  for (i,pair) in js.indexed do
    let pc := base+16*(i+1)
    need ((← stub o code pc) == pair &&
      PltX86.pushed (pc+6) (← code (pc+6) 10) == some (i,base)) "incorrect PLT extent"
  return ⟨⟨base,n⟩,pltRules⟩

def Stable (o : Dso) (t : Snapshot) :=
  ∀ s ∈ t.regions, ∀ u ∈ [s.frame,s.index],
    ∀ r ∈ o.rs, r.site+8 ≤ u.address ∨ u.address+u.size ≤ r.site

instance (o t) : Decidable (Stable o t) := by
  unfold Stable
  infer_instance

/-- Both sides use the same ET_REL text contribution. The only
displacements that can change are independently checked local fields
and calls whose resolved definitions agree. -/
def locate {j : Job} {b : ByteArray} (g : Group j b) :=
  callerAt j g.main (fetch g.main g.main.mem) (Code.fields j)

def targets {j : Job} {b : ByteArray} (g : Group j b) :=
  if (operands j).isEmpty then pure [] else Code.observe g

def Inputs (j : Job) (base : Nat) (fs : List Live) :=
  fs ≠ [] ∧ (fs.map (fun f => (move base f).span)) = j.ranges ∧
    ∃ p ∈ j.pieces, p.label = ".text" ∧ ∀ f ∈ fs,
      0 < f.span.size ∧ f.span.start+f.span.size ≤ p.content.length ∧
      ∃ ops ∈ Frames.Cfa.program f.instructions,
        (Frames.Cfa.interpret ops f.span.size).isSome = true

instance (j base fs) : Decidable (Inputs j base fs) := by
  unfold Inputs
  infer_instance

def describe (j : Job) (b : ByteArray) (base : Nat) : Except String (List Live) := do
  let t ← Frames.Stream.read b j.ranges.length
  j.ranges.mapM fun s => do
    let some row := search t.tables.index s.start | throw "missing reference frame"
    let some data := Frames.Stream.instructions b row | throw "unmapped reference frame"
    return ⟨⟨s.start-base,s.size⟩,data⟩

variable {j : Job} {b : ByteArray}

def Protected (o : Dso) (f : Live) :=
  let obj := Provider.image o
  let p := f.span.start
  let n := f.span.size
  ∃ rs ∈ (Runtime.records obj).toOption,
    (Ibt.jumps rs ≠ [] ∧ Ibt.Cold obj rs p ∧ n = 16*((Ibt.jumps rs).length+1) ∧
      Frames.Cfa.program f.instructions = Frames.Cfa.program (pltRulesFor true)) ∨
    (Ibt.Bound obj rs p n ∧ Frames.Cfa.program f.instructions = some [])

instance (o f) : Decidable (Protected o f) := by unfold Protected; infer_instance

def Generated (j : Job) (o : Dso) (f : Live) :=
  if j.ibt then Protected o f else plt o = .ok f

structure Scan (g : Group j b) (fs : List Live) (base : Nat) where
  image : Snapshot
  extra : List Live
  generated : ∀ f ∈ extra, Generated j g.main f
  decoded : Frames.Stream.read b (fs.length+extra.length) = .ok image
  stable : Stable g.main image
  correct : Frames.Stream.Correct b (fs.map (move base) ++ extra) image.tables

def inspect (g : Group j b) (fs : List Live) (base : Nat) :
    Except String (Scan g fs base) := do
  let finish := fun (t : Snapshot) (extra : List Live)
      (gen : ∀ f ∈ extra, Generated j g.main f)
      (h : Frames.Stream.read b (fs.length+extra.length) = .ok t) => do
    if ok : Stable g.main t ∧
        Frames.Stream.Correct b (fs.map (move base) ++ extra) t.tables then
      return Scan.mk t extra gen h ok.1 ok.2
    throw "incorrect dynamic frame, CFA instructions or search index"
  match h : Frames.Stream.read b fs.length with
  | .ok t => finish t [] (by simp) h
  | .error e =>
    if marked : j.ibt then
      -- There can be a separate entry for each of .plt, .plt.sec and
      -- .plt.got. Bound the walk before following the physical index.
      need (Stripped.bounded b) "invalid program table extent"
      let [header] := (loads b).filter (·.segment.kind == 0x6474e550) | throw e
      let count := (header.segment.filesz-12)/8
      need (fs.length < count && count ≤ fs.length+3) "unexpected split PLT frame count"
      let ⟨t,read⟩ ← Frames.Stream.readWithProof b count
      let wanted := fs.map (fun f => (move base f).span)
      let extras ← (t.tables.frames.filter (fun r => !wanted.contains r.span)).mapM fun r => do
        let some code := Frames.Stream.instructions b r | throw e
        return Live.mk r.span code
      if ok : count = fs.length+extras.length ∧ ∀ f ∈ extras, Protected g.main f then
        return ← finish t extras (by simpa [Generated,marked] using ok.2) (by rwa [← ok.1])
      throw "incorrect split PLT frame"
    else
      if (jumps g.main).isEmpty then throw e
      match gen : plt g.main with
      | .error e => throw e
      | .ok f =>
        let ⟨t,read⟩ ← Frames.Stream.readWithProof b (fs.length+1)
        finish t [f] (by simpa [Generated,marked]) read

structure Agreement (j : Job) (b : ByteArray) (libs : List InputFile)
    extends Independent j b libs where
  a : Nat
  z : Nat
  leftBase : locate left = .ok a
  rightBase : locate right = .ok z
  functions : List Code.Function
  leanCalls : targets left = .ok functions
  otherCalls : targets right = .ok functions
  frames : List Live
  source : describe j reference a = .ok frames
  scope : Inputs j a frames
  lean : Scan left frames a
  other : Scan right frames z

def compare (j : Job) (b : ByteArray) (libs : List InputFile) :
    Except String (Agreement j b libs) := do
  let pair ← independent j b libs
  match ha : locate pair.left, hz : locate pair.right,
      hc : targets pair.left, hd : targets pair.right with
  | .error e,_,_,_ | _,.error e,_,_ | _,_,.error e,_ | _,_,_,.error e => throw e
  | .ok a,.ok z,.ok xs,.ok ys =>
    if calls : xs = ys then
      match src : describe j pair.reference a with
      | .error e => throw e
      | .ok fs =>
        if scope : Inputs j a fs then
          return ⟨pair,a,z,ha,hz,xs,hc,calls.symm ▸ hd,fs,src,scope,
            ← inspect pair.left fs a,← inspect pair.right fs z⟩
        throw "expected interpretable zR frames inside the input text"
    throw "different called functions"

end LinkReference.Dynamic.Compare.Unwind
