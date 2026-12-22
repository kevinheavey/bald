import LinkReferenceDynamicCompareCode
import LinkReferenceFrameStream

/-! Compare loaded zR frames at the two text placements. GNU ld and Bald
can add a frame for the generated x86-64 PLT. Its range must be exactly
the verified PLT0 and contiguous lazy stubs, with the GNU CFA expression. -/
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

structure Scan (g : Group j b) (fs : List Live) (base : Nat) where
  image : Snapshot
  extra : Option Live
  generated : ∀ f ∈ extra, plt g.main = .ok f
  decoded : Frames.Stream.read b (fs.length+extra.toList.length) = .ok image
  stable : Stable g.main image
  correct : Frames.Stream.Correct b (fs.map (move base) ++ extra.toList) image.tables

def inspect (g : Group j b) (fs : List Live) (base : Nat) :
    Except String (Scan g fs base) := do
  let finish := fun (t : Snapshot) (extra : Option Live)
      (gen : ∀ f ∈ extra, plt g.main = .ok f)
      (h : Frames.Stream.read b (fs.length+extra.toList.length) = .ok t) => do
    if ok : Stable g.main t ∧
        Frames.Stream.Correct b (fs.map (move base) ++ extra.toList) t.tables then
      return Scan.mk t extra gen h ok.1 ok.2
    throw "incorrect dynamic frame, CFA instructions or search index"
  match h : Frames.Stream.read b fs.length with
  | .ok t => finish t none (by simp) h
  | .error e =>
    if (jumps g.main).isEmpty then throw e
    match gen : plt g.main with
    | .error e => throw e
    | .ok f =>
      let ⟨t,read⟩ ← Frames.Stream.readWithProof b (fs.length+1)
      finish t (some f) (by simpa) read

structure Agreement (j : Job) (b : ByteArray) (libs : List ByteArray)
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

def compare (j : Job) (b : ByteArray) (libs : List ByteArray) :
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
