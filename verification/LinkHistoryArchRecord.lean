import LinkHistoryArch
import LinkPatchRelaxed

/-! Validate both operands and rederive the deletion list. The scope
here is a direct RV64 link with the changed object first and no GOT
rewrites. Use the reference optimizer on its pre-placement input rows,
not the comparison record or a diff of the two output files. -/
namespace LinkHistoryArch
open LinkPlan LinkObjects LinkReference LinkPatch Relr Relr.Elf Relr.Store

deriving instance DecidableEq for LinkPatch.Window

structure Record where
  index : Nat
  body : Relax.Body

def solve (p : Arch.InputPlan) : ResultOf RiscV.Solution := do
  need (!p.rows.any (·.code == 20)) "indirect relaxation outside the comparison profile"
  let choices := p.rows.filterMap (RiscV.candidate p.job p.rows false)
  RiscV.optimizeFrom (RiscV.solve p.arch.ialign p.job p.rows) p.rows choices (RiscV.windows p.job p.rows)

def byStart (ws : List Window) := ws.mergeSort fun a b => a.start ≤ b.start

def windows (p : Arch.InputPlan) (id : Nat) : List Window :=
  byStart ((p.rows.filter (·.owner == id)).map fun r => ⟨r.offset,r.offset+r.width⟩)

def deletions (s : RiscV.Solution) (id : Nat) : List Window :=
  byStart (s.edits.filterMap fun e =>
    if e.site.owner == id && e.kept < e.site.width then
      some ⟨e.site.offset+e.kept,e.site.offset+e.site.width⟩
    else none)

def ranges (raw : ByteArray) (start n : Nat) (counts : Bool) :=
  (List.range n).map fun i =>
    let x := number raw (start+16*i) 8
    let y := number raw (start+16*i+8) 8
    Window.mk x (if counts then x+y else y)

/-- A surviving output coordinate must actually have an instruction
or literal in the independently generated plan. -/
def covers (j : Job) (id n : Nat) :=
  let live := sites j.source (oracle j.source.input)
  (List.range n).all fun i => live.any fun s =>
    decide (s.owner = id ∧ s.offset ≤ i ∧ i < s.offset + s.kind.form.width)

structure Matched (p : Arch.InputPlan) (obj old raw : ByteArray) (r : Record) : Prop where
  input : ∃ info sec, Objects.readInfoFor 8 1 243 obj = .ok info ∧
    info.sections[r.index]? = some sec ∧
    r.body.src.input = read (bytes obj) sec.start sec.size ∧
    read (bytes raw) 64 sec.size = r.body.src.input ∧
    read (bytes raw) (64+sec.size) r.body.extent = read (bytes old) r.body.src.base r.body.extent
  protectedRanges : r.body.src.windows = windows p r.index
  covered : ∃ j, p.finish = .ok j ∧ covers j r.index r.body.extent
  optimized : ∃ s, solve p = .ok s ∧ r.body.cuts ≠ [] ∧ r.body.cuts = deletions s r.index

def parse (old raw : ByteArray) : ResultOf Record := do
  need (decide (64 ≤ raw.size)) "missing relaxed record"
  let idx := number raw 0 8
  let base := number raw 16 8
  let n := number raw 24 8
  let extent := number raw 32 8
  let wc := number raw 40 8
  let dc := number raw 48 8
  let tag := number raw 56 8
  let stop := 64+n+extent
  need (decide (stop+16*(wc+dc) = raw.size ∧ base+extent ≤ old.size))
    "invalid relaxed record extent"
  let ws := ranges raw stop wc false
  let ds := ranges raw (stop+16*wc) dc true
  return ⟨idx,⟨⟨base,read (bytes raw) 64 n,ws⟩,ds,extent,tag⟩⟩

def validate (p : Arch.InputPlan) (obj old raw : ByteArray) (r : Record) : ResultOf Unit := do
  let info ← Objects.readInfoFor 8 1 243 obj
  let some sec := info.sections[r.index]? | throw "missing relaxed input section"
  need (decide (sec.kind = 1 ∧ sec.flags &&& 6 = 6 ∧ sec.start = number raw 8 8 ∧
    sec.size = number raw 24 8)) "wrong relaxed input section"
  need (decide (r.body.src.input = read (bytes obj) sec.start sec.size ∧
    read (bytes raw) 64 sec.size = r.body.src.input)) "wrong relaxed input bytes"
  need (decide (read (bytes raw) (64+sec.size) r.body.extent =
    read (bytes old) r.body.src.base r.body.extent)) "wrong prior output bytes"
  let j ← p.finish
  need (covers j r.index r.body.extent) "uncovered relaxed position"
  let sol ← solve p
  need (decide (r.body.src.windows = windows p r.index)) "wrong relaxed relocation windows"
  need (decide (r.body.cuts ≠ [] ∧ r.body.cuts = deletions sol r.index)) "wrong relaxation choices"

theorem matched {p obj old raw r} (ok : validate p obj old raw r = .ok ()) :
    Matched p obj old raw r := by
  obtain ⟨info,parsed,rest⟩ := bind_read ok
  cases found : info.sections[r.index]? with
  | none => simp [found] at rest
  | some sec =>
    simp only [found] at rest
    obtain ⟨_,_,rest⟩ := bind_read rest
    obtain ⟨_,input,rest⟩ := bind_read rest
    obtain ⟨_,before,rest⟩ := bind_read rest
    obtain ⟨j,ready,rest⟩ := bind_read rest
    obtain ⟨_,covered,rest⟩ := bind_read rest
    obtain ⟨sol,solved,rest⟩ := bind_read rest
    obtain ⟨_,win,cuts⟩ := bind_read rest
    obtain ⟨x,y⟩ := of_decide_eq_true (LinkObjects.checked input)
    exact ⟨⟨info,sec,parsed,found,x,y,of_decide_eq_true (LinkObjects.checked before)⟩,
      of_decide_eq_true (LinkObjects.checked win),
      ⟨j,ready,LinkObjects.checked covered⟩,⟨sol,solved,of_decide_eq_true (LinkObjects.checked cuts)⟩⟩

end LinkHistoryArch
