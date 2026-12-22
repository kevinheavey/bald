import LinkPicPie
import LinkPicMachine

/-! Front end for GOT and position-independent links. -/
namespace LinkReference.Pic
open LinkObjects Relr.Elf

structure Options where
  relax : Bool := true
  pie : Bool := false
  pack : Bool := true

def usesGot (b : ByteArray) : Bool :=
  match Objects.readInfoAs 8 1 b with
  | .error _ => false
  | .ok f => f.sections.any fun s =>
    s.flags &&& 2 != 0 && s.size > 0 && !(gotRows b f s).isEmpty

/-- Profile detection uses the same per-section relocation index as
the full reader. Ignore GOT records against non-allocated sections. -/
def indexedGot (b : ByteArray) : Bool :=
  match Objects.readInfoAs 8 1 b with
  | .error _ => false
  | .ok f =>
    let ts := LinkBuckets.build Objects.Section.info
      (f.sections.toList.filter fun s => s.kind == 4 || s.kind == 9)
    f.sections.any fun s =>
      s.flags &&& 2 != 0 && s.size > 0 &&
        !(gotEntries b (offsetsOf (LinkBuckets.get ts s.index))).isEmpty

@[csimp] theorem usesGot_indexed : usesGot = indexedGot := by
  funext b
  simp only [usesGot,indexedGot,LinkBuckets.exact_rows,List.filter_filter]
  rfl

structure Output where
  plan : Plan
  relative : Option Manifest

def Output.verified (x : Output) (b : ByteArray) : Bool :=
  x.relative.all fun fs => verifyRelative fs b && X86.check b x.plan.userEntry

/-- Share the potentially large list of decoded actions between the
independent loader and startup checks in native code. -/
def Output.onePass (x : Output) (b : ByteArray) : Bool :=
  x.relative.all fun fs =>
    match Relr.Elf.parse b with
    | .error _ => false
    | .ok e => (e.width == 8 && certify b e fs (!(packedSites fs).isEmpty) true) &&
      decide (X86.Code b e x.plan.userEntry)

@[csimp] theorem Output.verified_once : Output.verified = Output.onePass := by
  funext x b
  cases rel : x.relative with
  | none => simp [Output.verified,Output.onePass,rel]
  | some fs =>
    cases parsed : Relr.Elf.parse b <;>
      simp [Output.verified,Output.onePass,rel,verifyRelative,X86.check,parsed]

def produce (j : Job) (opts : Options) : ResultOf Output := do
  if opts.pie then
    let (p,fs) ← piePlan j opts.relax opts.pack
    return ⟨p,some fs⟩
  return ⟨← staticPlan j opts.relax,none⟩

def input (r : Request) : ResultOf Job := do
  need (r.options.definitions.all fun a => a.value < 2^64) "assignment outside ELF64"
  let ms ← archiveGroup r.regular.length r.archives .pic
  let rules := Packing.ScriptLayout.rules r.options
  Sequence.inspectAll rules r.regular
  let j ← parseWith r.regular ms r.gc r.options .pic
  -- A final lazy group retains its physical file slots through selection.
  Sequence.inspectAll rules (selectedMembers r.regular.length ms j.source.input)
  return j

def prepare (opts : Options) (r : Request) : ResultOf Output := do
  let j ← input r
  -- The script must see the GOT and all synthetic sections before its
  -- placement is checked. Both final planners check Supported.
  need (!opts.pie || r.options.script.isSome || decide (Supported j))
    "invalid executable entry or load limit"
  let result ← produce j opts
  -- A far target may be out of direct reach even with the GOT nearby.
  if opts.relax && !result.plan.fields.all (fun f => f.fits result.plan.dir.size) then
    return ← produce j { opts with relax := false }
  return result

def link (opts : Options) (r : Request) : ResultOf ByteArray := do
  let p ← prepare opts r
  let some b := p.plan.write | throw "unrepresentable PIC layout or relocation"
  need (p.verified b) "inconsistent static PIE relocation table"
  return b

def check (opts : Options) (r : Request) (b : ByteArray) : Bool :=
  match prepare opts r with
  | .error _ => false
  | .ok p => p.plan.check b && p.verified b

theorem link_correct {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) : check opts r b = true := by
  obtain ⟨p,ready,rest⟩ := bind_read ok
  split at rest
  · rename_i out encoded
    obtain ⟨_,cert,rest⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst out
    simp only [check,ready,Bool.and_eq_true]
    exact ⟨(check_iff ..).mpr (write_correct encoded),checked cert⟩
  · contradiction

end LinkReference.Pic
