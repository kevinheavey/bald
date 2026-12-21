import LinkPicGot

/-! Front end for GOT and position-independent links. -/
namespace LinkReference.Pic
open LinkObjects Relr.Elf

structure Options where
  relax : Bool := true

def usesGot (b : ByteArray) : Bool :=
  match Objects.readInfoAs 8 1 b with
  | .error _ => false
  | .ok f => f.sections.any fun s =>
    s.flags &&& 2 != 0 && s.size > 0 && !(gotRows b f s).isEmpty

def input (r : Request) : ResultOf Job := do
  need (r.options.definitions.all fun a => a.value < 2^64) "assignment outside ELF64"
  let ms ← archiveGroup r.regular.length r.archives .pic
  let rules := Packing.ScriptLayout.rules r.options
  for b in r.regular ++ ms do inspect b rules
  parseWith r.regular ms r.gc r.options .pic

def prepare (opts : Options) (r : Request) : ResultOf Plan := do
  let j ← input r
  need (decide (Supported j)) "invalid executable entry or load limit"
  let result ← staticPlan j opts.relax
  -- A far target may be out of direct reach even with the GOT nearby.
  if opts.relax && !result.fields.all (fun f => f.fits result.dir.size) then
    return ← staticPlan j false
  return result

def link (opts : Options) (r : Request) : ResultOf ByteArray := do
  let p ← prepare opts r
  let some b := p.write | throw "unrepresentable PIC layout or relocation"
  return b

def check (opts : Options) (r : Request) (b : ByteArray) : Bool :=
  match prepare opts r with
  | .error _ => false
  | .ok p => p.check b

theorem link_correct {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) : check opts r b = true := by
  obtain ⟨p,ready,rest⟩ := bind_read ok
  split at rest
  · rename_i out encoded
    simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst out
    simp only [check,ready]
    exact (check_iff ..).mpr (write_correct encoded)
  · contradiction

end LinkReference.Pic
