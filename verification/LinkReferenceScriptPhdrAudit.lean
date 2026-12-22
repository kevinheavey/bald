import LinkReferenceScriptPrograms
import LinkReferenceEmptyAudit

/-! Audit explicit program headers without requiring section headers.
The script supplies output extents. Only a covering LOAD supplies a
candidate file coordinate, later checked against every member. -/
namespace LinkReference.ScriptPhdr
open LinkObjects LinkPlan Relr.Elf Relr.Mapping

def recover (s : Spec) (j : Job) (b : ByteArray) : ResultOf (Spec × List Span) := do
  let some src := j.options.script | throw "missing PHDRS script"
  let some plan := Packing.ScriptLayout.replay src j (tableSize s.decls (some b)) | throw "invalid PHDRS replay"
  let s := s.locate plan (hasAttributes s.decls b)
  let ps := segments b
  let xs ← plan.groups.mapM fun g => do
    let some a := g.requested | throw "unplaced PHDRS output"
    let file ← match ps.find? (resident a) with
      | some load => pure (translate load a)
      | none =>
        -- A GNU TLS zero tail contributes to PT_TLS only.
        need (g.zero && isTls g.first.flags) "unmapped PHDRS output"
        pure 0
    return span s g a file (Packing.finish a g.parts g.padding)
  return (s,xs)

def attributes (b : ByteArray) (i : Nat) :=
  let a := readProgram b i
  let x := a.segment
  let start := x.offset
  let stop := start + x.filesz
  let u := number b
  x.kind == 0x70000003 && a.flags == 4 && a.align == 1 &&
    x.vaddr == 0 && u (64+i*56+24) 8 == 0 && x.memsz == x.filesz &&
    start ≥ 64 + (i+1)*56 && x.filesz ≥ 16 && stop ≤ b.size &&
    (segments b).all (fun y => y.kind != 1 ||
      stop ≤ y.offset || y.offset+y.filesz ≤ start) &&
    u start 1 == 0x41 && u (start+1) 4 + 1 == x.filesz &&
    u (start+5) 6 == 0x007663736972 && u (start+11) 1 == 1 &&
    u (start+12) 4 + 11 == x.filesz

def matchesAt (b : ByteArray) (extra : Bool) (i : Nat) (p : Program) :=
  let a := readProgram b i
  let x := a.segment
  let y := p.segment
  let aligned := if y.kind == stackKind then [0,1,8,16].contains a.align
    else if y.kind == 1 then decide (p.align ≤ a.align)
    else a.align == p.align
  let extension := if extra && y.kind == 6 then 56 else 0
  x.kind == y.kind && a.flags == p.flags && aligned && x.vaddr == y.vaddr &&
  a.physical == p.physical && (x.offset == y.offset || ((y.kind == 1 || y.kind == 7) && y.filesz == 0)) &&
  x.filesz == y.filesz+extension && x.memsz == y.memsz+extension

def audit (s : Spec) (j : Job) (b : ByteArray) : ResultOf Unit := do
  let extra := hasAttributes s.decls b
  need (Stripped.bounded b && number b 32 8 == 64 && number b 56 2 == s.decls.length+extra.toNat)
    "unexpected PHDRS count or offset"
  need (!extra || attributes b s.decls.length) "invalid RISC-V attributes segment"
  let (s,xs) ← recover s j b
  need (decide (Valid s xs)) "invalid PHDRS membership"
  need ((table s xs).indexed.all fun (i,p) => matchesAt b extra i p) "declared program header mismatch"

/-- Assignments, generated data and final relocations must all
observe the same mapping of the ELF header and section boundaries. -/
def ordinary (draft : Option Draft) (r : Request) (view : SectionBounds.View) : ResultOf Job := do
  let v ← match draft,view with
    | some d,.ordinary => do
      let spec ← describe d r.options
      pure (SectionBounds.View.declared fun j =>
        let s := spec.locate (Packing.design j)
        table s (packed s j))
    | none,.ordinary => return ← Entities.resolve r
    | _,_ => pure view
  SectionBounds.run r v ((·.job) <$> Boundaries.resolveWith r v.loadMap) (fun p => pure p.job)

end LinkReference.ScriptPhdr
