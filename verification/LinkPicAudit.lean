import LinkPicHints

/-! Check static GOTPCREL accesses in a different producer's file.
Recover one address per key, without assuming a table order, section
name or stride between successive keys. A cursor recovered from one
use is just a hint. All uses and the entire pointed-to word have to
agree with the same placement of the actual input contributions. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkPlan LinkLayout Relr.Elf

structure Placement where
  layout : Layout
  slot : Key → Base

private def recover (l : Layout) (b : ByteArray) (us : List Use) (k : Key) : Base :=
  let failure : Base := ⟨0,0,b.size⟩
  match us.find? (fun u => u.site.key == k && u.edits.isEmpty) with
  | none => failure
  | some u =>
    let a := u.site
    let part := atId l a.owner
    let disp := a.kind.form.extend (number b (part.file+a.offset) a.kind.form.width)
    let addr := (((part.address : Int) + a.offset + disp - a.addend) % modulus).toNat
    match Relr.Mapping.mapRange (segments b) b.size addr 8 with
    | none => failure
    | some off => ⟨0,addr,off⟩

def locate (j : Job) (b : ByteArray) (l : Layout) (relax : Bool) : Placement :=
  let us := j.parts.flatMap (uses j relax)
  let table := (keysOf us).map fun k => (k,recover l b us k)
  ⟨l,fun k => (table.lookup k).getD ⟨0,0,b.size⟩⟩

/-- Each recovered slot is its own one-word table. The zero index
lets us reuse the ordinary lowerer, including its instruction edits. -/
def image (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) : Image :=
  let body := j.parts.flatMap fun p =>
    let us := uses j relax p
    p.block.sites.map (fun a => lowerSite j x.layout (x.slot a.key) [] p us a)
  let pointers := (gotKeys j relax).map fun k => pointer j x.layout (x.slot k) [] k
  ⟨b.size,body ++ pointers,bytes b⟩

def Verified (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :=
  Mapping j x.layout b ∧
  (∀ k ∈ gotKeys j relax, ∃ h ∈ loads b, Houses (synthetic j 0 ".got" 8 3 8) (x.slot k) h) ∧
  Valid (image j b x relax)

instance (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :
    Decidable (Verified j b x relax) := by
  unfold Verified
  infer_instance

def pcOnly (j : Job) :=
  j.parts.all fun p => p.got.all fun r =>
    !needsBase r.2 && ((gotKind r.2).any (fun k => k == .pc32 || k == .pc64))

def audit (j : Job) (b : ByteArray) (relax : Bool) (stripped := false) : ResultOf Placement := do
  need (Stripped.bounded b) "PHDR extent"
  need (pcOnly j) "GOT audit requires PC-relative uses"
  let l ← (if stripped then fromEntry j b relax else placementsWith baseOf j b)
  let x := locate j b l relax
  if Verified j b x relax then return x
  else throw "observed bytes or load map do not implement GOT references"

theorem audited {j : Job} {b : ByteArray} {relax stripped : Bool} {x : Placement}
    (ok : audit j b relax stripped = .ok x) : Verified j b x relax := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨l,_,rest⟩ := bind_read more
  dsimp only at rest
  split at rest
  · simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst x
    assumption
  · contradiction

end LinkReference.Pic.Audit
