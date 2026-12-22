import LinkReferenceScriptPhdr
import LinkReferencePacking

/-! A LOAD without members has no minimum section address. Place the
header table relative to the first payload and put a zero-length LOAD
on a page boundary after the preceding load. -/
namespace LinkReference.ScriptPhdr
open LinkObjects Relr.Dynamic

/-- Resolve the tags before dropping zero-size outputs. The completed
plan records their positions relative to inserted sections and orphans. -/
def labels (s : Spec) (prev : List String) : List String → List (String × Script.Words)
  | [] => []
  | name::rest =>
    let next := carry s prev name
    (name,next) :: labels s next rest

theorem labels_at (s : Spec) (prev before after : List String) (name : String) :
    (labels s prev (before ++ name::after))[before.length]? =
      some (name,carry s (before.foldl (carry s) prev) name) := by
  induction before generalizing prev with
  | nil => simp [labels]
  | cons p ps ih => simp [labels,ih]

/-- Keep the address and load address of each explicitly tagged empty
description. The layout interpreter has already evaluated its expressions,
including MEMORY and AT. Omitted output rows remain omitted. -/
def Spec.locate (s : Spec) (p : Packing.Plan ps) (extra : Bool := false) : Spec :=
  let empty := p.sections.filter fun item => item.2.size == 0
  let anchors := if empty.isEmpty then [] else s.named.filterMap fun (name,tags) => do
    let tag ← tags.find? fun t => s.decls.any fun d => d.kind == 1 && d.name == t
    let sec ← empty.lookup name
    return (tag,sec)
  let named := if anchors.isEmpty then s.named else labels s [] (p.sections.reverse.map Prod.fst)
  {s with named,anchors,extra}

def headerBase (n : Nat) (os : List Region.Output) :=
  let first := (os.head?.map (·.pos.v)).getD (origin+n)
  (first - n) / page * page

theorem header_room (n : Nat) (o : Region.Output) (rest : List Region.Output)
    (room : n ≤ o.pos.v) :
    let a := headerBase n (o::rest)
    a % page = 0 ∧ a+n ≤ o.pos.v ∧ o.pos.v < a+n+page := by
  simp [headerBase,page]
  omega

def declaredSegment (s : Spec) (base n cursor : Nat) (d : Region.Decl) (os : List Region.Output) :=
  if d.kind = 1 ∧ os = [] then
    if d.fileHdr then ⟨1,d.flags,0,base,d.addr.getD base,n,n,page⟩
    else
      let anchor := s.anchors.lookup d.name
      let v := up (max cursor ((anchor.map (·.addr)).getD cursor))
      let p := d.addr.getD ((anchor.map (·.load)).getD v)
      ⟨1,d.flags,0,v,p,0,0,page⟩
  else Region.segment false page 8 d os

/-- Only a LOAD moves the cursor. A subsequent TLS or table view must
not move the next empty LOAD back over earlier storage. -/
def segmentsFrom (s : Spec) (base n cursor : Nat) : List (Region.Decl × List Region.Output) → List Region.Header
  | [] => []
  | (d,os)::rest =>
    let h := declaredSegment s base n cursor d os
    let next := if h.kind == 1 then up (h.v+h.mem) else cursor
    h :: segmentsFrom s base n next rest

def declaredHeaders (s : Spec) (os : List Region.Output) :=
  let ds := s.decls
  let n := size ds + if s.extra then 56 else 0
  let bundle := Region.bundles false [] ds os
  let hs := segmentsFrom s (headerBase n os) n origin bundle
  Region.withTable ds.length bundle hs

variable (s : Spec)

theorem segments_count (base n cursor : Nat) (xs : List (Region.Decl × List Region.Output)) :
    (segmentsFrom s base n cursor xs).length = xs.length := by
  induction xs generalizing cursor with
  | nil => rfl
  | cons p ps ih => cases p; simp [segmentsFrom,ih]

theorem declared_count (os : List Region.Output) :
    (declaredHeaders s os).length = s.decls.length := by
  simp [declaredHeaders,Region.withTable,segments_count,Region.bundles]

theorem live_segment (base n cursor : Nat) (d : Region.Decl) {os : List Region.Output}
    (live : os ≠ []) :
    declaredSegment s base n cursor d os = Region.segment false page 8 d os := by
  simp [declaredSegment,live]

theorem only_headers (base n cursor : Nat) {d : Region.Decl} (load : d.kind = 1) (hdr : d.fileHdr) :
    let h := declaredSegment s base n cursor d []
    h.v = base ∧ h.f = 0 ∧ h.mem = n ∧ h.bytes = n ∧ h.p = d.addr.getD base := by
  simp [declaredSegment,load,hdr]

theorem vacant_after (base n stop : Nat) {d : Region.Decl} (load : d.kind = 1)
    (blank : d.fileHdr = false) :
    let h := declaredSegment s base n stop d []
    stop ≤ h.v ∧ h.v % page = 0 ∧ h.mem = 0 ∧ h.bytes = 0 ∧ h.f = 0 := by
  simp [declaredSegment,load,blank]
  exact ⟨Nat.le_trans (Nat.le_max_left ..) (up_spec _).1,(up_spec _).2.2⟩

end LinkReference.ScriptPhdr
