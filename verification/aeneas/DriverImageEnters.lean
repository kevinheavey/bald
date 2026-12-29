import DriverImageEntersBytes
import DriverImageEntersResolve
import DriverOwesJoinStatic

/-! The entry obligation of DriverScopeJoin.Image.fields. Use the
post-diagnosis binding, the native layout and the final header return
of one Output. No equality with a reference layout or file is needed. -/
namespace DriverImageEnters
open DriverHeaderReturn DriverTypedHeader DriverHeaderTransport
open LinkReference.Equivalence DriverPositiveExample DriverProductionObserve
open SystemLink.Meaning LinkRoutes

/-- The placed text contribution and its coordinates within the second
segment returned by the page pass. Padding before the caller is allowed. -/
structure Text where
  addr : UInt64
  offset : Nat

structure Inside (t : Text) (x : Segment) : Prop where
  rx : x.flags.toNat = 5
  low : x.vaddr.toNat ≤ t.addr.toNat
  backed : t.addr.toNat + 9 ≤ x.vaddr.toNat + x.filesz.toNat
  memory : x.filesz.toNat ≤ x.memsz.toNat
  file : x.offset.toNat + (t.addr.toNat - x.vaddr.toNat) = t.offset

structure Read (b : ByteArray) (extra : List SystemLink.Meaning.Section) (w : Places) (f : File) (t : Text) : Prop where
  field : Relr.Elf.number b 24 8 = t.addr.toNat
  start : f.view.start = t.addr.toNat
  enters : (Case.mk (PC.program.grown extra) w f).enters = true
  executable : f.view.allows 5 f.view.start 9 = true
  mapped : f.view.offset b f.view.start 9 = some t.offset

/-- Remaining Layout obligations at exactly the same growth and opening. -/
theorem Read.layout {b extra w f t} (h : Read b extra w f t) :
    let c := Case.mk (PC.program.grown extra) w f
    c.listed = true → c.apart = true → c.required = true → c.ranges = true →
    c.walked = true → c.headers = true → c.stepped = true → c.pages = true →
    DriverOwesJoin.Layout c := by
  intro c listed apart required ranges walked headers stepped pages
  exact ⟨listed,apart,required,h.enters,ranges,walked,headers,stepped,pages⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem read {e : Extra} {r x d : Segment} {old b : ByteArray} {ε : Type} {err : ε}
    {t : Text} {w : Places} {a : Nat} (extra : List SystemLink.Meaning.Section)
    (inside : Inside t x) (base : w.base[(0,1)]? = some t.addr.toNat)
    (wrote : copy err (encodePc {e with entry := t.addr} 62 4 4096 [r,x,d]) old = .ok b)
    (headers : DriverOpenStatic.Headers b) (empty : w.startup = some (a,a))
    (f : File) (ok : File.open b w.startup = .ok f) : Read b extra w f t := by
  obtain ⟨num,p,mem,seg,flags⟩ := decode wrote
  have start : f.view.start = t.addr.toNat := (DriverEntrySymbol.opened ok).2.trans num
  have enters := (DriverEntryPair.placed (selected extra) (w := w) ok base).mpr num
  obtain ⟨g,opened,bytes,_,segs,_⟩ := headers.opened a
  rw [← empty,ok] at opened
  cases opened
  have access := (DriverLoadAlign.opened ok).1.trans (DriverMappedHeaders.access headers)
  obtain ⟨rx,low,backed,memory,file⟩ := inside
  refine ⟨num,start,enters,?_,?_⟩
  · rw [start,SystemLink.View.allows,access]
    refine List.any_eq_true.mpr ⟨_,List.mem_map_of_mem mem,?_⟩
    simp only [seg,flags,rx,segment,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨rfl,rfl⟩,low⟩,by omega⟩
  · rw [start,← bytes]
    have member : segment x ∈ f.view.segments := by
      rw [segs,← seg]
      exact List.mem_map_of_mem mem
    apply (Relr.Mapping.certified_iff f.read.layout).mpr
    exact ⟨_,member,rfl,low,show t.addr.toNat < x.vaddr.toNat + x.filesz.toNat by omega,
      backed,file⟩

variable {T : Types} {ε G P R D L A S I Z M : Type} {c : Calls T}
  {cfg : T.Settings} {us : List T.Object} {p : Prepared c cfg us}
  {r : Sites T ε G P R D L} {a : R} {d : D}

/-- The header callback receives the resolution result. Keep the missing
branch arbitrary, including errors. Only the section path is used. -/
def finish (res : Resolution) (name : String) (fallback : ByteArray → Except ε ByteArray)
    (err : ε) (e : Extra) (seg : Z → Segment) (fields : Fields A S I Z M) :=
  match res.entry name with
  | none => fallback
  | some addr => DriverHeaderReturn.run err {e with entry := addr} seg fields

/-- The installation and segment observations concern the same native
return. The Output equations supply the actual input to the two copies
and identify their result with the serial image. -/
theorem output (o : Output r p a d) (extra : List SystemLink.Meaning.Section)
    (resolution : T.Binding → T.Addresses → Resolution)
    (text : T.Addresses → Text) (places : T.Addresses → Places)
    {route : String → Nat} {h : String → UInt64}
    (bound : Bound (resolution (r.postBinding d) (r.addresses o.native)) route h
      (text (r.addresses o.native)).addr)
    {src : Source S I Z M} {arch : A} {last : List Z} {call : Option (Nat × List Z)}
    {fields : Fields A S I Z M} {seg : Z → Segment} {e : Extra} {first x third : Segment}
    (pc : Pc src last seg e) (pages : call = some (4096,last))
    (joined : Joined src arch call fields) (rows : last.map seg = [first,x,third])
    (inside : Inside (text (r.addresses o.native)) x)
    (base : (places (r.addresses o.native)).base[(0,1)]? =
      some (text (r.addresses o.native)).addr.toNat)
    (fallback : ByteArray → Except ε ByteArray) (err : ε)
    (installed : r.headers o.native = finish (resolution (r.postBinding d) (r.addresses o.native))
      ((PC.program.grown extra).options.entry.getD "_start") fallback err e seg fields)
    (headers : DriverOpenStatic.Headers o.jobs.image) {point : Nat}
    (empty : (places (r.addresses o.native)).startup = some (point,point)) :
    AsksSystemFor (.driver "ld.bfd") PC.files DriverRouteEvidence.Witness.args PC.program ∧
    r.checked d = .ok o.jobs.image ∧
    ∀ f, File.open o.jobs.image (places o.plan.addresses).startup = .ok f →
      Read o.jobs.image extra (places o.plan.addresses) f (text o.plan.addresses) := by
  have tables := o.tables _ o.content
  have wrote := o.headers _ _ o.content tables
  let t := text (r.addresses o.native)
  have shape : Pc src last seg {e with entry := t.addr} :=
    ⟨pc.count,pc.three,pc.backed,pc.spare,pc.stack,pc.phdr,pc.relro,pc.sections,pc.offset⟩
  rw [installed,finish,bound.resolved extra] at wrote
  dsimp only at wrote
  rw [transported err shape pages joined,rows] at wrote
  refine ⟨command,o.result,?_⟩
  rw [o.addresses] at base inside empty
  let old := write (write (zeros o.jobs.size) (o.jobs.one.inputs ++ o.jobs.one.notes)) o.jobs.four
  refine read extra inside base (e := e) (err := err) (r := first) (d := third)
    (old := old) ?_ headers empty
  simp only [Writers.image,o.staticImage,o.noFrames,← congrArg text o.addresses]
  exact wrote

#print axioms Read.layout
#print axioms read
#print axioms output
end DriverImageEnters
