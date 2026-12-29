import DriverPairEntryBinding
import DriverImageHeaders

/-! From the successful caller to the actual header return. The address
calculation, the base in Places and the RX file interval share the same
input contribution. The initial contents of the header buffer are free. -/
namespace DriverPairEntry
open LinkReference.Equivalence DriverPositiveExample DriverWinnerGate
open DriverImageEnters DriverProductionObserve DriverHeaderReturn
open DriverTypedHeader DriverHeaderTransport SystemLink.Meaning
open DriverRouteEvidence.Witness (args)
open Relr.Elf.Objects (FileInfo)
open LinkRoutes (Types Calls)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- The output section starts after pad bytes of the executable LOAD.
The remaining fit check is in file coordinates. -/
structure Contribution (piece : Piece) (x : Segment) (pad : Nat) : Prop where
  rx : x.flags.toNat = 5
  sectionAddr : piece.address.toNat = x.vaddr.toNat + pad
  fits : pad + piece.offset.toNat + 9 ≤ x.filesz.toNat

def text (piece : Piece) (x : Segment) (pad : Nat) : Text :=
  ⟨piece.address + piece.offset,x.offset.toNat + pad + piece.offset.toNat⟩

/-- Recover memory coverage and rule out address wrap from the actual
decoded row and the static reader's extent check. -/
theorem inside {piece : Piece} {x : Segment} {pad : Nat} {b old : ByteArray}
    {e : Extra} {first third : Segment} {ε : Type} {err : ε}
    (part : Contribution piece x pad)
    (wrote : copy err (encodePc e 62 4 4096 [first,x,third]) old = .ok b)
    (headers : DriverOpenStatic.Headers b) : Inside (text piece x pad) x := by
  obtain ⟨_,p,mem,seg,_⟩ := decode wrote
  have extent := headers.extent p mem (by rw [seg]; rfl)
  rw [seg] at extent
  obtain ⟨size,limit,_⟩ := extent
  change x.filesz.toNat ≤ x.memsz.toNat at size
  change x.vaddr.toNat + x.memsz.toNat ≤ 2^64 - 1 at limit
  obtain ⟨rx,sectionAddr,fits⟩ := part
  have sum : (piece.address + piece.offset).toNat =
      piece.address.toNat + piece.offset.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt]
    omega
  refine ⟨rx,?_,?_,size,?_⟩ <;> simp only [text,sum] <;> omega

variable {T : Types} {W ε G P R D L A S I Z M : Type}
  {a : DriverShardPrep.Gathering T W} {v : View T} {t : Calls T}
  {r : Native T ε G P R D L} {g : G} {pop : P} {fs : CoreLink.Files}
  {c : Calls (DriverProductionRoot.between T).types}
  {p : Prepared c (r.settings g) (r.objects pop)} {b : R} {d : D}
  {route : String → Nat} {infos : Nat → FileInfo}

/-- Local bind projection. The copy law concerns the return of the table
call before diagnosis, and contains no entry name, chosen ID or address. -/
theorem post (o : Output r p b d) (site : Site a v t r g pop)
    (gates : Gates r pop p) (bind : r.bind pop = .ok b)
    (live : t.kept p.dropped = fun _ _ => true)
    (files : (r.objects pop).map v.symbols = [PC.a.symbols,SystemExample.b.symbols])
    (slices : ∀ s, s < 16 → a.rows p.shards s = DriverShardPrep.expected route s)
    (index : T.Binding → Index)
    (copied : ∀ y, c.bind (r.settings g) (r.objects pop) p.dropped p.winners = some y →
      index y = v.inspect p.winners) :
    index (r.postBinding d) = published route (v.confirm (r.settings g)) := by
  have ok : c.bind (r.settings g) (r.objects pop) p.dropped p.winners = some (r.binding b) := by
    rw [gates.bind,bind]; rfl
  rw [o.binding,copied _ ok,← gates.winners]
  exact publication site gates.globals gates.comdat live files slices

/-- One native return, on any disk with the two specified reads. Only
the observed table return needs the header callback installation. -/
theorem pilot (o : Output r p b d)
    (reads : DriverScopeDisk.Reads fs .caller) (entered : Entry r fs args g pop)
    (site : Site a v t r g pop) (gates : Gates r pop p)
    (bind : r.bind pop = .ok b) (diagnosed : r.diagnose pop b = .ok d)
    (live : t.kept p.dropped = fun _ _ => true)
    (files : (r.objects pop).map v.symbols = [PC.a.symbols,SystemExample.b.symbols])
    (slices : ∀ s, s < 16 → a.rows p.shards s = DriverShardPrep.expected route s)
    (index : T.Binding → Index)
    (copied : ∀ y, c.bind (r.settings g) (r.objects pop) p.dropped p.winners = some y →
      index y = v.inspect p.winners)
    (decoded : DriverCallerProviders.Decoded DriverCallerProviders.buffers infos)
    (left : route "_start" < 16) (right : route "f" < 16)
    (layout : T.Addresses → Layout) (places : T.Addresses → Places)
    {piece : Piece} {pad : Nat}
    (placed : layout o.plan.addresses 0 1 = some piece)
    (values : T.Addresses → List UInt64)
    {old : List UInt64} {trace : List (Nat × UInt64)}
    (writes : Writes (index (r.postBinding d)) infos (layout o.plan.addresses) old trace)
    (storedValues : values o.plan.addresses = stores old trace)
    (base : (places o.plan.addresses).base[(0,1)]? = some (piece.address + piece.offset).toNat)
    {src : Source S I Z M} {arch : A} {last : List Z} {call : Option (Nat × List Z)}
    {fields : Fields A S I Z M} {seg : Z → Segment} {e : Extra} {first x third : Segment}
    (pc : Pc src last seg e) (pages : call = some (4096,last))
    (joined : Joined src arch call fields) (rows : last.map seg = [first,x,third])
    (part : Contribution piece x pad)
    (fallback : ByteArray → Except ε ByteArray) (err : ε)
    (installed : ∀ i u, r.content o.native (LinkRoutes.zeros o.jobs.size) = .ok i →
      r.tables o.native i = .ok u → r.headers o.native u =
        DriverImageEnters.finish (resolve (index (r.postBinding d)) (v.confirm (r.settings g))
          (values (r.addresses o.native))) "_start" fallback err e seg fields u)
    (headers : DriverOpenStatic.Headers o.jobs.image) {point : Nat}
    (empty : (places o.plan.addresses).startup = some (point,point)) :
    AsksSystemFor (.driver "ld.bfd") fs args PC.program ∧
    r.run fs args = .ok o.jobs.image ∧
    (∃ i, find (index (r.postBinding d)) (v.confirm (r.settings g)) "_start" = some i ∧
      idAt (index (r.postBinding d)) (0,1) = some i ∧
      (index (r.postBinding d))[i]?.bind Cell.winner = some (0,1)) ∧
    ∃ f, File.open o.jobs.image (places o.plan.addresses).startup = .ok f ∧
      ∀ extra, Read o.jobs.image extra (places o.plan.addresses) f (text piece x pad) := by
  have table := post o site gates bind live files slices index copied
  obtain ⟨binding,i,hit,slot,source⟩ := bound decoded left right table placed writes storedValues
  have done : r.run fs args = r.checked d := by
    rw [entered.result,gates.finish,bind]
    change r.bound pop b = _
    rw [gates.bound b bind,diagnosed]; rfl
  obtain ⟨_,u,content,tables,wrote⟩ := DriverImageHeaders.atCall o
  have addr := binding.resolved []
  rw [(selected []).entry] at addr
  let actual := {e with entry := piece.address + piece.offset}
  have shape : Pc src last seg actual :=
    ⟨pc.count,pc.three,pc.backed,pc.spare,pc.stack,pc.phdr,pc.relro,pc.sections,pc.offset⟩
  rw [installed _ u content tables,o.addresses,DriverImageEnters.finish,addr] at wrote
  change run err actual seg fields u = _ at wrote
  rw [transported err shape pages joined,rows] at wrote
  obtain ⟨f,opened,_⟩ := headers.opened point
  rw [← empty] at opened
  refine ⟨(DriverScopeDisk.original .caller).asks reads command,done.trans o.result,
    ⟨i,hit,slot,source.trans decoded.entry.lookup⟩,f,opened,?_⟩
  intro extra
  exact read extra (inside part wrote headers) base (e := e) wrote headers empty f opened

#print axioms inside
#print axioms post
#print axioms pilot
end DriverPairEntry
