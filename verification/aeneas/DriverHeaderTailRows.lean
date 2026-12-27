import DriverStaticRowsProducer
import DriverHeaderNote

/-! Only the reachable numbering supports the unmodified callees.
Keep both their result and the catalog adapter's result on that path. -/
namespace DriverHeaderTail
open Aeneas Aeneas.Std Result HeaderStage HeaderImage DriverStaticRows
open bald_output_section_headers DriverDeliveredHeaders LinkRoutes DriverWriters

def Agreement (t : TailLayout) : Prop :=
  ∃ n d, bald_output_section_links.SectionNumbering.new (Slice.len t.order) = ok (.Ok n) ∧
    n.output_count = Slice.len t.order ∧
    @dynamic_links Direct direct t n = ok (.Ok d) ∧ dynamic_links (σ := Bound) t n = ok (.Ok d) ∧
    ∀ k o, ∃ r, @bald_output_section_headers.relations Direct direct t d k o = ok r ∧
      bald_output_section_headers.relations (σ := Bound) t d k o = ok r

theorem agreement {t : TailLayout} (st : DriverStaticRows.Static t) (ord : Ordered t)
    (arch : t.arch = .X86_64) : Agreement t := by
  obtain ⟨n,d,run,count,same,got,stable,all⟩ := reached st ord arch
  refine ⟨n,d,run,count,got,?_,?_⟩
  · change Raw.dynamic_links t (numbered t n) = _
    rw [same,got]
  · intro k o
    obtain ⟨r,call⟩ := all k o
    refine ⟨r,call,?_⟩
    change Raw.relations t (fixed t d) k o = _
    rw [stable,call]

structure Joined (x : BaldStage.Settings) (s : BaldStage.Sections) (w : Work) (n : Nat) : Prop where
  shaped : HeaderPlan.Shaped w n
  mapped : n ≤ Std.Usize.max
  static : DriverStaticRows.Static w.tail
  off : x.finish.buildId = none
  known : HeaderNote.Known x s w
  ordinary : DriverHeaderNote.Ordinary w.notes
  id : w.notes.build_id = none

namespace Joined
variable {x : BaldStage.Settings} {s : BaldStage.Sections} {w : Work} {n : Nat}
    {a : BaldStage.Addresses} (h : Joined x s w n)
include h

theorem calls : Agreement w.tail :=
  agreement h.static ⟨h.shaped.valid,h.shaped.few⟩ h.shaped.arch

theorem rows : SectionRows.Returns Bound w.tail ∧
    ∃ v, @headers Direct direct w.tail w.plan w.tables = ok (.Ok v) ∧
      SectionRows.Table w.tail w.plan v.val :=
  DriverStaticRows.work h.static h.shaped

theorem ready (given : Given w s a n) (rowed : Rowed w.layout a n) (lab : Labelled w a) :
    HeaderClaims.Ready Bound x w s a n :=
  ⟨given,h.shaped,rowed,lab,h.rows.1,h.mapped,h.known⟩

variable (ν : Type) [bald_output_notes.Foreign ν]

theorem empty : bald_output_notes.notes (σ := ν) w.notes w.own =
    ok (alloc.vec.Vec.new NoteBytes.Piece) :=
  DriverHeaderNote.empty ν h.ordinary h.id w.own

theorem projected (par : Par) (old : Slice Std.U8) (sym ns ts hs : Stores) :
    Projected ν Bound par w old sym ns ts hs ↔
      ns = [] ∧ @Projected ν Direct _ direct par w old sym ns ts hs := by
  have same := DriverStaticRows.projected (ν := ν) (old := old) (sym := sym) (ns := ns)
    (ts := ts) (hs := hs) h.static h.shaped par
  exact ⟨fun run => ⟨((DriverHeaderNote.projected ν h.ordinary h.id).mp run).1,same.mp run⟩,
    fun run => same.mpr run.2⟩

#print axioms agreement
#print axioms calls
#print axioms rows
#print axioms ready
#print axioms empty
#print axioms projected
end Joined
end DriverHeaderTail
