import DriverPcBinReturn
import DriverPcToPlacedFrame

/-! From the serial classifier to the assigned outputs. File and input
section numbers come from Place, including the gap for the relocation
section. Dropping BSS from traversal does not drop either input row. -/
open Aeneas Aeneas.Std Result
open DriverPcBinReturn (Stage Bin)
open DriverClassifiedFeeds (deliveries row)
open DriverPcHandoff.Hosts (place)
open DriverPlacedWord (sections Frame Host)
open DriverPcToPlaced (Placed Selected)
namespace DriverPcPlacement

variable {σ β : Type} [bald_output_header_layout.Foreign σ] [bald_output_content_validate.Foreign β]
  {x : HeaderHandover.Layout (σ := σ)} {seed a : BaldStage.Addresses}
  {threads masks : Nat} {links : Nat → Nat → Bool} {force : Bool}
  {v : Stage} {b : Bin} {feed : DriverPcRetention.Feed}

/-- Match the complement read by serial binning to the translated
decoder, then index the assigned storage with the decoded ID. -/
def Fits (v : Stage) (b : Bin) (a : BaldStage.Addresses) (f j : Nat) (item : StoreInput.Item) : Prop :=
  ∃ (i : Std.U32) (off : Nat) (t : Host),
    place v.1.placements f j = some (i.val,off) ∧
    DriverPcToPlaced.read b f j = some (ok (some i),off) ∧
    a.outputs[i.val]? = some t ∧ off + item.room.val ≤ t.size.val

theorem fits (h : DriverPcSerial.Produced seed threads masks links force v)
    (p : Placed b x seed feed a) {f j item} (mem : (f,j,item) ∈ deliveries row links) :
    Fits v b a f j item := by
  have eq := h.places
  rw [DriverClassifiedFeeds.order] at eq
  simp only [DriverClassifiedFeeds.six,List.map_cons,List.map_nil,List.cons.injEq,
    Prod.mk.injEq,true_and,and_true] at eq
  obtain ⟨l,m,n,r,s,u⟩ := eq
  obtain ⟨la,ma,na,ra,sa,ua⟩ := DriverPcToPlaced.six p.2.1
  obtain ⟨_,code,datum,tail,_⟩ := DriverPcToPlaced.storageSizes p
  obtain ⟨c,hc,sc⟩ := Option.map_eq_some_iff.mp code
  obtain ⟨d,hd,sd⟩ := Option.map_eq_some_iff.mp datum
  obtain ⟨z,hz,sz⟩ := Option.map_eq_some_iff.mp tail
  rcases (DriverClassifiedFeeds.members links f j item).mp mem with
    ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨0#u32,0,c,l,la,hc,by rw [sc]; decide⟩
  · exact ⟨1#u32,0,d,m,ma,hd,by rw [sd]; decide⟩
  · exact ⟨2#u32,0,z,n,na,hz,by rw [sz]; decide⟩
  · exact ⟨0#u32,8,c,r,ra,hc,by rw [sc]; decide⟩
  · exact ⟨1#u32,1,d,s,sa,hd,by rw [sd]; decide⟩
  · exact ⟨2#u32,0,z,u,ua,hz,by rw [sz]; decide⟩

/-- The stage sections use the original serial arenas. All consumers
share the address result of returned, for either command and policy. -/
structure Bound (v : Stage) (b : Bin) (x : HeaderHandover.Layout (σ := σ))
    (seed : BaldStage.Addresses) (feed : DriverPcRetention.Feed) (initial : BaldStage.Sections)
    (links : Nat → Nat → Bool) (a : BaldStage.Addresses) (text : Host)
    (job : DriverAppliedWord.CopySite β) : Prop where
  finish : DriverPcBinReturn.finish v = some b
  outputs : b.outsecs = v.1.outsecs
  tables : b.placements = v.1.placements
  placed : Placed b x seed feed a
  selected : ∀ strip, Selected strip b
  rows : ∀ f j item, (f,j,item) ∈ deliveries row links → Fits v b a f j item
  frame : ∀ still protect, Frame x seed initial still protect
    (sections initial v.1.outsecs v.1.placements) a text job

theorem bind (h : DriverPcSerial.Produced seed threads masks links force v)
    (ret : DriverPcBinReturn.finish v = some b)
    (x : HeaderHandover.Layout (σ := σ)) (feed : DriverPcRetention.Feed)
    (initial : BaldStage.Sections) (blank : DriverProductionApplyTables.Copy.Output (σ := β)) :
    ∃ a t, ∃ job : DriverAppliedWord.CopySite β, Bound v b x seed feed initial links a t job := by
  obtain ⟨eq,tail,ready,_⟩ := DriverPcBinReturn.identify h ret
  have out : b.outsecs = v.1.outsecs := congrArg DriverPcFinalBin.Returned.outsecs eq
  have ps : b.placements = v.1.placements := congrArg DriverPcFinalBin.Returned.placements eq
  rw [h.tail.2.2.1] at tail
  obtain ⟨a,p⟩ := DriverPcToPlaced.returned (by rw [out,ps]; exact h.tail.1) ready x seed feed
  obtain ⟨_,_,_,_,t,job,frame⟩ := DriverPcToPlaced.frame p initial blank
  rw [out,ps] at frame
  exact ⟨a,t,job,ret,out,ps,p,DriverPcToPlaced.selected tail,fun _ _ _ => fits h p,frame⟩

theorem pc (seed : BaldStage.Addresses) (threads : Nat) (links : Nat → Nat → Bool) (force : Bool)
    (x : HeaderHandover.Layout (σ := σ)) (feed : DriverPcRetention.Feed)
    (initial : BaldStage.Sections) (blank : DriverProductionApplyTables.Copy.Output (σ := β)) :
    ∃ v b a t, ∃ job : DriverAppliedWord.CopySite β,
      DriverPcSerial.Produced seed threads 2 links force v ∧ Bound v b x seed feed initial links a t job := by
  obtain ⟨v,h,_⟩ := DriverPcSerial.produce seed threads links force
  obtain ⟨b,ret,_⟩ := DriverPcBinReturn.onMarked h
  obtain ⟨a,t,job,bound⟩ := bind h ret x feed initial blank
  exact ⟨v,b,a,t,job,h,bound⟩

#print axioms fits
#print axioms bind
#print axioms pc
end DriverPcPlacement
