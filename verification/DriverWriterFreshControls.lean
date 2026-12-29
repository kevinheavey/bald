import DriverWriterFresh
import DriverFreshCapacityControls
import DriverExtentExamples

namespace DriverWriterFresh.Controls
open LinkReference.Equivalence DriverProductionObserve BufferChain DriverPositiveExample
open DriverFreshCapacity DriverWriters LinkRoutes DriverExtent.Examples
open SystemLink.Stages (LayoutRoom LayoutImage)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def code : LayoutRoom := {name := ".text", size := 9, align := 1, code := true}
private def data : LayoutRoom := {name := ".data", size := 2, align := 1}
private def plan (off : Nat) : Plan :=
  ⟨#[code,data],{image 136 with places := #[⟨0x400078,120,9⟩,⟨0x400000+off,off,2⟩]},
    fun _ _ => .inputs,136,208⟩

private def patched : ByteArray := ⟨#[72,141,5,1,0,0,0,195]⟩
private def result := returned PC.first LinkShared.second 120 132 patched
private def tail : Separation.Tail := ⟨zeros 0,zeros 0,⟨#[0,46,97,0]⟩,zeros 64⟩
private def inputs := (shares result).flatMap DriverStoreBounds.Share.trace
private def tables := stores (tail.pieces 136)
private def headers := stores [(0,zeros 64),(64,zeros 56)]
private def writer : Calls types.types := {calls (some 208) with
  contents := fun _ _ _ _ _ => some ⟨inputs,[]⟩
  tables := fun _ _ _ _ _ => some tables
  headers := fun _ _ _ _ _ => some headers}

private def jobs : Writers writer () [] () () () :=
  ⟨208,⟨inputs,[]⟩,[],[],tables,headers,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem read : Returned PC.files (plan 132) result := by
  refine ⟨⟨PC.first,LinkShared.second,rfl,rfl,rfl⟩,by kernel_rfl,?_,?_,?_,by decide⟩
  · exact Bool.and_eq_true_iff.mpr
      ⟨LayoutImage.pairs_apart (by decide),LayoutImage.pairs_apart (by decide)⟩
  · exact ⟨code,⟨0x400078,120,9⟩,List.mem_cons_self,rfl,rfl,rfl⟩
  · exact ⟨data,⟨0x400084,132,2⟩,.tail _ List.mem_cons_self,rfl,rfl,rfl⟩

private def evidence : DriverStoreBounds.Evidence jobs := by
  refine ⟨plan 132,0,tail,shares result,[],zeros 64,zeros 56,?_,by decide,by decide,?_,?_,
    by intro q m; contradiction,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact DriverExtent.checked (by decide) (by decide) (q := setting) (by decide) (by decide)
  · intro q m
    simp only [shares,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact .inl ⟨code,⟨0x400078,120,9⟩,List.mem_cons_self,rfl,rfl,by decide,by decide +kernel⟩
    · exact .inl ⟨code,⟨0x400078,120,9⟩,List.mem_cons_self,rfl,rfl,by decide,by decide +kernel⟩
    · exact .inl ⟨data,⟨0x400084,132,2⟩,.tail _ List.mem_cons_self,rfl,rfl,by decide,by decide +kernel⟩
    · exact .inl ⟨data,⟨0x400084,132,2⟩,.tail _ List.mem_cons_self,rfl,rfl,by decide,by decide +kernel⟩
  · intro j m
    simp only [shares,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact ⟨_,read.patch⟩
    · exact ⟨result.provider,rfl⟩
    · exact ⟨result.first,rfl⟩
    · exact ⟨result.second,rfl⟩

private def m : Input Unit Unit :=
  ⟨DriverFreshCapacity.Controls.live,id,fun _ => some 208,fun _ => 136⟩
private def disk := DriverFreshZeros.resize ByteArray.empty 208
private theorem mapping : Mapping m () jobs disk :=
  ⟨rfl,DriverFreshCapacity.Controls.stable,DriverFreshCapacity.Controls.extension,rfl,rfl,
   ⟨disk.size,rfl⟩,⟨fun i => disk.data[i]?.getD 255,rfl⟩,by decide⟩
private def pass : Edit Nat := fun b => (.ok (),b)
private def ops (_ : Unit) : PrefixCalls Nat :=
  ⟨fun _ => .ok result,0,0,pass,pass,pass,some (.error 9)⟩

example {G P R D : Type} (r : Sites types.types Nat G P R D Unit) :
    (prefixJob (smallJob m ops ()) (zeros jobs.size)).2.size = 136 ∧
    BufferChain.content (smallJob m ops ()) (zeros jobs.size) =
      .ok (write (zeros jobs.size) inputs) := by
  obtain ⟨_,_,fields,room⟩ := mapped m r (fun _ => 1) () evidence mapping rfl
  have reads := DriverScopeDisk.original .caller
  have own := read.owned reads evidence.layout room
  refine ⟨DriverWriterFresh.prefixSize m ops r (fun _ => 1) () evidence mapping rfl reads
    ⟨rfl,rfl⟩ (by intro u h; cases h; exact read) fields.fresh rfl,?_⟩
  have eq := DriverWriterFresh.content m ops () evidence ⟨rfl,rfl⟩ rfl own
    (acquired m r (fun _ => 1) () fields.fresh).2.2 rfl rfl
  simpa only [show jobs.one.notes = [] from rfl,show jobs.one.inputs = inputs from rfl,List.append_nil] using eq

-- A successful mapping can still have a split inside the second data share.
example : acquire m.os () 133 208 = some (zeros 208) ∧
    ¬result.Owned (front 133 (zeros 208)) :=
  ⟨DriverFreshCapacity.Controls.supported (n := 208) (sym := 133) (by decide) (by decide),
   fun h => (by decide : ¬result.dataAt + 2 ≤ (front 133 (zeros 208)).size) h.fits⟩

-- Both mapped ranges fit individually, but byte 128 is claimed twice.
example : (plan 128).image.mapped (plan 128).rooms = true ∧ ¬ Hosts (plan 128) 120 128 := by
  refine ⟨by decide,fun h => ?_⟩
  have pairs := LayoutImage.apart_pairs (Bool.and_eq_true_iff.mp h.files).2
  exact absurd pairs (by decide)

-- Reading the same four-byte field from a truncated caller loses the ret.
private def short := returned PC.first LinkShared.second 120 132 (patched.extract 0 7)
example : short.field = result.field ∧ ¬Returned PC.files (plan 132) short := by
  refine ⟨by decide,fun h => ?_⟩
  have len := (CoreLink.Patch.puts_exact h.patch (by simp)).1
  exact (by decide +kernel : short.caller.size ≠ short.source.size) len

end DriverWriterFresh.Controls
