import DriverDeliveredHeadersProducer
import DriverProductionPublish

/-! The translated section directory writes to the tail slice.
On the static pair there are no metadata or identity notes. -/
open Aeneas Aeneas.Std Result LinkRoutes DriverWriters HeaderStage BaldStage
open DriverDeliveredHeaders DriverProductionPublish
namespace DriverPlacedCommit

structure Ranges (a : Addresses) (n : Nat) (ts hs : Stores) : Prop where
  front : ∀ y ∈ hs, y.1 < a.headers
  tail : ∀ y ∈ ts, a.finish ≤ y.1 ∧ y.1 < n

variable {ν τ : Type} [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign τ]
  {x : Settings} {s : Sections} {a : Addresses} {n : Nat} {w : Work}
  {par : Par} {old : Slice Std.U8} {sym ns ts hs ins : Stores}

set_option maxHeartbeats 1800000 in
theorem ranges (g : NoteBytes.Grows ν) (ready : HeaderClaims.Ready τ x w s a n)
    (none_ : s.note = none) (empty : s.metadata = [])
    (symbols : ∀ y ∈ sym, w.base.val ≤ y.1 ∧ y.1 < n)
    (size : old.val.length = n)
    (pr : Projected ν τ par w old sym ns ts hs) :
    ns = [] ∧ Ranges a n ts hs := by
  obtain ⟨ps,noted,mid,filled,syms,last,r1,vn,r2,vf,vs,r3,rfl,rfl,rfl⟩ := pr
  obtain ⟨ps',run,first,lastP,pieces,owned,build,_⟩ := NoteBytes.written g ready.given.room
  obtain rfl := Result.ok_injective (run.symm.trans r1)
  have nil : first = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q mq
    obtain ⟨id,k,m,_⟩ := owned q mq
    have := (ready.given.metadata id k m).1
    simp [empty] at this
  have noId : lastP = none := by
    cases e : lastP with
    | none => rfl
    | some q =>
      obtain ⟨v,h,_⟩ := build q e
      have := (ready.given.identity v h).1
      simp [none_] at this
  rw [nil,noId] at pieces
  have len : noted.val.length = n := by rw [vn,pieces]; exact size
  have d := ready.given.described
  obtain ⟨low,split,top⟩ := ready.given.sorted
  have space := d.headers.trans (low.trans top)
  refine ⟨by rw [pieces]; rfl,?_,?_⟩
  · intro y my
    have hi := (emit_range my).2
    have := d.headers
    simp only [octets,List.length_map,List.length_take,Nat.zero_add] at hi
    omega
  intro y my
  rcases List.mem_append.mp my with m | m
  · exact ⟨split.trans (symbols y m).1,(symbols y m).2⟩
  obtain ⟨positive,few⟩ := d.few
  obtain ⟨one,two,off⟩ := ready.given.shape
  obtain ⟨mid',h,rows,run,vm,_,_,count,_⟩ := HeaderBytes.wrote d.static par noted w.shoff w.shnum
    positive (by omega) d.planned ⟨one,two⟩ off (by rw [len]; exact space)
  have eq : mid' = mid := congrArg Prod.snd (Result.ok_injective (run.symm.trans r2))
  subst mid'
  have lm : mid.val.length = n := by
    rw [vm,List.length_append,List.length_append,HeaderBytes.ehdr_length,HeaderBytes.table_length,
      count,List.length_drop,len]; omega
  have lf : filled.val.length = n := by
    rw [← size_of,vf,DriverExtent.write_size,size_of,lm]
  have ls : syms.val.length = n - w.base.val := by rw [vs,List.length_drop,lf]
  have ends := (HeaderPlan.gives ready.shaped).1
  have start := ends.start
  have apart := ends.apart
  have finish := ends.finish
  obtain ⟨last',rs,write_,table,vl⟩ := SectionBytes.wrote (σ := τ) syms w.base w.tail w.plan w.tables
    ready.returns ends.arch ends.named ends.valid ends.few ends.sources start apart (by omega)
  have eq : last' = last := congrArg Prod.snd (Result.ok_injective (write_.symm.trans r3))
  subst last'
  obtain ⟨lo,hi⟩ := emit_range m
  simp only [octets,List.length_map,List.length_drop,vl,List.length_append,List.length_take,
    List.length_replicate,SectionBytes.table_length,SectionBytes.counted table] at hi
  exact ⟨split.trans (start.trans lo),by omega⟩

/-- No separate writer plan, independence or disjointness premise. -/
theorem Ranges.permissions (r : Ranges a n ts hs)
    (head : a.headers ≤ a.finish) (room : a.finish ≤ n)
    (bounded : ∀ z ∈ ins, a.headers ≤ z.1 ∧ z.1 < a.finish) :
    Apart (stages ⟨ins,[]⟩ [] ts hs) ∧ DriverFreshZeros.Bounded n (stages ⟨ins,[]⟩ [] ts hs) := by
  constructor
  · simp only [Apart,stages,List.pairwise_cons,List.Pairwise.nil,List.forall_mem_cons,
      List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,true_and]
    repeat' constructor
    all_goals
      intro y my z mz
      first
      | have := bounded y my; have := r.tail z mz; omega
      | have := bounded y my; have := r.front z mz; omega
      | have := r.tail y my; have := r.front z mz; omega
  · intro list mem z mz
    simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact lt_of_lt_of_le (bounded z mz).2 room
    · contradiction
    · contradiction
    · contradiction
    · exact (r.tail z mz).2
    · exact lt_of_lt_of_le (r.front z mz) (head.trans room)

#print axioms ranges
#print axioms Ranges.permissions
end DriverPlacedCommit
