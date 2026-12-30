import ThreadSections
import FileRuns

/-! The parallel binner, too, gives an output section thread-local sections only, or none. A file refuses to put both kinds in one
run, and the link refuses to put runs of both kinds in one section. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks (Chunk)
open bald_layout_bin_chunks.lookup (ChunkLookup)
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSectionId)
open ChunkPlaces (Entry Placed inside)
open StoreInput StoreLink RunMembers FileRuns ThreadSections
namespace RunKinds

/-- A run, and its sections, are of the kind that `store_run` looks at. -/
def Pure (q : Item × List Item) : Prop := tls q.1.flags = tls q.1.look ∧ ∀ x ∈ q.2, tls x.flags = tls q.1.look

private theorem through {a b : Std.U64} (h : a.bv &&& spread.bv = b.bv &&& spread.bv) : tls a = tls b := by
  have cut (y : BitVec 64) : y &&& 1024#64 = (y &&& spread.bv) &&& 1024#64 := by rw [BitVec.and_assoc]; congr 1
  unfold tls
  rw [cut a.bv,h,← cut]

/-- What one file packs. -/
theorem file_pure {look : ChunkLookup} {cs : List Chunk} {log : List Entry} {head : Nat → Nat} {run : Chunk → Item} {item : Entry → Item}
    {lld : Bool} (p : Placed look cs log head fun _ => False) (takes : ∀ e ∈ log, Takes lld e) (reads : ∀ e ∈ log, Reads lld e (item e))
    (carries : ∀ c ∈ cs, Reads lld (whole c) (run c)) : ∀ q ∈ runs cs log run item, Pure q := by
  have asks : ∀ e ∈ log, tls e.wx = tls e.ask.flags := fun e me => by
    unfold tls
    rw [takes e me,BitVec.and_assoc]
    congr 1
    cases lld <;> decide
  intro q mq
  unfold runs at mq
  obtain ⟨⟨c,i⟩,mi,rfl⟩ := List.mem_map.mp mq
  have here := List.mem_zipIdx_iff_getElem?.mp mi
  have mine := carries c (List.mem_of_getElem? here)
  have look_ : (run c).look = c.first_flags := mine.look
  refine ⟨?_,fun x mx => ?_⟩
  · rw [look_,through mine.flags]
    exact p.marks.clean asks i c here
  · obtain ⟨e,me,rfl⟩ := List.mem_map.mp mx
    obtain ⟨ml,is⟩ : e ∈ log ∧ e.run = i := by simpa [inside] using me
    rw [look_,through (reads e ml).flags,asks e ml]
    exact p.marks.alike e ml c (is ▸ here)

/-- The sections of a link, from what is known of the runs. -/
theorem members_alike {rs : List (Item × List Item)} {ps : List (OutputSectionId × Std.U64)} (pure_ : ∀ q ∈ rs, Pure q)
    (same : ∀ a ∈ places (rs.map (·.1)) ps, ∀ c ∈ places (rs.map (·.1)) ps, c.2.1 = a.2.1 → tls c.1.flags = tls a.1.flags) :
    ∀ a ∈ inputs rs ps, ∀ c ∈ inputs rs ps, c.2.1 = a.2.1 → tls c.1.flags = tls a.1.flags := by
  -- Each section stands for its run.
  have back : ∀ m ∈ inputs rs ps, ∃ o ∈ places (rs.map (·.1)) ps, m.2.1 = o.2.1 ∧ tls m.1.flags = tls o.1.flags := by
    intro m mm
    obtain ⟨x,mx,mo⟩ := List.mem_flatMap.mp mm
    obtain ⟨home,mem⟩ := opened_home mo
    refine ⟨x.1,(List.of_mem_zip mx).1,home,?_⟩
    obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mx
    have low : i < rs.length := by simp only [List.length_zip,List.length_map] at lt; omega
    obtain ⟨one,two⟩ : x.1.1 = rs[i].1 ∧ x.2 = rs[i].2 := by
      rw [← eq]
      simp [places]
    obtain ⟨own,each⟩ := pure_ rs[i] (List.getElem_mem low)
    rw [one,own]
    exact each _ (two ▸ mem)
  intro a ma c mc near
  obtain ⟨o,mo,ho,fo⟩ := back a ma
  obtain ⟨u,mu,hu,fu⟩ := back c mc
  rw [fo,fu]
  exact same o mo u mu (by rw [← ho,← hu]; exact near)

/-- **GNU mode's parallel binner.** -/
theorem gnu_alike {σ : Type} [Foreign σ] {names : Slice Std.U8 → Prop} (honest : RunLookup.Honest σ names) {recent : bald_layout_bin_serial.runs.Recent} {out last : OutSecs}
    {rs : List (Item × List Item)} {ps : List (OutputSectionId × Std.U64)} (new : bald_layout_bin_serial.runs.Recent.new = ok recent)
    (par : RunLoop.GnuRuns recent out (rs.map (·.1)) ps last) (start : Start out) (few : rs.length < 2^32)
    (ready : ∀ q ∈ rs, StoreGnu.gnu.Fit q.1 ∧ RunLoop.Trim false q.1) (pure_ : ∀ q ∈ rs, Pure q)
    (mine : ∀ q ∈ rs, names q.1.called) :
    ∀ a ∈ inputs rs ps, ∀ c ∈ inputs rs ps, c.2.1 = a.2.1 → tls c.1.flags = tls a.1.flags := by
  obtain ⟨recent',new',rem⟩ := RunLookup.new_remembers honest out
  cases (by simpa using new.symm.trans new' : recent = recent')
  have each : ∀ x ∈ rs.map (·.1), ∃ q ∈ rs, q.1 = x := fun x m => List.mem_map.mp m
  have fit : ∀ x ∈ rs.map (·.1), StoreGnu.gnu.Fit x := fun x m => by obtain ⟨q,mq,rfl⟩ := each x m; exact (ready q mq).1
  have trim : ∀ x ∈ rs.map (·.1), RunLoop.Trim false x := fun x m => by obtain ⟨q,mq,rfl⟩ := each x m; exact (ready q mq).2
  have room : (rs.map (·.1)).length < 2^32 := by simpa using few
  have filled := RunLoop.gnu_filled honest par (start_stands start) rem (by simpa [start.1] using few) fit trim
    fun x m => by obtain ⟨q,mq,rfl⟩ := each x m; exact mine q mq
  exact members_alike pure_ (alike StoreGnu.gnu_rule run_checks filled start room fit (fun x m _ _ _ => RunLoop.run_took (trim x m))
    fun x m => by obtain ⟨q,mq,rfl⟩ := each x m; exact (pure_ q mq).1)

#print axioms file_pure
#print axioms members_alike
#print axioms gnu_alike
end RunKinds
