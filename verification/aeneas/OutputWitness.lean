import PlacedWitness
import BaldJoin
import SharedBytes

/-! The file for the link of `PlacedWitness`. It meets what the claim assumes about each of Bald's writers, and so the claim accepts it. -/
open Aeneas Aeneas.Std Result
namespace OutputWitness
noncomputable section
open LinkObjects LinkReference LinkPlan BaldStage LinkShared SharedObjects ArrangeWitness PlacedWitness
open LinkResolve hiding Common Demand
open bald_output_apply_types
open Relr.Elf (number bytes)
set_option maxRecDepth 100000

/-! ## The bytes -/

/-- A number of `n` bytes. -/
def le (n v : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (v >>> (8*i))

def program_header (flags offset addr filesz memsz : Nat) : List UInt8 :=
  le 4 1 ++ le 4 flags ++ le 8 offset ++ le 8 addr ++ le 8 addr ++ le 8 filesz ++ le 8 memsz ++ le 8 4096

/-- The ELF header and one program header for each segment. The file has no section headers. -/
def head : List UInt8 :=
  le 8 0x00010102464c457f ++ le 8 0 ++ le 2 2 ++ le 2 62 ++ le 4 1 ++ le 8 4198400 ++ le 8 64 ++ le 8 0 ++ le 4 0 ++ le 2 64 ++ le 2 56 ++ le 2 2 ++ le 6 0 ++
    program_header 5 4096 4198400 2 2 ++ program_header 6 8192 4202496 2 24

/-- The bytes of the inputs: two `ret`, then 5 and 6. -/
def inputs_ (i : Nat) : UInt8 := if i = 4096 ∨ i = 4097 then 195 else if i = 8192 then 5 else if i = 8193 then 6 else 0

def file (byte : Nat → UInt8) : ByteArray := ⟨((List.range 8194).map byte).toArray⟩

/-- The file as stage 87 leaves it, and the finished one. -/
def filled_ : ByteArray := file inputs_
def image : ByteArray := file fun i => if i < 176 then head.getD i 0 else inputs_ i

theorem file_size (f) : (file f).size = 8194 := by simp [file,ByteArray.size]
theorem file_at (f) (i : Nat) : (file f).data[i]? = if i < 8194 then some (f i) else none := by
  simp only [file,List.getElem?_toArray,List.getElem?_map]
  split
  · rename_i h; rw [List.getElem?_range h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem byte_at {b : ByteArray} {i : Nat} {v : UInt8} (h : b.data[i]? = some v) : bytes b i = v.toNat := by
  obtain ⟨small,is⟩ := Array.getElem?_eq_some_iff.mp h
  unfold bytes
  rw [dite_eq_left (show i < b.size from small)]
  exact congrArg UInt8.toNat is

/-! ## The writers -/


theorem zone_of {i : Nat} (h : i = 4096 ∨ i = 4097 ∨ i = 8192 ∨ i = 8193) : inputZone sections addresses i := by
  have low (k) : k ∉ sections.frames ∧ sections.note ≠ some k ∧ k ∉ sections.metadata := ⟨List.not_mem_nil,(nomatch ·),List.not_mem_nil⟩
  by_cases code : i < 8192
  · exact ⟨0,(low 0).1,(low 0).2.1,(low 0).2.2,outputs_[0],rfl,by decide,by decide,by show 4096 ≤ i; omega,by show i < 4096 + 2; omega⟩
  · exact ⟨1,(low 1).1,(low 1).2.1,(low 1).2.2,outputs_[1],rfl,by decide,by decide,by show 8192 ≤ i; omega,by show i < 8192 + 2; omega⟩

section
variable {t : Target} (knows : Knows settings demand [first,second] files match_ binding (fun _ _ => true) t) (scanned : Scanned t)
  (every : ∀ p ∈ decoded.2.1, p ∈ t.job.parts)
include knows scanned every

omit knows scanned every in
theorem bytes_of (n : Nat) (low : n < 6) : (part n low).block.sites = stored[n]'low := by
  have h : (decoded.2.1.map (·.block.sites))[n]? = stored[n]? := by rw [filled.1]
  rw [List.getElem?_map,List.getElem?_eq_getElem (six ▸ low),List.getElem?_eq_getElem (l := stored) low] at h
  exact Option.some.inj h

/-- The place of each part. -/
theorem bases : (plan t).base addresses (part 0) = ⟨1,4198400,4096⟩ ∧ (plan t).base addresses (part 1) = ⟨2,4202496,8192⟩ ∧
    (plan t).base addresses (part 3) = ⟨8589934593,4198401,4097⟩ ∧ (plan t).base addresses (part 4) = ⟨8589934594,4202497,8193⟩ := by
  obtain ⟨s0,s1,_,s3,s4,_⟩ := seats knows scanned every
  have find {p : Part} {s : Shape} (has : Has p s) {k n : Nat} (at_ : seat s.id = (k,n)) (o) (there : addresses.outputs[k]? = some o) (some_ : s.size ≠ 0) :
      (plan t).base addresses p = ⟨s.id,o.addr.val + n,o.offset.val + n⟩ := by
    unfold Plan.base
    rw [show (plan t).place p.block.id = (k,n) by rw [has.1]; exact at_]
    simp only [there,coordinate,has.1,show p.size ≠ 0 by rw [has.2.2.2.1]; exact some_,ite_false]
  exact ⟨find p0 s0 _ rfl (by decide),find p1 s1 _ rfl (by decide),find p3 s3 _ rfl (by decide),find p4 s4 _ rfl (by decide)⟩

/-- The four fields of the program, each a byte of an input. -/
def written_ : List LinkLayout.Field := [⟨.literal,4096,4198400,0,195⟩,⟨.literal,8192,4202496,0,5⟩,⟨.literal,4097,4198401,0,195⟩,⟨.literal,8193,4202497,0,6⟩]

/-- The fields of one part, by its number. -/
def rowed (id : Nat) : List LinkLayout.Field :=
  if id = 1 then [written_[0]] else if id = 2 then [written_[1]] else if id = 8589934593 then [written_[2]] else if id = 8589934594 then [written_[3]] else []

theorem fields_ {p : Part} (mp : p ∈ t.job.parts) :
    p.block.sites.map (place ((plan t).layout addresses t) (oracle t.job.source.input)) = rowed p.block.id := by
  obtain ⟨b0,b1,b3,b4⟩ := bases knows scanned every
  have at_ := BaldStage.at_part (a := addresses) (merged knows scanned every) (by rw [(cut_ knows scanned every).2.1]; exact mp : p ∈ (plan t).parts t)
  have one {n low} (is : p = part n low) {id v : Nat} {b : Base} (has : (plan t).base addresses p = b) (stored_ : stored[n]'low = [byte id v]) (same : p.block.id = id) :
      p.block.sites.map (place ((plan t).layout addresses t) (oracle t.job.source.input)) = [⟨.literal,b.file,b.address,0,v⟩] := by
    rw [has,same] at at_
    rw [congrArg (·.block.sites) is,bytes_of,stored_]
    simp [place,byte,at_]
  rcases parted (inside knows mp) with is | is | is | is | is | is <;> rw [is]
  · rw [p0.1,← is,one is (is ▸ b0) rfl (is ▸ p0.1)]; rfl
  · rw [p1.1,← is,one is (is ▸ b1) rfl (is ▸ p1.1)]; rfl
  · rw [p2.1,bytes_of]; rfl
  · rw [p3.1,← is,one is (is ▸ b3) rfl (is ▸ p3.1)]; rfl
  · rw [p4.1,← is,one is (is ▸ b4) rfl (is ▸ p4.1)]; rfl
  · rw [p5.1,bytes_of]; rfl

theorem applied : Applied match_ sections addresses t (plan t) (BaldStage.zeros 8194) filled_ := by
  obtain ⟨cut,parts,both⟩ := cut_ knows scanned every
  obtain ⟨none_,tls,whole⟩ := still_ knows
  refine ⟨⟨(file_size _).trans (BaldStage.zeros_size _).symm,fun i no => ?_⟩,fun b keeps _ => ⟨?_,fun x h => by rw [none_] at h; cases h⟩,?_⟩
  · unfold filled_ BaldStage.zeros
    rw [file_at,Array.getElem?_replicate]
    split
    · have free : ¬(i = 4096 ∨ i = 4097 ∨ i = 8192 ∨ i = 8193) := fun h => no (.inl (zone_of h))
      have : inputs_ i = 0 := by unfold inputs_; split; omega; split; omega; split; omega; rfl
      rw [this]
    · rfl
  · rw [(both _).1,show (plan t).aliases = [] from rfl,physical_same whole]
    have small : b.size = 8194 := keeps.1.trans (file_size _)
    have here {i : Nat} (h : i = 4096 ∨ i = 4097 ∨ i = 8192 ∨ i = 8193) : bytes b i = (inputs_ i).toNat := by
      refine byte_at ((keeps.2 i (zone_of h)).trans ?_)
      unfold filled_
      rw [file_at,ite_eq_left (by omega)]
    have members {f} (mf : f ∈ LinkPlan.plan t.job.source ((plan t).layout addresses t) (oracle t.job.source.input)) : f ∈ written_ := by
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mf
      obtain ⟨c,mc,mx⟩ := List.mem_flatMap.mp mx
      have mc := (List.mem_filter.mp (List.mem_filter.mp mc).1).1
      rw [whole.1] at mc
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mc
      have h := List.mem_map_of_mem (f := place ((plan t).layout addresses t) (oracle t.job.source.input)) mx
      rw [fields_ knows scanned every mp] at h
      unfold rowed at h
      repeat' split at h
      all_goals simp at h
      all_goals rw [h]; simp [written_]
    refine ⟨?_,?_,⟨⟨fun f mf => ?_,?_⟩,fun f mf => ?_⟩,rfl⟩
    · rw [(program knows.selects).2.2]; exact (valid_exact _).mp filled.2
    · have h := (merged knows scanned every).covered addresses.block _ (.head _)
      rw [(both _).1] at h
      show covers t.job.source ((plan t).layout addresses t) (oracle t.job.source.input) = true
      rw [covers_ids ((layout_ids _ _ _).trans (blank_ids _ _).symm)]
      exact h
    · show f.fits b.size = true
      rw [small]
      exact (by decide : ∀ f ∈ written_, f.fits 8194 = true) f (members mf)
    · show (LinkPlan.plan t.job.source ((plan t).layout addresses t) (oracle t.job.source.input)).Pairwise LinkLayout.Field.apart
      have sub : (LinkPlan.plan t.job.source ((plan t).layout addresses t) (oracle t.job.source.input)).Sublist
          (t.job.parts.flatMap fun p => rowed p.block.id) := by
        have all_ : (t.job.parts.flatMap fun p => rowed p.block.id) =
            (t.job.source.blocks.flatMap Block.sites).map (place ((plan t).layout addresses t) (oracle t.job.source.input)) := by
          rw [whole.1,List.flatMap_map,List.map_flatMap]
          exact List.flatMap_congr fun p mp => (fields_ knows scanned every mp).symm
        rw [all_]
        exact (List.Sublist.flatMap (List.filter_sublist.trans List.filter_sublist) _).map _
      refine List.Pairwise.sublist sub (List.pairwise_flatMap.mpr ⟨fun p _ => ?_,?_⟩)
      · unfold rowed; repeat' split
        all_goals simp
      · refine (List.pairwise_map.mp (unique_ knows scanned)).imp fun {p q} ne f mf g mg => ?_
        unfold rowed at mf mg
        repeat' split at mf
        all_goals repeat' split at mg
        all_goals simp only [List.mem_singleton,List.not_mem_nil] at mf mg
        all_goals first | (exfalso; omega) | (subst mf mg; decide)
    · show LinkLayout.Holds (bytes b) f
      have b0 := here (.inl rfl)
      have b1 := here (.inr (.inl rfl))
      have b2 := here (.inr (.inr (.inl rfl)))
      have b3 := here (.inr (.inr (.inr rfl)))
      have mf := members mf
      simp only [written_,List.mem_cons,List.not_mem_nil,or_false] at mf
      rcases mf with rfl | rfl | rfl | rfl
      · show [bytes b 4096] = _; rw [b0]; decide
      · show [bytes b 8192] = _; rw [b2]; decide
      · show [bytes b 4097] = _; rw [b1]; decide
      · show [bytes b 8193] = _; rw [b3]; decide
  · rw [cut]
    intro b _ p mp q _ _ _ start_
    exfalso
    rcases parted (inside knows mp) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p0.2.1,p0.2.2.1] at start_; exact absurd start_ (by decide)
    · rw [p1.2.1,p1.2.2.1] at start_; exact absurd start_ (by decide)
    · rw [p2.2.1,p2.2.2.1] at start_; exact absurd start_ (by decide)
    · rw [p3.2.1,p3.2.2.1] at start_; exact absurd start_ (by decide)
    · rw [p4.2.1,p4.2.2.1] at start_; exact absurd start_ (by decide)
    · rw [p5.2.1,p5.2.2.1] at start_; exact absurd start_ (by decide)
end

theorem headed (g : Plan) (t : Target) : Headed match_ sections addresses t g filled_ image := by
  have rows : loads image = addresses.loads := by rw [headers_]; decide +kernel
  have each : ∀ h ∈ loads image, h.segment.kind = 1 := by rw [rows,headers_]; decide
  have none_ {k} (ne : k ≠ 1) : (loads image).filter (·.segment.kind == k) = [] :=
    List.filter_eq_nil_iff.mpr fun h mh => by rw [each h mh]; simpa using ne.symm
  refine {
    touches := ⟨(file_size _).trans (file_size _).symm,fun i no => ?_⟩
    table := ⟨?_,?_,?_⟩
    bounded := by decide +kernel
    others := fun h mh => by rw [each h mh]; exact ⟨by decide,by decide,fun no => absurd no (by decide)⟩
    magic := by decide +kernel
    kind := by decide +kernel
    entry := by decide +kernel
    header := by decide +kernel
    size := by rw [show image.size = 8194 from file_size _]; decide
    noted := fun _ _ no => nomatch no }
  · unfold image filled_
    have late : ¬i < 176 := fun h => no (.inl (.inl h))
    rw [file_at,file_at,ite_eq_right late]
  · rw [rows]; exact List.filter_eq_self.mpr fun h mh => by rw [each h (rows ▸ mh)]; rfl
  · unfold LinkReference.Tls.Audit.headerRows; rw [none_ (by decide)]; rfl
  · rw [none_ (by decide)]; rfl

/-! ## The claim -/

/-- The link has no unwind records, so stage 88 leaves the file as it is. -/
theorem unwound {t : Target} (knows : Knows settings demand [first,second] files match_ binding (fun _ _ => true) t) (g : Plan) :
    Unwound demand sections addresses t g filled_ filled_ :=
  ⟨⟨rfl,fun _ _ => rfl⟩,fun x h => by rw [(still_ knows).1] at h; cases h⟩

/-- **All that the claim assumes about Bald holds together for this link**: `Placed`, and what the three writers say about their files. -/
theorem complete : ∃ t, Placed stages LinkShared.Run.files LinkShared.Run.args demand SharedCommand.files_ [first,second] match_ program_ [] sections addresses t (plan t) ∧
    Applied match_ sections addresses t (plan t) (BaldStage.zeros 8194) filled_ ∧ Unwound demand sections addresses t (plan t) filled_ filled_ ∧
    Headed match_ sections addresses t (plan t) filled_ image := by
  obtain ⟨t,knows,scanned,every⟩ := known
  exact ⟨t,placed_at knows scanned every,applied knows scanned every,unwound knows _,headed _ _⟩

/-- So the claim accepts the file as a link of the two objects. -/
theorem witness_meets : LinkReference.Equivalence.Meets demand image := by
  obtain ⟨t,h,one,two,three⟩ := complete
  have plain := h.planned.plain h.understood
  have arranged := h.planned.arranged
  have merged := h.planned.merged
  have done := finished arranged h.addressed one two three
  have placed := h.addressed.placed
  have image_ := holds plain arranged merged h.addressed done
  have order := kept arranged merged h.addressed done
  refine ⟨image,.inl rfl,?_⟩
  cases h.planned.knows.selects with
  | runtime mode _ => cases mode
  | ordinary _ found =>
    refine .inr ⟨_,_,?_,image_,order⟩
    refine cut_source (plan _) merged.divides (.unframed (.named found (placed.1.loads ?_)) placed.2)
    rw [three.table.loaded]
    exact List.filter_eq_self.mpr fun x mem => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl

#print axioms complete
#print axioms witness_meets
end
end OutputWitness
