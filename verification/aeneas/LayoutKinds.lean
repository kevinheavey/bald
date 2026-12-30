import LayoutContents
import BinRows
import ConstructorOrder

/-! The kinds of Bald's output sections in the words of the claim about the layout, and the order of the constructors in them. `BinRows` says what the type
and the permissions of a section of the binners say about its inputs. -/
open Aeneas Aeneas.Std Result
namespace LayoutContents
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection)
open OutputLookup
open StoreInput StoreLink StoreGnu BinRows
open LinkReference (Named.mixed)
open LinkObjects (Part)
open SystemLink (outputName priority)
open SystemLink.Stages (LayoutRoom LayoutPart Piece)
open SystemLink.Stages.LayoutRooms (Toned sooner ordered)

/-- The claim and the reference for static links speak of the same input. -/
structure Tells (p : Piece) (q : Part) : Prop where
  code : p.code = q.flags.testBit 2
  writes : p.writes = q.flags.testBit 0
  zero : p.zero = q.zeroFill
  thread : p.thread = q.flags.testBit 10
  note : p.note = q.note

/-- A room of the claim is this section of the binners. -/
structure Styled (r : LayoutRoom) (s : OutputSection) (mine : List Piece) : Prop where
  code : s.flags.val.testBit 2 = true → r.code = true
  zero : r.zero = true → s.sh_type.val = 8
  thread : r.thread = s.flags.val.testBit 10
  note : s.sh_type.val = 7 → r.note = true
  /-- The binners' sections have none of the linker's own words before the inputs. -/
  head : r.head = 0
  change : ∀ p ∈ mine, r.change = if s.flags.val.testBit 0 then SystemLink.Stages.LayoutRooms.change {p.toLayoutPart with writes := true} else .never

/-- The inputs of a section agree on what the section cannot mix. -/
structure Agrees (all : List Row) (meant : Place → Part) : Prop where
  named : ∀ a ∈ all, ∀ b ∈ all, a.1.2.1 = b.1.2.1 → outputName a.2.name = outputName b.2.name
  /-- Bald refuses a section with thread-local data and other data. -/
  thread : ∀ a ∈ all, ∀ b ∈ all, a.1.2.1 = b.1.2.1 → (meant a.1).flags.testBit 10 = (meant b.1).flags.testBit 10
  /-- No input of type SHT_NOTE is called `.rodata`, for example. -/
  notes : ∀ a ∈ all, (meant a.1).note = true → Named.mixed (meant a.1).name = false

/-- **Each input is in a room of its kind.** -/
theorem toned {last : OutSecs} {all : List Row} (L : Laid gnu last (all.map (·.1))) {meant : Place → Part} {at_ : Nat → Nat}
    {rooms : Array LayoutRoom} (means : ∀ m ∈ all, Means m.1.1 (meant m.1)) (tells : ∀ m ∈ all, Tells m.2 (meant m.1)) (A : Agrees all meant)
    (home : ∀ m ∈ all, m.2.room = at_ m.1.2.1)
    (styled : ∀ (k : Nat) s, last.secs.val[k]? = some s → ∃ r, rooms[at_ k]? = some r ∧ Styled r s ((all.filter (·.1.2.1 == k)).map (·.2))) :
    ∀ p ∈ all.map (·.2), ∃ r, rooms[p.room]? = some r ∧ Toned (all.map (·.2)) p r := by
  intro p mp
  obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mp
  obtain ⟨-,s,at',-⟩ := L.inside _ (List.mem_map_of_mem mm)
  obtain ⟨r,is,S⟩ := styled _ s at'
  have T := tells m mm
  have mean : ∀ q ∈ all.map (·.1), q.2.1 = m.1.2.1 → Means q.1 (meant q) := fun q mq _ => by
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mq
    exact means x mx
  have mm' := List.mem_map_of_mem (f := Prod.fst) mm
  have asks {i : Nat} (on : spread.bv.getLsbD i = true) := asks L mean at' on
  refine ⟨r,by rw [home m mm]; exact is,fun c => ?_,fun z => ?_,?_,fun n => ?_,S.head,?_⟩
  · exact S.code ((asks (by decide)).mpr ⟨m.1,mm',rfl,by rw [← T.code]; exact c⟩)
  · rw [T.zero]
    exact (zeros L mean mm' at').1 (S.zero z)
  · rw [T.thread,S.thread,Bool.eq_iff_iff,asks (by decide)]
    exact ⟨fun t => ⟨m.1,mm',rfl,t⟩,fun ⟨q,mq,same,t⟩ => by
      obtain ⟨q,mq',rfl⟩ := List.mem_map.mp mq
      rw [A.thread m mm q mq' same.symm]; exact t⟩
  · -- The key of a section with a name of its own has its type.
    rw [T.note] at n
    apply S.note
    have own : statement m.1.1.called = false := by rw [statement_mixed (means m mm)]; exact A.notes m mm n
    have key_ := L.homes _ (List.mem_map_of_mem mm)
    unfold Lookup.keys at key_
    rw [List.getElem?_map,at'] at key_
    have key_ : OutputLookup.key true s.name (cls s.flags s.sh_type) = OutputLookup.key true m.1.1.called (cls m.1.1.look (typed m.1.1.called m.1.1.kind)) :=
      Option.some.inj key_
    unfold OutputLookup.key at key_
    obtain ⟨called,classes⟩ := Prod.mk.inj key_
    rw [called,own] at classes
    simp only [Bool.and_false,Bool.false_eq_true,ite_false,Option.some.injEq,cls,Class.mk.injEq,typed_plain own] at classes
    exact (decide_eq_decide.mp classes.2.1).mpr ((means m mm).note.mpr n)
  · have own := S.change m.2 (List.mem_map_of_mem (List.mem_filter.mpr ⟨mm,by simp⟩))
    by_cases w : s.flags.val.testBit 0 = true
    · obtain ⟨q,mq,same,yes⟩ := (asks (by decide)).mp w
      obtain ⟨q,mq',rfl⟩ := List.mem_map.mp mq
      rw [ite_eq_left w] at own
      refine .inr ⟨own,q.2,List.mem_map_of_mem mq',by rw [home q mq',home m mm,same],A.named q mq' m mm same,?_,?_⟩
      · rw [(tells q mq').thread,T.thread]; exact A.thread q mq' m mm same
      · rw [(tells q mq').writes]; exact yes
    · rw [ite_eq_right w] at own
      refine .inl ⟨own,?_⟩
      rw [T.writes]
      by_contra yes
      exact w ((asks (by decide)).mpr ⟨m.1,mm',rfl,by simpa using yes⟩)

/-- What Bald sorts constructors by, in the words of the claim. -/
structure Ranks (e : Piece → ConstructorOrder.Entry) (ps : List Piece) : Prop where
  rank : ∀ p ∈ ps, ConstructorOrder.rank (e p) = priority p.name
  small : ∀ p ∈ ps, ConstructorOrder.Small (e p)
  called : ∀ p ∈ ps, ∀ q ∈ ps, p.name = q.name → (e p).name = (e q).name
  /-- Files have their numbers in the order of the command. -/
  place : ∀ p ∈ ps, ∀ q ∈ ps, ordered p q = true → ConstructorOrder.earlier (e p).place (e q).place

/-- Bald's order of constructors is the one that the command asks for. -/
theorem sooner_of {e : Piece → ConstructorOrder.Entry} {ps : List Piece} (R : Ranks e ps) {p q : Piece} (mp : p ∈ ps) (mq : q ∈ ps)
    (h : ¬ConstructorOrder.Below (e q) (e p)) : sooner q p = false := by
  rw [Bool.eq_false_iff]
  intro yes
  apply h
  have rp := R.rank p mp
  have rq := R.rank q mq
  unfold sooner at yes
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
  unfold ConstructorOrder.Below
  rcases yes with lt|⟨⟨eq,why⟩,o⟩
  · exact .inl (by omega)
  refine .inr ⟨by omega,.inr ⟨?_,R.place q mq p mp o⟩⟩
  rcases why with same|top
  · exact .inr (R.called q mq p mp same)
  · left
    cases n : (e q).priority with
    | none => rfl
    | some n =>
      have := R.small q mq _ n
      unfold ConstructorOrder.rank at rq
      rw [n] at rq
      simp at rq
      omega

/-- So an array that Bald has sorted is in order. -/
theorem in_order {e : Piece → ConstructorOrder.Entry} {ps : List Piece} (R : Ranks e ps) (sorted : (ps.map e).Pairwise fun x y => ¬ConstructorOrder.Below y x) :
    ps.Pairwise fun p q => p.size ≠ 0 → q.size ≠ 0 → sooner q p = false := by
  rw [List.pairwise_map] at sorted
  exact sorted.imp_of_mem fun {p q} mp mq h _ _ => sooner_of R mp mq h

#print axioms toned
#print axioms in_order
end LayoutContents
