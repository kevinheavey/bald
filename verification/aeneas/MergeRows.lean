import MergeHashed
import MergeExact
import MergeExpand
import MergeSplit
import MergeLength

/-! What the tables of merged sections say together: two rows either do not
overlap or share a place and have equal bytes. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_bin_merge_core
variable {σ : Type} [Foreign σ]

/-- A shard keeps these bytes at this place. A key stands for some bytes. -/
def Rests {K : Type} (stands : K → Bytes → Prop) (kept : List (Owned K)) (align : Nat) (bytes : Bytes) (out : Nat) : Prop :=
  ∃ e ∈ kept, stands e.key bytes ∧ e.len = bytes.length ∧ e.out = out ∧ out % align = 0

/-- No key stands for two strings. For whole bytes this is trivial. For hashes
it is the assumption that this link has no collision. -/
def Distinct {K : Type} (stands : K → Bytes → Prop) : Prop := ∀ k a b, stands k a → stands k b → a = b

theorem Rests.apart {K : Type} {stands : K → Bytes → Prop} (distinct : Distinct stands) {kept : List (Owned K)} {top : Nat}
    (book : Book kept top) {al al' : Nat} {a b : Bytes} {x y : Nat} (p : Rests stands kept al a x) (q : Rests stands kept al' b y) :
    x + a.length ≤ y ∨ y + b.length ≤ x ∨ (x = y ∧ a = b) := by
  obtain ⟨e,me,ke,le,rfl,_⟩ := p
  obtain ⟨f,mf,kf,lf,rfl,_⟩ := q
  rcases book.apart e me f mf with rfl | h | h
  · exact .inr (.inr ⟨rfl,distinct _ _ _ ke kf⟩)
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))

theorem Rests.below {K : Type} {stands : K → Bytes → Prop} {kept : List (Owned K)} {top : Nat} (book : Book kept top) {al : Nat}
    {a : Bytes} {x : Nat} (p : Rests stands kept al a x) : x + a.length ≤ top := by
  obtain ⟨e,me,_,le,rfl,_⟩ := p
  have := book.below e me
  omega

theorem Rests.later {K : Type} {stands : K → Bytes → Prop} {kept after : List (Owned K)} (more : kept <:+ after) {al : Nat}
    {a : Bytes} {x : Nat} (p : Rests stands kept al a x) : Rests stands after al a x := by
  obtain ⟨e,me,rest⟩ := p
  exact ⟨e,more.subset me,rest⟩

/-- Two shards of one name lie one after the other. An empty one has no place. -/
structure Laid (tops bases : Nat → Nat) : Prop where
  order : ∀ s t, s < t → 0 < tops s → 0 < tops t → bases s + tops s ≤ bases t

/-- Rows of one name, whose shard starts at its base. -/
theorem rows_apart {K : Type} {stands : K → Bytes → Prop} (distinct : Distinct stands) {kept : Nat → List (Owned K)}
    {tops bases : Nat → Nat} (books : ∀ s, Book (kept s) (tops s)) (laid : Laid tops bases) {s t al al' : Nat} {a b : Bytes} {x y : Nat}
    (p : Rests stands (kept s) al a x) (q : Rests stands (kept t) al' b y) (some_ : 0 < a.length) (some' : 0 < b.length) :
    bases s + x + a.length ≤ bases t + y ∨ bases t + y + b.length ≤ bases s + x ∨ (bases s + x = bases t + y ∧ a = b) := by
  have := p.below (books s)
  have := q.below (books t)
  rcases Nat.lt_trichotomy s t with lt | rfl | gt
  · have := laid.order s t lt (by omega) (by omega)
    exact .inl (by omega)
  · rcases p.apart distinct (books s) q with h | h | ⟨h,eq⟩
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · exact .inr (.inr ⟨by omega,eq⟩)
  · have := laid.order t s gt (by omega) (by omega)
    exact .inr (.inl (by omega))

/-! ## What a key stands for -/

theorem bytes_distinct : Distinct (fun (k b : Bytes) => k = b) := fun k a b x y => x.symm.trans y

/-- These are the hashes and the length of the bytes, as a scan records them. -/
def HashOf (k : Hashes) (b : Bytes) : Prop := ∃ (s : Slice Std.U8) (h2 : Std.U64) (l : Std.U32), s.val = b ∧ l.val = b.length ∧
  merge_hash s = ok k.1 ∧ merge_hash2 s = ok h2 ∧ FragScan.identity h2 l = ok k.2

/-- Among these strings, equal hashes and lengths mean equal strings. -/
def NoCollision (used : Bytes → Prop) : Prop := ∀ k a b, used a → used b → HashOf k a → HashOf k b → a.length = b.length → a = b

/-! ## One section -/

/-- The records of a shard and their results. -/
structure Sliced {n : Std.Usize} (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) (words : List Nat) (s : Nat)
    (own : List FragScan) (out : List Nat) : Prop where
  records : ∀ (off : Std.U32) j, sec.offsets.val[s]? = some off → j < before g st s st.length → own[j]? = sec.frags.val[off.val + j]?
  results : ∀ (off : Std.U32) j, sec.offsets.val[s]? = some off → j < before g st s st.length → out[j]? = words[off.val + j]?
  length : before g st s st.length ≤ own.length

/-- Bald takes both between two offsets of the scan. -/
theorem sliced {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g) (words : List Nat)
    {f : FragStage} (mf : f ∈ st) {off next : Std.U32} (one : sec.offsets.val[g f]? = some off) (two : sec.offsets.val[g f + 1]? = some next)
    (inside : next.val ≤ sec.frags.val.length) :
    Sliced sec st g words (g f) ((sec.frags.val.drop off.val).take (next.val - off.val)) ((words.drop off.val).take (next.val - off.val)) := by
  obtain ⟨o,p,ho,hp,sum⟩ := good.ends f mf
  rw [one] at ho; rw [two] at hp; cases ho; cases hp
  refine ⟨fun o j ho lt => ?_,fun o j ho lt => ?_,by simp; omega⟩ <;>
  · rw [one] at ho
    cases ho
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]

theorem before_lt {g : FragStage → Nat} {st : List FragStage} {k : Nat} {f : FragStage} (at_ : st[k]? = some f) :
    before g st (g f) k < before g st (g f) st.length := by
  have := before_mono g st (g f) (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp at_).1)
  rw [before_step at_] at this
  simp at this
  omega

/-- The bytes of fragment k. -/
def fragment (data : Slice Std.U8) (st : List FragStage) (k : Nat) (f : FragStage) : Bytes :=
  (data.val.drop (startOf st k)).take f.len.val

/-- The table has an entry for each of these fragments, where its result says. -/
def Found {K : Type} (Place : Owned K → FragScan → Nat → Bool → Prop) (own : List FragScan) (words : List Nat) (kept : List (Owned K)) : Prop :=
  ∀ (k : Nat) (f : FragScan) (w : Nat), own[k]? = some f → words[k]? = some w → ∃ e ∈ kept, ∃ owned, Place e f w owned

/-- Each fragment of a section rests in its shard, at the place that its result names. -/
theorem exact_rests {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (filled : ∀ f ∈ st, 0 < f.len.val) (data : Slice Std.U8) (align : Nat) (words : List Nat) (after : Nat → List (Owned Bytes))
    (merged : ∀ f ∈ st, ∃ own out, Sliced sec st g words (g f) own out ∧
      Found (PlacedExact data sec.long align) own out (after (g f)))
    (k : Nat) (f : FragStage) (at_ : st[k]? = some f) (w : Nat) (off : Std.U32) (offset : sec.offsets.val[g f]? = some off)
    (word : words[off.val + before g st (g f) k]? = some w) :
    ∃ (out : Nat) (owned : Bool), w = out + (if owned then 2^32 else 0) ∧ out < 2^32 ∧ Rests (fun k b => k = b) (after (g f)) align (fragment data st k f) out := by
  obtain ⟨own,out,sliced,merged⟩ := merged f (List.mem_of_getElem? at_)
  obtain ⟨off',r,start,offset',here,made,begins⟩ := good.record k f at_
  rw [offset] at offset'
  cases offset'
  have lt := before_lt (g := g) at_
  have mine := (sliced.records off _ offset lt).trans here
  have theirs := (sliced.results off _ offset lt).trans word
  obtain ⟨e,me,owned,covers,length,even,small,eq⟩ := merged _ r w mine theirs
  have bytes : e.key = fragment data st k f := by
    obtain ⟨l,ran,_,eq⟩ := covers
    have : l = f.len := length_exact good filled at_ made begins l ran
    have start_ : r.in_off = start := by
      unfold FragScan.new at made
      obtain ⟨_,_,made⟩ := bound made
      have := (show _ = r by simpa using made)
      rw [← this]
    rw [eq,this,start_,begins]
    rfl
  exact ⟨e.out,owned,eq,small,e,me,bytes,by rw [length,bytes],rfl,even⟩

/-- The same for results that rest on hashes, of a scan that recorded them or not. -/
theorem hashed_rests {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (data : Slice Std.U8) {strings hash2 scanned : Bool} {u : Nat} (cut : Cut data.val strings u hash2 st data.val.length)
    (both : scanned = true → hash2 = true) (align : Nat) (words : List Nat) (after : Nat → List (Owned Hashes))
    (merged : ∀ f ∈ st, ∃ own out, Sliced sec st g words (g f) own out ∧
      Found (Placed scanned data sec.long align) own out (after (g f)))
    (k : Nat) (f : FragStage) (at_ : st[k]? = some f) (w : Nat) (off : Std.U32) (offset : sec.offsets.val[g f]? = some off)
    (word : words[off.val + before g st (g f) k]? = some w) :
    ∃ (out : Nat) (owned : Bool), w = out + (if owned then 2^31 else 0) ∧ out < 2^31 ∧
      Rests HashOf (after (g f)) align (fragment data st k f) out := by
  have filled : ∀ f ∈ st, 0 < f.len.val := by
    intro f mf
    obtain ⟨j,aj⟩ := List.mem_iff_getElem?.mp mf
    exact (cut.pieces j f aj).1.some_
  obtain ⟨own,out,sliced,merged⟩ := merged f (List.mem_of_getElem? at_)
  obtain ⟨off',r,start,offset',here,made,begins⟩ := good.record k f at_
  rw [offset] at offset'
  cases offset'
  have lt := before_lt (g := g) at_
  have mine := (sliced.records off _ offset lt).trans here
  have theirs := (sliced.results off _ offset lt).trans word
  obtain ⟨e,me,owned,bytes,covers,length,key,names,even,small,eq⟩ := merged _ r w mine theirs
  obtain ⟨piece,s,sb,first,second⟩ := cut.pieces k f at_
  have same : bytes = fragment data st k f ∧ r.h = f.h ∧ FragScan.identity f.h2 f.len = ok r.id := by
    obtain ⟨l,ran,_,eq⟩ := covers
    have : l = f.len := length_exact good filled at_ made begins l ran
    unfold FragScan.new at made
    obtain ⟨id,named,made⟩ := bound made
    have made := (show _ = r by simpa using made)
    subst made
    refine ⟨?_,rfl,named⟩
    rw [eq,this]
    dsimp only
    rw [begins]
    rfl
  obtain ⟨rfl,hash,named⟩ := same
  have long : (fragment data st k f).length = f.len.val := by
    have := piece.inside
    simp [fragment]
    omega
  refine ⟨e.out,owned,eq,small,e,me,?_,length,rfl,even⟩
  unfold Names at names
  cases scanned with
  | true =>
    have : hash2 = true := both rfl
    subst this
    simp only [ite_true] at names second
    exact ⟨s,f.h2,f.len,sb,long.symm,by rw [key,hash]; exact first,second,by rw [names]; exact named⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at names
    obtain ⟨s',h,l,sb',ll,two,named'⟩ := names
    have : s' = s := Slice.ext _ _ (sb'.trans sb.symm)
    subst this
    exact ⟨s',h,l,sb,ll,by rw [key,hash]; exact first,two,named'⟩

#print axioms sliced
#print axioms rows_apart
#print axioms hashed_rests
#print axioms exact_rests
end bald_layout_bin_merge_dedup
