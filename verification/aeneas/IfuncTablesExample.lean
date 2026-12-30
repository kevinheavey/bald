import SharesWitness
import SlotUnionWitness
import LldStubs
import IfuncWords
import IfuncProjection
/-! The IFUNC of `OriginWitness` again: its file calls it `f`, and `g` is a global alias. Here both names have a slot of their own first. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases AllPaths
namespace IfuncTablesExample
open MapLooks IfuncOrigins IfuncOrigins.Example IfuncSlots IfuncSlots.Example
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable IpltSlotId)
open bald_input_types (InputSymbolId)

def table : IpltTable := ⟨⟨[(f,0#u32),(g,1#u32)]⟩,.from [f,g] (by simp; scalar_tac),⟨[]⟩,⟨[]⟩⟩

theorem slots : look table.slots f = some 0#u32 ∧ look table.slots g = some 1#u32 := by constructor <;> simp [look,table,f,g]

theorem stubs_ : Stubs Eq table := by
  constructor
  · intro i k e
    match i with
    | 0 => simp [table] at e; subst e; exact ⟨0#u32,slots.1,rfl⟩
    | 1 => simp [table] at e; subst e; exact ⟨1#u32,slots.2,rfl⟩
    | i+2 => simp [table] at e
  · intro k s e
    simp only [look,table,List.find?_cons] at e
    by_cases a : k = f
    · subst a; simp at e; subst e; exact ⟨f,by simp [table],rfl⟩
    · by_cases b : k = g
      · subst b; simp [a] at e; subst e; exact ⟨g,by simp [table],rfl⟩
      · simp [a,b] at e

/-- Only `f` keeps the mark that its stub is its address. -/
theorem kept : ∃ u, retain_direct table ⟨[f]⟩ = ok u ∧ u.canonical.keys = [f] := by
  obtain ⟨u,run,is,_⟩ := retained table ⟨[f]⟩ rfl
  exact ⟨u,run,is⟩

def symbols_ : Slice InputSymbolId := .from [⟨0#u32,0#u32⟩] (by simp; scalar_tac)

/-- The word of the symbol belongs to both names, since they have one place. -/
theorem words_shared : Every (exported.mark_words files led symbols_ table) fun u => f ∈ u.resolver_words.keys ∧ g ∈ u.resolver_words.keys := by
  refine (words_exact files led led_right symbols_ table).imp fun u h => ?_
  have here : Located files led symbols_.val (0#u32,some 1#u32,0#u64) := ⟨⟨0#u32,0#u32⟩,by simp [symbols_],place_f⟩
  exact ⟨(h.2 f).mpr (.inr ⟨by rw [slots.1]; simp,_,here,place_f⟩),(h.2 g).mpr (.inr ⟨by rw [slots.2]; simp,_,here,place_g⟩)⟩

/-- In LLD mode the two names get one slot, that of the place in the sorted list. -/
def places : Slice (Place × IpltSlotId) := .from [((0#u32,some 1#u32,0#u64),0#u32)] (by simp; scalar_tac)

theorem found_ : slot_at places (0#u32,some 1#u32,0#u64) = ok (some 0#u32) := by
  unfold slot_at core.slice.Slice.binary_search_by_key core.slice.Slice.binary_search_by core.slice.Slice.binary_search_by.search
  have same_ : core.tuple.OrdTriple.cmp bald_input_types.FileId.Insts.CoreCmpOrd (core.option.Option.Insts.CoreCmpOrd bald_input_types.SectionId.Insts.CoreCmpOrd) core.cmp.OrdU64
      (0#u32,some 1#u32,0#u64) (0#u32,some 1#u32,0#u64) = ok .eq := by
    simp [core.tuple.OrdTriple.cmp,core.tuple.OrdPair.cmp,bald_input_types.FileId.Insts.CoreCmpOrd.cmp,core.option.Option.Insts.CoreCmpOrd.cmp,
      bald_input_types.SectionId.Insts.CoreCmpOrd.cmp]
  simp [places,slot_at.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairTupleFileIdOptionSectionIdU64IpltSlotIdTupleFileIdOptionSectionIdU64.call_mut,same_,
    core.option.Option.map,slot_at.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeIpltSlotId.call_once,Slice.index_usize]

theorem joined_lld : Every (lld.share_places files led table places) fun q => look q.2.slots f = look q.2.slots g :=
  one_slot_lld files led led_right places table stubs_ (by simp [places]; rfl) (by simp [places]; rfl) slots.1 slots.2 (i := f) (j := g) (by simp [table]) (by simp [table]) place_f place_g (by simp) (by simp) found_

/-- A number for each name, and back. -/
def encode : GotTarget → Nat
  | .Local a s => 2*(a.val*2^32+s.val)
  | .Global n => 2*n.val+1
def decode (n : Nat) : GotTarget := if n % 2 = 1 then .Global ⟨BitVec.ofNat 32 (n/2)⟩ else .Local ⟨BitVec.ofNat 32 (n/2/2^32)⟩ ⟨BitVec.ofNat 32 (n/2)⟩

theorem round (k : GotTarget) : decode (encode k) = k := by
  cases k with
  | Local a s =>
    have : a.val < 2^32 := a.hBounds
    have : s.val < 2^32 := s.hBounds
    unfold decode
    split
    · rename_i odd; simp only [encode] at odd; omega
    · congr 1 <;> refine UScalar.eq_of_val_eq ?_ <;> refine (BitVec.toNat_ofNat _ _).trans ?_ <;> simp only [encode,UScalarTy.numBits] <;> omega
  | Global n =>
    have : n.val < 2^32 := n.hBounds
    unfold decode
    split
    · congr 1; refine UScalar.eq_of_val_eq ?_; refine (BitVec.toNat_ofNat _ _).trans ?_; simp only [encode,UScalarTy.numBits]; omega
    · rename_i odd; simp only [encode] at odd; omega

/-- The names again, with a note that `g` is a name that a script gives. -/
def scripted : bald_resolve_types.Resolution (σ := World) := {names with defsym_aliases := .from [0#u32] (by simp; scalar_tac)}

/-- After Bald has joined the names of one origin, each slot belongs to the place of its name. -/
theorem places_right : Every (lld.unify scripted led table) fun u =>
    let loc := fun k => (source led k).bind fun s : InputSymbolId => some ((s.file.val,some 1,0) : IfuncCanonical.Place)
    IfuncCanonical.Valid (loc ∘ decode) ((u.keys.val.map encode).map (loc ∘ decode)) (rows decode (fun _ => 0) u) :=
  ranked_valid scripted led decode encode (fun _ => 0) (fun s => some (s.file.val,some 1,0)) round table stubs_ (by simp [table]) (.inl (by simp [scripted])) (by simp [table])

#print axioms places_right
#print axioms kept
#print axioms words_shared
#print axioms joined_lld
end IfuncTablesExample
