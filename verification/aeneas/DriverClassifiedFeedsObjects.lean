import DriverClassifiedFeedsOrder

/-! The serial indices in the six deliveries also select the same
borrowed raw headers in the layout object. No placement offsets or
output ids are used by the classifier. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcDispatch DriverPcHosts bald_layout_bin_order
open DriverPcHosts.Geometry (header raw)
open DriverPcItems (expected observe rowAt nameAt idOf)
namespace DriverClassifiedFeeds
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def slots (f : Nat) (es : List SerialRows.Step) : List Delivery :=
  es.filterMap fun e => e.2.map fun v => (f,e.1.val,v.1)

theorem sourceOrder (links : Nat → Nat → Bool) :
    deliveries row links = slots 0 left ++ slots 1 right ∧
    PC.program.atoms.toList.map DriverPcHosts.source =
      (deliveries row links).map fun (f,j,x) =>
        (f,j,OutputNames.bytes x.called,x.flags.val,x.kind.val,x.entsize.val,x.align.val,x.room.val) := by
  rw [order,feed]
  constructor <;> kernel_rfl

def matchesAt (f : Nat) (es : List SerialRows.Step) :=
  ∀ e ∈ es, AtRow f e.1.val = e.2.map Prod.fst

theorem matchesBoth : matchesAt 0 left ∧ matchesAt 1 right := by
  simp only [matchesAt,left,right,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  repeat' apply And.intro
  all_goals kernel_rfl

section
variable {σ : Type} [Foreign σ]
variable {obj : bald_input_types.ObjectFile (σ := σ)} {b : ByteArray}

/-- All section numbers, including null and RELA. -/
theorem rawAt (read : Reads obj b) {f j : Nat} (lt : j < (project obj).count)
    (side : (f = 0 ∧ b = PC.first) ∨ (f = 1 ∧ b = LinkShared.second)) :
    obj.sections.val[j]? = some (header b j) ∧
    row f j = decode (observe (rowAt b f j)) ∧ row f j = required f j := by
  change j < obj.sections.val.length at lt
  rw [read.1,raw,List.length_map,List.length_range] at lt
  refine ⟨?_,?_⟩
  · rw [read.1,raw,List.getElem?_map,List.getElem?_range lt]
    rfl
  · rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨atHeader _ _ _ lt,feeds.1 _ (counts.1 ▸ lt)⟩
    · exact ⟨atHeader _ _ _ lt,feeds.2 _ (counts.2.1 ▸ lt)⟩

theorem aligned (read : Reads obj b) (plain : obj.decompressed = none)
    {f n : Std.Usize} {es : List SerialRows.Step} {x : StoreInput.Item} {i o}
    (side : (b = PC.first ∧ f.val = 0 ∧ es = left) ∨
      (b = LinkShared.second ∧ f.val = 1 ∧ es = right))
    (mem : (n,some (x,i,o)) ∈ es) :
    obj.sections.val[n.val]? = some (header b n.val) ∧
    Geometry.Reads b n x ∧ nameAt b n.val = OutputNames.bytes x.called ∧
    observe (rowAt b f.val n.val) = .send (expected n x) ∧
    row f.val n.val = .place n.val x false false false ∧
    obj.section_geometry n = ok (x.room,x.align) ∧
    bald_input_types.InputSectionId.from_usize_unchecked f n = ok (idOf f.val n) ∧
    (idOf f.val n).file.val = f.val ∧ (idOf f.val n).section.val = n.val := by
  have h : Geometry.ReadsAll b es ∧ DriverPcItems.Fits b f.val es ∧ matchesAt f.val es ∧
      ((f.val = 0 ∧ b = PC.first) ∨ (f.val = 1 ∧ b = LinkShared.second)) := by
    rcases side with ⟨rfl,hf,rfl⟩|⟨rfl,hf,rfl⟩ <;> rw [hf]
    · exact ⟨Geometry.headers.1,DriverPcItems.fits.1,matchesBoth.1,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨Geometry.headers.2,DriverPcItems.fits.2,matchesBoth.2,.inr ⟨rfl,rfl⟩⟩
  have hd : Geometry.Reads b n x := h.1 _ mem
  have fits := h.2.1 _ mem
  simp only [Option.map_some,Option.getD_some] at fits
  obtain ⟨sent,_,spelling,_,file,sec,_⟩ := fits
  have pos : n.val < (project obj).count := by
    change n.val < obj.sections.val.length
    rw [read.1,raw,List.length_map,List.length_range]
    exact hd.1
  obtain ⟨rawEq,_,exitEq⟩ := rawAt read pos h.2.2.2
  have inp : AtRow f.val n.val = some x := h.2.2.1 _ mem
  rw [required,inp] at exitEq
  rw [DriverPcItems.indexed b f.val n.val hd.1] at sent
  exact ⟨rawEq,hd,spelling,Option.some.inj sent,exitEq,(Geometry.geometry hd obj read.1 plain).1,
    DriverPcItems.bindId f n file sec,file,sec⟩

private theorem fromSlot {f g j : Nat} {x : StoreInput.Item} {es : List SerialRows.Step}
    (mem : (f,j,x) ∈ slots g es) :
    f = g ∧ ∃ n : Std.Usize, n.val = j ∧ ∃ i o, (n,some (x,i,o)) ∈ es := by
  obtain ⟨⟨n,v⟩,h,e⟩ := List.mem_filterMap.mp mem
  rcases v with _|⟨y,i,o⟩
  · cases e
  · change some (g,n.val,y) = some (f,j,x) at e
    obtain ⟨rfl,rfl,rfl⟩ := (show g = f ∧ n.val = j ∧ y = x by simpa using e)
    exact ⟨rfl,n,rfl,i,o,h⟩

/-- Recover the typed operands from membership in the actual walk,
including which of the two borrowed objects supplied the header. -/
theorem delivered {a c : bald_input_types.ObjectFile (σ := σ)}
    (ha : Reads a PC.first) (hc : Reads c LinkShared.second)
    (pa : a.decompressed = none) (pc : c.decompressed = none)
    {links : Nat → Nat → Bool} {g j : Nat} {x : StoreInput.Item}
    (mem : (g,j,x) ∈ deliveries row links) :
    ∃ (f n : Std.Usize) (bytes : ByteArray) (file : bald_input_types.ObjectFile (σ := σ)),
      f.val = g ∧ n.val = j ∧
      ((g = 0 ∧ bytes = PC.first ∧ file = a) ∨ (g = 1 ∧ bytes = LinkShared.second ∧ file = c)) ∧
      file.sections.val[j]? = some (header bytes j) ∧ Geometry.Reads bytes n x ∧
      nameAt bytes j = OutputNames.bytes x.called ∧
      observe (rowAt bytes g j) = .send (expected n x) ∧ row g j = .place j x false false false ∧
      file.section_geometry n = ok (x.room,x.align) ∧
      bald_input_types.InputSectionId.from_usize_unchecked f n = ok (idOf g n) ∧
      (idOf g n).file.val = g ∧ (idOf g n).section.val = j := by
  rw [(sourceOrder links).1,List.mem_append] at mem
  rcases mem with l|r
  · obtain ⟨rfl,n,rfl,i,o,h⟩ := fromSlot l
    exact ⟨0#usize,n,PC.first,a,rfl,rfl,.inl ⟨rfl,rfl,rfl⟩,
      aligned (f := 0#usize) ha pa (.inl ⟨rfl,rfl,rfl⟩) h⟩
  · obtain ⟨rfl,n,rfl,i,o,h⟩ := fromSlot r
    exact ⟨1#usize,n,LinkShared.second,c,rfl,rfl,.inr ⟨rfl,rfl,rfl⟩,
      aligned (f := 1#usize) hc pc (.inr ⟨rfl,rfl,rfl⟩) h⟩

#print axioms delivered
end
#print axioms sourceOrder
#print axioms matchesBoth
#print axioms rawAt
#print axioms aligned
end DriverClassifiedFeeds
