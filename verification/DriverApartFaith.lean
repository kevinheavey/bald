import DriverLoadPairExamples
import DriverCopyGaps
import DriverPlacedApart
import DriverExtentLayout
import DriverWritersHeaders
import DriverRouteReadyControls

/-! Split the GNU PC32 replay into content, directory and front-header jobs.
The route reads the two objects. Placement, the resolved field and serialized
metadata are model fixtures, not observations of the Rust workers. -/
namespace LinkReference.Equivalence.DriverApartFaith
open SystemLink.Stages LinkRoutes DriverWriters
open DriverPositiveExample.PC (files first case lead tail file)
open DriverPositiveExample.PC.LoadPair (result laid)
open DriverRouteReady.Controls (types model)
open DriverRouteEvidence.Witness (args)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 100000000

theorem geometry : DriverPlacedApart.Geometry result :=
  DriverPlacedApart.Geometry.ofChecks (extras := []) (by decide_cbv) (by decide_cbv)
    (by decide_cbv) (by decide_cbv) (by decide_cbv)

theorem memory : case.apart = true := by
  apply DriverPlacedApart.apart (kept := DriverLoadPair.keepAll) _ geometry
  refine ⟨laid.contents.trans laid.parts,fun _ _ m _ _ => ?_⟩
  simpa using laid.present.mp m

/-- Fill the executable span with NOPs, copy both initialized contributions of each object, then patch the
caller. Repeated stores within the input job are intentional. -/
noncomputable def copies : Pieces :=
  [(4096,⟨Array.replicate 9 144⟩),(4096,first.extract 64 72),(4104,LinkShared.second.extract 496 497),
   (8192,first.extract 72 73),(8193,LinkShared.second.extract 497 498),
   (4099,DriverCopyGaps.payload first 67 1)]

theorem copies_eq : copies = [(4096,⟨Array.replicate 9 144⟩),(4096,⟨#[72,141,5,0,0,0,0,195]⟩),(4104,⟨#[195]⟩),
      (8192,⟨#[5]⟩),(8193,⟨#[6]⟩),(4099,⟨#[1,0,0,0]⟩)] := by kernel_rfl

/-- The stripped directory follows fileEnd directly. An additional unloaded
payload shifts the directory but leaves every LOAD unchanged. -/
noncomputable def layout (u : ByteArray) : Plan :=
  ⟨result.rooms,result.image,fun _ _ => .inputs,8194 + u.size,8544 + u.size⟩

noncomputable def content (u : ByteArray) : Content :=
  ⟨stores copies ++ stores [(8194,u)],[]⟩

noncomputable def directory (u : ByteArray) := stores [((layout u).base,tail)]
noncomputable def front := stores [(0,lead)]

/-- On this pair every filed room is initialized and has the same
address bias. Check those facts separately before transporting separation.
A virtual-address check alone would allow aliases in the output file. -/
private theorem fileIntervals : result.image.files result.rooms = true := by
  let spans := result.image.solid result.rooms
  have coords : ∀ v ∈ spans, result.image.filed v.1 v.2 = some (v.2.offset,v.2.size) ∧
      v.2.addr = 0x400000 + v.2.offset ∧ 64 + result.image.table.2 ≤ v.2.offset := by
    unfold spans
    decide_cbv
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide_cbv,LayoutImage.pairs_apart ?_⟩
  rw [List.pairwise_cons,List.pairwise_cons]
  refine ⟨?_,?_,?_⟩
  · intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl (Nat.le_refl _)
    obtain ⟨v,mv,e⟩ := List.mem_filterMap.mp m
    cases Option.some.inj ((coords v mv).1.symm.trans e)
    exact .inl (Nat.le_trans (Nat.le_add_right _ _) (coords v mv).2.2)
  · intro y m
    obtain ⟨v,mv,e⟩ := List.mem_filterMap.mp m
    cases Option.some.inj ((coords v mv).1.symm.trans e)
    exact .inl (coords v mv).2.2
  · rw [List.pairwise_filterMap]
    apply (List.pairwise_map.mp (LayoutImage.apart_pairs geometry.rooms)).imp_of_mem
    intro v w mv mw sep a ha b hb
    cases Option.some.inj ((coords v mv).1.symm.trans ha)
    cases Option.some.inj ((coords w mw).1.symm.trans hb)
    have left := (coords v mv).2.1
    have right := (coords w mw).2.1
    simp only at sep ⊢
    omega

private theorem checked (u) : (layout u).Checked := by
  have h : DriverExtent.Checked result.image result.rooms :=
    ⟨by decide_cbv,by decide_cbv,by decide_cbv⟩
  refine ⟨fileIntervals,
    fun _ _ => h.fits,h.front,?_,?_⟩
  · change 8194 ≤ 8194 + u.size
    omega
  · change 8194 + u.size ≤ 8544 + u.size
    omega

/-- The NOP fill spans two adjacent rooms, so check ownership byte by byte. -/
private theorem loaded (u) {x} (m : x ∈ stores copies) : (layout u).Room .inputs x.1 := by
  have hit : (stores copies).all (fun b => (result.image.solid result.rooms).any fun (r,a) =>
      !r.zero && a.offset ≤ b.1 && b.1 < a.offset + a.size) = true := by
    rw [copies_eq]
    decide_cbv
  obtain ⟨⟨r,a⟩,mem,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp hit x m)
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  exact ⟨r,a,mem,ok.1.1,rfl,ok.1.2,ok.2⟩

theorem facts (u) :
    (layout u).Facts (groups (content u) [] [] (directory u) front) := by
  have ok := checked u
  have sorted := ok.sorted
  have inputs : ∀ x ∈ (content u).inputs, (layout u).input x.1 ∧ x.1 < (layout u).size := by
    intro x m
    rcases List.mem_append.mp m with m | m
    · have room := loaded u m
      have := Plan.bounds ok room
      exact ⟨.inl room,by omega⟩
    · have span : Plan.Inside (layout u).image.finish (layout u).base [(8194,u)] := by
        intro q h
        cases List.mem_singleton.mp h
        exact ⟨Nat.le_refl _,Nat.le_refl _⟩
      have b := span.bounds m
      exact ⟨.inr b,by omega⟩
  have tables : Plan.Inside (layout u).base (layout u).size [((layout u).base,tail)] := by
    intro q h
    cases List.mem_singleton.mp h
    refine ⟨Nat.le_refl _,?_⟩
    change 8194 + u.size + 350 ≤ 8544 + u.size
    omega
  have headers : Plan.Inside 0 (layout u).front [(0,lead)] := by
    intro q h
    cases List.mem_singleton.mp h
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine ⟨ok,?_,preserves_of_mem (fun x m => (inputs x m).1),
    (fun _ _ _ => rfl),(fun _ _ _ => rfl),?_,(by intro x m; cases m),
    fun _ m => (tables.bounds m).1,fun _ m => (headers.bounds m).2⟩
  · intro g x m
    cases g with
    | inputs => exact (inputs x m).2
    | tables => exact (tables.bounds m).2
    | headers => have := headers.bounds m; omega
    | _ => cases m
  · apply preserves_of_mem
    intro x m
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_append.mp m with m | m
      · cases m
      · exact .inr (.inr (Nat.le_trans sorted.2.1 (tables.bounds m).1))
    · exact .inl (headers.bounds m).2

noncomputable def calls : Calls types.types :=
  {model 1 with
    extent := fun _ _ _ _ _ => some file.size
    contents := fun _ _ _ _ _ => some (content .empty)
    tables := fun _ _ _ _ _ => some (directory .empty)
    headers := fun _ _ _ _ _ => some front}

theorem faithful : Faithful calls files args where
  overlap := by intro x xs raw us d s e b _ _ _ _ _ _ h; cases h
  apart := by
    apply DriverWriters.apart
    intro p o a one two three four five _ _ _ h1 h2 h3 h4 h5
    cases h1; cases h2; cases h3; cases h4; cases h5
    exact ⟨_,facts .empty⟩

#print axioms memory
#print axioms facts
#print axioms faithful
end
end LinkReference.Equivalence.DriverApartFaith
