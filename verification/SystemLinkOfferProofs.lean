import SystemLinkResolve
import CoreLinkLoop

/-! What an object or a library offers to a link and asks of it, symbol by symbol. -/
namespace SystemLink
open Std
open CoreLink (Offer Demand)

/-- What the symbol of an object contributes to the contest for its names. -/
def InputSymbol.claim (s : InputSymbol) : Claim :=
  if s.location == .common then .common s.size s.value (s.visibility != 0) else .regular (s.binding == 2)

/-- An object offers each global definition in a section that stays, under
every name that it answers to. -/
def ObjectFile.Offers (file : ObjectFile) (lost : HashSet Nat) (i : Nat) (o : Offer Claim) : Prop :=
  let s := file.symbols[i]!
  s.binding ≠ 0 ∧ s.location ≠ .undefined ∧ file.loses lost s = false ∧ o.name ∈ definedNames s.name ∧ o.symbol = i ∧ o.claim = s.claim

/-- It asks for each undefined name, and needs it unless the reference is weak. -/
def ObjectFile.Asks (file : ObjectFile) (i : Nat) (d : Demand) : Prop :=
  let s := file.symbols[i]!
  s.binding ≠ 0 ∧ s.location = .undefined ∧ d = ⟨referenceName s.name,i,s.binding != 2,s.binding != 2⟩

/-- A library offers each definition under its name, unless only a reference
with the version can use it or the layout gives the name, and under its name
with the version. -/
def SharedFile.Offers (supplied : Outlook) (lib : SharedFile) (i : Nat) (o : Offer Claim) : Prop :=
  let s := lib.symbols[i]!
  s.defined = true ∧ o.symbol = i ∧ o.claim = .shared (s.meets supplied.lld) ∧
    ((s.hidden = false ∧ s.name ∉ supplied.supplied ∧ o.name = s.name) ∨ ∃ v, s.version = some v ∧ o.name = s.name ++ "@" ++ v)

/-- It asks for its undefined names, each at its version if it has one, but the link does without them. -/
def SharedFile.Asks (lib : SharedFile) (i : Nat) (d : Demand) : Prop :=
  let s := lib.symbols[i]!
  s.defined = false ∧ s.binding ≠ 2 ∧ d = ⟨s.wanted,i,true,false⟩

theorem ObjectFile.summary_exact (file : ObjectFile) (lost : HashSet Nat) :
    (∀ o, o ∈ (file.summary lost).offers ↔ ∃ i ∈ List.range' 1 (file.symbols.size-1), file.Offers lost i o) ∧
    ∀ d, d ∈ (file.summary lost).demands ↔ ∃ i ∈ List.range' 1 (file.symbols.size-1), file.Asks i d := by
  unfold ObjectFile.summary
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Id.run_pure,Nat.add_sub_cancel,Nat.div_one]
  apply CoreLink.loop_run (P := fun is (r : Array (Offer Claim) × Array Demand) =>
    (∀ o, o ∈ r.1 ↔ ∃ i ∈ is, file.Offers lost i o) ∧ ∀ d, d ∈ r.2 ↔ ∃ i ∈ is, file.Asks i d)
  · exact ⟨by simp,by simp⟩
  intro before i after r _ h
  by_cases h0 : file.symbols[i]!.binding = 0
  · refine ⟨r,by simp [h0],fun o => ?_,fun d => ?_⟩
    · simp only [h.1]; simp only [List.mem_append,List.mem_singleton]; grind [ObjectFile.Offers,ObjectFile.Asks]
    · simp only [h.2]; simp only [List.mem_append,List.mem_singleton]; grind [ObjectFile.Offers,ObjectFile.Asks]
  by_cases h1 : file.symbols[i]!.location = .undefined
  · refine ⟨(r.1,r.2.push ⟨referenceName file.symbols[i]!.name,i,file.symbols[i]!.binding != 2,file.symbols[i]!.binding != 2⟩),
      by simp [h0,h1],fun o => ?_,fun d => ?_⟩
    · simp only [h.1,List.mem_append,List.mem_singleton]; grind [ObjectFile.Offers,ObjectFile.Asks]
    · simp only [Array.mem_push,h.2,List.mem_append,List.mem_singleton]; grind [ObjectFile.Offers,ObjectFile.Asks]
  by_cases h2 : file.loses lost file.symbols[i]! = false
  · refine ⟨(r.1 ++ ((definedNames file.symbols[i]!.name).map fun n => Offer.mk n i file.symbols[i]!.claim).toArray,r.2),
      by simp [h0,h1,h2,InputSymbol.claim],fun o => ?_,fun d => ?_⟩
    · simp only [Array.mem_append,h.1,List.mem_append,List.mem_singleton,List.mem_toArray,List.mem_map]
      constructor
      · rintro (⟨j,hj,p⟩ | ⟨n,hn,rfl⟩)
        · exact ⟨j,.inl hj,p⟩
        · exact ⟨i,.inr rfl,h0,h1,h2,hn,rfl,rfl⟩
      · rintro ⟨j,hj | rfl,p⟩
        · exact .inl ⟨j,hj,p⟩
        · obtain ⟨_,_,_,n,a,b⟩ := p
          exact .inr ⟨o.name,n,by cases o; simp_all⟩
    · simp only [h.2,List.mem_append,List.mem_singleton]; grind [ObjectFile.Offers,ObjectFile.Asks]
  · refine ⟨r,by simp [h0,h1,h2],fun o => ?_,fun d => ?_⟩
    · simp only [h.1,List.mem_append,List.mem_singleton]; grind [ObjectFile.Offers,ObjectFile.Asks]
    · simp only [h.2,List.mem_append,List.mem_singleton]; grind [ObjectFile.Offers,ObjectFile.Asks]

theorem SharedFile.summary_exact (supplied : Outlook) (lib : SharedFile) :
    (∀ o, o ∈ (lib.summary supplied).offers ↔ ∃ i ∈ List.range' 0 lib.symbols.size, lib.Offers supplied i o) ∧
    ∀ d, d ∈ (lib.summary supplied).demands ↔ ∃ i ∈ List.range' 0 lib.symbols.size, lib.Asks i d := by
  unfold SharedFile.summary
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Id.run_pure,Nat.add_sub_cancel,Nat.div_one,Nat.sub_zero]
  apply CoreLink.loop_run (P := fun is (r : Array (Offer Claim) × Array Demand) =>
    (∀ o, o ∈ r.1 ↔ ∃ i ∈ is, lib.Offers supplied i o) ∧ ∀ d, d ∈ r.2 ↔ ∃ i ∈ is, lib.Asks i d)
  · exact ⟨by simp,by simp⟩
  intro before i after r _ h
  by_cases h0 : lib.symbols[i]!.defined = false
  · by_cases h1 : lib.symbols[i]!.binding = 2
    · refine ⟨r,by simp [h0,h1],fun o => ?_,fun d => ?_⟩
      · simp only [h.1,List.mem_append,List.mem_singleton]; grind [SharedFile.Offers,SharedFile.Asks]
      · simp only [h.2,List.mem_append,List.mem_singleton]; grind [SharedFile.Offers,SharedFile.Asks]
    · refine ⟨(r.1,r.2.push ⟨lib.symbols[i]!.wanted,i,true,false⟩),by simp [h0,h1],fun o => ?_,fun d => ?_⟩
      · simp only [h.1,List.mem_append,List.mem_singleton]; grind [SharedFile.Offers,SharedFile.Asks]
      · simp only [Array.mem_push,h.2,List.mem_append,List.mem_singleton]; grind [SharedFile.Offers,SharedFile.Asks]
  have h0 : lib.symbols[i]!.defined = true := by simpa using h0
  let claim := Claim.shared (lib.symbols[i]!.meets supplied.lld)
  let bare := if lib.symbols[i]!.hidden = false ∧ lib.symbols[i]!.name ∉ supplied.supplied then #[Offer.mk lib.symbols[i]!.name i claim] else #[]
  let exact_ := (lib.symbols[i]!.version.map fun v => Offer.mk (lib.symbols[i]!.name ++ "@" ++ v) i claim).toArray
  refine ⟨(r.1++bare++exact_,r.2),?_,fun o => ?_,fun d => ?_⟩
  · by_cases h1 : lib.symbols[i]!.hidden = false ∧ lib.symbols[i]!.name ∉ supplied.supplied <;>
      cases h2 : lib.symbols[i]!.version <;> simp [h0,h1,h2,bare,exact_,claim]
  · have one : o ∈ bare ↔ lib.symbols[i]!.hidden = false ∧ lib.symbols[i]!.name ∉ supplied.supplied ∧ o = ⟨lib.symbols[i]!.name,i,claim⟩ := by
      unfold bare; split <;> simp_all
    have two : o ∈ exact_ ↔ ∃ v, lib.symbols[i]!.version = some v ∧ o = ⟨lib.symbols[i]!.name ++ "@" ++ v,i,claim⟩ := by
      unfold exact_; cases lib.symbols[i]!.version <;> simp
    simp only [Array.mem_append,h.1,one,two,List.mem_append,List.mem_singleton]
    cases o
    simp only [Offer.mk.injEq,SharedFile.Offers]
    grind
  · simp only [h.2,List.mem_append,List.mem_singleton]; grind [SharedFile.Offers,SharedFile.Asks]

/-- The default version `n@@v` answers to the plain name and to `n@v`. A
reference to either spelling of the version asks for `n@v`. -/
theorem default_names {name n v : String} (parts : name.splitOn "@" = [n,"",v]) :
    definedNames name = [n,n ++ "@" ++ v] ∧ referenceName name = n ++ "@" ++ v := by
  simp [definedNames,referenceName,splitVersion,parts]

theorem letters_injective {s t : String} (h : letters s = letters t) : s = t := by
  have back : ∀ s : String, String.ofList ((letters s).map Char.ofNat) = s := fun s => by
    unfold letters
    rw [List.map_map]
    conv => rhs; rw [← String.ofList_toList (s := s)]
    congr 1
    conv => rhs; rw [← List.map_id s.toList]
    exact List.map_congr_left fun c _ => Char.ofNat_toNat c
  rw [← back s,← back t,h]

end SystemLink
