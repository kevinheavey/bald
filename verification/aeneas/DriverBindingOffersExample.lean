import DriverBindingOffersRows
import SystemExampleReadSecond

/-! The ELF64 object b.o contains one global f. Use it as the entry
point so the definitions test has to inspect the home. -/
namespace DriverBindingOffers.Example
open LinkObjects SystemLink SystemLink.Meaning SystemLink.Stages Relr.Elf.Objects
open LinkShared (second)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 10000000

def options : LinkOptions :=
  {flavor := some .gnu,archiveMode := .gnu,start := ⟨[102],by decide,by decide,by decide⟩}

def data : LinkResolve.Input × List LinkObjects.Part × List Absolute :=
  match decodeWith [second] [] options .reference with
  | .ok x => x
  | .error _ => (⟨[],[],.gnu⟩,[],[])

theorem decode : decodeWith [second] [] options .reference = .ok (data.1,data.2.1,data.2.2) := by
  have ok : (decodeWith [second] [] options .reference).isOk = true := by decide +kernel
  unfold data
  split
  · assumption
  · rename_i h; rw [h] at ok; cases ok

def info : FileInfo := match readInfoAs 8 1 second with
  | .ok x => x
  | .error _ => ⟨#[],0,#[]⟩

theorem old : readInfoAs 8 1 second = .ok info := by
  unfold info
  rw [LinkShared.read₂.1]

def z : Symbol := ⟨[102],1,16,0,0,0⟩

theorem rows : info.symbols.toList = [⟨[],0,0,0,0,0⟩,z] := by kernel_rfl

noncomputable def p : Selection :=
  {options := {fixed := true,entry := some "f"},atoms := #[],named := {0},
   link := {bases := #[1],source := {
     files := #[SystemExample.b],names := #[#[none,some 0]],
     globals := #[{name := "f",owner := .regular 0 1,regular := true,strong := true}],
     index := {("f",0)}}}}

theorem sole : Sole data.1 0 1 z := by unfold Sole; decide +kernel

theorem regular : Regular p 0 [second] data.1 data.2.1 0 1 z := by
  refine ⟨by decide +kernel,rfl,by decide +kernel,⟨{},?_⟩,by cbv,
    ⟨second,"b.o",SystemExample.b,info,rfl,SystemExample.read_b,rfl,old,?_,rfl⟩,sole,?_,?_⟩
  · change (⟨"f",1,.regular false⟩ : CoreLink.Offer SystemLink.Claim) ∈ (SystemExample.b.summary {}).offers
    have shown : (SystemExample.b.summary {}).offers.toList = [⟨"f",1,.regular false⟩] := by cbv
    rw [← Array.mem_toList_iff,shown]
    exact List.mem_cons_self
  · rw [← Array.getElem?_toList,rows]; rfl
  · have ids : data.2.1.map (·.block.id) = [1,2] := by decide +kernel
    apply (List.mem_map (f := fun q : LinkObjects.Part => q.block.id)).mp
    rw [ids]
    exact .head _
  · have empty : LinkResolve.discarded data.1 = [] := by decide +kernel
    have free : ∀ q ∈ data.2.1, q.block.linkOrder = none := by decide +kernel
    generalize (fromSymbol 0 1 z).sectionId = id
    intro lost
    cases lost with
    | group mem => rw [empty] at mem; cases mem
    | follower mem link _ | orphan mem link _ => rw [free _ mem] at link; cases link

/-- The input test rejects a weak row, a missing definition, and even a
second identical strong row. These are scope checks, not diagnostics. -/
def contest (ds : List LinkResolve.Defn) : LinkResolve.Input :=
  ⟨[⟨[],ds,[],some 0,[],[],[],[],{}⟩],[],.gnu⟩

example : Sole (contest [fromSymbol 0 1 z]) 0 1 z := by unfold Sole; decide +kernel
example : ¬ Sole (contest []) 0 1 z := by unfold Sole; decide +kernel
example : ¬ Sole (contest [fromSymbol 0 1 z,fromSymbol 0 1 z]) 0 1 z := by unfold Sole; decide +kernel
example : ¬ Sole (contest [fromSymbol 0 1 {z with info := 32}]) 0 1 {z with info := 32} := by
  unfold Sole; decide +kernel

#print axioms decode
#print axioms old
#print axioms rows
#print axioms sole
#print axioms regular
end DriverBindingOffers.Example
