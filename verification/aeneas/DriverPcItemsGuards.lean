import DriverPcItemsRows
import DriverPcItemsDispositionNames
import DriverPcItemsDispositionScript

/-! Instantiate the calls on the same row as the ULLBC iteration. The
default name projection here is the identity on the three short names.
DriverPcItems connects that projection to DriverPcHosts.names. -/
namespace DriverPcItems
open Mir
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def calls (r : Row) : Readers :=
  ⟨droppedFinal r.flags r.kind, discardBuildId r.kind, disposition r.flags r.kind,
    debugName r.name, discarded r.name, scriptPlacement, short r.name,
    scripted some r.name, defaultPriority⟩

def observe (r : Row) := classify (calls r) r

private theorem onRow (r : Row) (pair : (r.flags,r.kind) ∈ [(6,1),(3,1),(3,8)])
    (name : ∃ s ∈ [".text",".data",".bss"], r.name = s.toList.map Char.toNat) :
    calls r = answers r.name := by
  obtain ⟨a,b,c⟩ := keptGuards _ pair
  obtain ⟨s,mem,spelling⟩ := name
  obtain ⟨x,y,z,w⟩ := ordinaryNames s mem
  unfold calls answers
  rw [a,b,c,noScript.1,noScript.2,spelling,x,y,z,w]

theorem kept (r : Row) (member : r ∈ [textA,dataA,bssA,textB,dataB,bssB]) :
    observe r = .send (ordinary r) := by
  have dom : (r.flags,r.kind) ∈ [(6,1),(3,1),(3,8)] ∧
      ∃ s ∈ [".text",".data",".bss"], r.name = s.toList.map Char.toNat := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide, ?_⟩
    · exact ⟨".text",by simp,by decide +kernel⟩
    · exact ⟨".data",by simp,by decide +kernel⟩
    · exact ⟨".bss",by simp,by decide +kernel⟩
    · exact ⟨".text",by simp,by decide +kernel⟩
    · exact ⟨".data",by simp,by decide +kernel⟩
    · exact ⟨".bss",by simp,by decide +kernel⟩
  unfold observe
  rw [onRow r dom.1 dom.2]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact text_a
  · exact data_a
  · exact bss_a
  · exact text_b
  · exact data_b
  · exact bss_b

def other (f i : Nat) (s : String) (fl ty es size align : Nat) : Row :=
  ⟨f,i,ascii s,fl,ty,es,size,align,false,false⟩

def aRows := [other 0 0 "" 0 0 0 0 0,textA,other 0 2 ".rela.text" 64 4 24 24 8,dataA,bssA,
  other 0 5 ".symtab" 0 2 24 72 8,other 0 6 ".strtab" 0 3 0 10 1,other 0 7 ".shstrtab" 0 3 0 49 1]
def bRows := [other 1 0 "" 0 0 0 0 0,textB,dataB,bssB,
  other 1 4 ".symtab" 0 2 24 48 8,other 1 5 ".strtab" 0 3 0 36 1]

def sent (r : Row) := Observation.send (ordinary r)

theorem seenA : aRows.map observe = [.skip,sent textA,.skip,sent dataA,sent bssA,.skip,.skip,.skip] := by
  simp only [aRows,List.map_cons,List.map_nil,kept textA (by simp),kept dataA (by simp),
    kept bssA (by simp),sent]
  decide +kernel

theorem seenB : bRows.map observe = [.skip,sent textB,sent dataB,sent bssB,.skip,.skip] := by
  simp only [bRows,List.map_cons,List.map_nil,kept textB (by simp),kept dataB (by simp),
    kept bssB (by simp),sent]
  decide +kernel

theorem sensitivity :
    observe dataA ≠ observe {dataA with dropped := true} ∧
    observe bssB ≠ observe {bssB with named := false} := by
  rw [kept dataA (by simp),kept bssB (by simp)]
  have hd : calls dataA = answers dataA.name :=
    onRow dataA (by decide) ⟨".data",by simp,by decide +kernel⟩
  have hb : calls bssB = answers bssB.name :=
    onRow bssB (by decide) ⟨".bss",by simp,by decide +kernel⟩
  change Observation.send (ordinary dataA) ≠ classify (calls dataA) {dataA with dropped := true} ∧
    Observation.send (ordinary bssB) ≠ classify (calls bssB) {bssB with named := false}
  rw [hd,hb,dropped_data,stale_class]
  exact ⟨by nofun,by nofun⟩

#print axioms kept
#print axioms seenA
#print axioms seenB
#print axioms sensitivity
end DriverPcItems
