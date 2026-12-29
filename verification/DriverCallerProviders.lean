import DriverBindOrdinaryPair
import DriverCallerSelection

/-! Provider inputs of the positive GNU caller. The two ordered ELF reads
determine both the local/global cut and the set of names needing coverage.
The offer walk is independent of the reference's owner table. -/
namespace LinkReference.Equivalence.DriverCallerProviders
open SystemLink SystemLink.Stages
open DriverBindOrdinary (binding)
open DriverBindOrdinary.Pair (chosen pair success)
open DriverPositiveExample.PC (program first)
open Relr.Elf.Objects (FileInfo readInfoAs)
open DriverProductionRoot (Raw)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def buffers := [first, LinkShared.second]

/-- Only the readInfoAs part of DirectRows.rows.reads is needed. -/
def Decoded (raw : List ByteArray) (infos : Nat → FileInfo) : Prop :=
  ∀ f < chosen.files.size, ∃ b, raw[f]? = some b ∧ readInfoAs 8 1 b = .ok (infos f)

theorem size : chosen.files.size = 2 := by rw [pair]; rfl

theorem batch {T : LinkRoutes.Types} {ε G P R D L : Type}
    {r : DriverProductionObserve.Native T ε G P R D L} {fs : CoreLink.Files}
    {g : G} {pop : P} {x : T.Settings}
    {command : CoreLink.Files → List String → Option (T.Settings × List String)}
    {parse : T.Settings → Nat → String → ByteArray → Option T.Object}
    {stamp : Nat → T.Object → T.Object}
    (reads : DriverScopeDisk.Reads fs .caller)
    (intake : DriverProductionObserve.Intake r
      (DriverCallerSelection.eagerFront command parse stamp) fs x)
    (opened : r.expand fs DriverFreshExits.argv = .ok g) (loaded : r.load g = .ok pop) :
    (intake.raw g).map Raw.path = (chosen.files.map (·.path)).toList ∧
    (intake.raw g).map Raw.bytes = buffers ∧ r.objects pop = (intake.raw g).map Raw.object := by
  obtain ⟨_,_,_,_,raw,objects⟩ := DriverCallerSelection.stamped reads intake opened loaded
  rw [raw,objects,pair]
  exact ⟨by change ["a.o","b.o"] = _; kernel_rfl,rfl,rfl⟩

def start : Relr.Elf.Objects.Symbol := ⟨[95,115,116,97,114,116],1,16,0,0,0⟩
def target : Relr.Elf.Objects.Symbol := ⟨[102],1,16,0,0,0⟩
def demand : Relr.Elf.Objects.Symbol := {target with sect := 0}
def zero : Relr.Elf.Objects.Symbol := ⟨[],0,0,0,0,0⟩

local instance : DecidableEq Relr.Elf.Objects.Symbol := fun x y => by
  cases x; cases y
  apply decidable_of_iff _ (Relr.Elf.Objects.Symbol.mk.injEq ..).symm.to_iff

private def check (b : ByteArray) (rows : List Relr.Elf.Objects.Symbol) : Bool :=
  match readInfoAs 8 1 b with
  | .error _ => false
  | .ok f => LinkObjects.orderedBindings f && LinkObjects.firstNonlocal f == 1 &&
      f.symbols.toList == rows

private theorem caller : check first [zero,start,demand] = true := by decide +kernel
private theorem callee : check LinkShared.second [zero,target] = true := by decide +kernel

/-- The reads exist independently of any translated binder. -/
theorem available : ∃ infos, Decoded buffers infos := by
  have existsInfo {b rows} (ok : check b rows = true) : ∃ f, readInfoAs 8 1 b = .ok f := by
    unfold check at ok
    split at ok
    · contradiction
    · exact ⟨_,by assumption⟩
  obtain ⟨l,left⟩ := existsInfo caller
  obtain ⟨r,right⟩ := existsInfo callee
  refine ⟨fun i => if i = 0 then l else r,?_⟩
  intro i lt
  rw [size] at lt
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨first,rfl,left⟩
  · exact ⟨LinkShared.second,rfl,right⟩

variable {infos : Nat → FileInfo}

theorem Decoded.rows (h : Decoded buffers infos) {a : Nat} (lt : a < chosen.files.size) :
    LinkObjects.orderedBindings (infos a) = true ∧ LinkObjects.firstNonlocal (infos a) = 1 ∧
    (infos a).symbols.toList = if a = 0 then [zero,start,demand] else [zero,target] := by
  obtain ⟨b,pos,read⟩ := h a lt
  have ok : check b (if a = 0 then [zero,start,demand] else [zero,target]) = true := by
    rw [size] at lt
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · cases pos; exact caller
    · cases pos; exact callee
  simp only [check,read,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

/-- The guards for DriverResolvedStrong.Sole, together with the lookup
computed from the strict offer walk and the provider's original ELF row. -/
structure Provider (infos : Nat → FileInfo) (name : String) (f : Nat) : Prop where
  strong : DriverStrongHome.Strong chosen.files name f 1
  unique : ∀ a i, DriverStrongHome.Strong chosen.files name a i → a = f ∧ i = 1
  section_ : ∀ sec, chosen.files[f]!.symbols[1]!.location = .inside sec →
    chosen.files[f]!.sections[sec]!.flags &&& 0x80000000 = 0 ∧
      ∀ g ∈ chosen.files[f]!.comdats, sec ∉ g.members
  ordinary : chosen.files[f]!.path ≠ "<common>"
  lookup : (binding chosen.files).winners[name]? = some (f,1)
  row : ∃ z, (infos f).symbols[1]? = some z ∧ z.binding = 1 ∧ z.sect = 1 ∧
    CoreLink.ofLetters z.name = name

private theorem provider (h : Decoded buffers infos) {f : Nat} (lt : f < 2) :
    Provider infos (if f = 0 then "_start" else "f") f := by
  have valid : f < chosen.files.size := by rw [size]; exact lt
  have strong : DriverStrongHome.Strong chosen.files (if f = 0 then "_start" else "f") f 1 := by
    rw [pair]
    rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
    all_goals exact ⟨by decide +kernel,by decide +kernel,by kernel_rfl,rfl,.inl ⟨1,rfl⟩⟩
  refine ⟨strong,?_,?_,success.external _ (by
    rw [getElem!_pos chosen.files f valid]; exact Array.getElem_mem valid),
    (success.plain.lookup success.single).mpr strong,?_⟩
  · intro a i other
    rw [← success.files] at strong other
    exact DriverHomePair.unique other strong
  · intro sec loc
    rw [pair] at loc ⊢
    rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
    all_goals
      change SystemLink.Location.inside 1 = .inside sec at loc
      cases loc
      exact ⟨by kernel_rfl,fun g m => by change g ∈ [] at m; cases m⟩
  · rw [← Array.getElem?_toList,(h.rows valid).2.2]
    rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
    · exact ⟨start,rfl,rfl,rfl,by kernel_rfl⟩
    · exact ⟨target,rfl,rfl,rfl,by kernel_rfl⟩

theorem Decoded.entry (h : Decoded buffers infos) : Provider infos "_start" 0 :=
  provider h (by decide : 0 < 2)

theorem Decoded.pc32 (h : Decoded buffers infos) : Provider infos "f" 1 :=
  provider h (by decide : 1 < 2)

theorem Decoded.used (h : Decoded buffers infos) (other : Chosen) :
    ∀ k ∈ other.used program, ∃ f, Provider infos (program.link.name k) f := by
  intro k mem
  rw [DriverHomePair.used] at mem
  have cases_ : k = DriverHomePair.entry ∨ k = DriverHomePair.target := by
    split at mem
    · simpa using mem
    · exact .inl (List.mem_singleton.mp mem)
  rcases cases_ with rfl | rfl
  · rw [show program.link.name DriverHomePair.entry = "_start" by kernel_rfl]
    exact ⟨0,h.entry⟩
  · rw [DriverHomePair.lookup.2.2.2.1]
    exact ⟨1,h.pc32⟩

/-- Includes dead-only spellings. The undefined row resolves to the
same occurrence as the definition, even when the report omits the use. -/
theorem Decoded.nonlocalRow (h : Decoded buffers infos) {a i : Nat} {z : Relr.Elf.Objects.Symbol}
    (lt : a < chosen.files.size) (row : (infos a).symbols[i]? = some z) (global : z.binding ≠ 0) :
    ∃ f, Provider infos (CoreLink.ofLetters z.name) f ∧
      ∃ y, (infos f).symbols[1]? = some y ∧ y.name = z.name ∧ y.binding = 1 ∧ y.sect = 1 := by
  have mem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? row)
  rw [(h.rows lt).2.2] at mem
  have names : z = start ∨ z = demand ∨ z = target := by
    have nz : z ≠ zero := by rintro rfl; exact global rfl
    split at mem <;> simp [nz] at mem <;> grind
  have left := (h.rows (a := 0) (by rw [size]; decide)).2.2
  have right := (h.rows (a := 1) (by rw [size]; decide)).2.2
  rcases names with rfl | rfl | rfl
  · exact ⟨0,h.entry,start,by rw [← Array.getElem?_toList,left]; rfl,rfl,rfl,rfl⟩
  all_goals exact ⟨1,h.pc32,target,by rw [← Array.getElem?_toList,right]; rfl,rfl,rfl,rfl⟩

#print axioms batch
#print axioms Decoded.rows
#print axioms Decoded.used
#print axioms Decoded.nonlocalRow
end LinkReference.Equivalence.DriverCallerProviders
