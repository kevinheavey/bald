import IncrementalElfRetainedTargets
import IncrementalElfRetainedSettle

/-! File 5 leaves. File 7 slides from slot 1 to 0, with a local
reference to section 2 and a global reference to x. File 9 joins in
slot 1, owning x in the first object being laid out. -/
open Aeneas Aeneas.Std Result ChangedNames bald_elf_replace_references
namespace IncrementalElfRetained.Sample

def caller : Row := ⟨⟨7#u32,[1,2]⟩,.prior 1⟩
def added : Row := ⟨⟨9#u32,[1]⟩,.work 0⟩
def t : Tables := ⟨[⟨5#u32,[1]⟩,caller.toObject],[caller,added],[added.toObject]⟩
def x : Spelling := [120#u8]
def d : Definitions := ⟨[0#usize],fun _ => some (1#u32,0#u64),fun _ => 1⟩
def source : Section := (7#u32,1)
def dest : Section := (9#u32,1)
def live (k i : Nat) := k = 0 ∧ i = 1

def calls : Scan :=
  ⟨1#usize,.from [⟨0#u64,1#u32,2#u32,0#i64⟩,⟨4#u64,2#u32,2#u32,0#i64⟩] (by simp; scalar_tac),
    .from [⟨0#u32,0#u8,0#u8,0#u32,0#u64,0#u64⟩,
      ⟨0#u32,0#u8,0#u8,2#u32,0#u64,0#u64⟩,
      ⟨1#u32,16#u8,0#u8,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac),fun _ => x⟩

def scan (s : Section) : Scan :=
  if s = source then calls else
    { calls with from_ := if s.2 = 2 then 2#usize else 1#usize, rows := .from [] (by simp) }

def new : Link File Spelling Unit where
  input f := ⟨fun n => if n = x then some () else none,
    fun i n => (f,i) = source ∧ n = x,fun i j => (f,i) = source ∧ j = 2⟩
  loaded f := f = 7#u32 ∨ f = 9#u32
  means n := if n = x then some (.place dest 0) else some .missing
  kept := Active t

def cmd : Command File Spelling Unit := ⟨fun n _ => new.means n,fun _ => new.loaded,fun _ _ => Active t⟩
def before : Patched File Spelling := ⟨fun _ => False,fun s => ∃ o ∈ t.old, o.contains s,fun _ _ => none⟩
def patch : Patched File Spelling := ⟨fun f => f ≠ 7#u32,Retained t live,fun _ => new.means⟩

theorem image : View t live cmd new before patch := by
  refine ⟨?_,fun _ => Iff.rfl,?_,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  · intro r h
    simp [t] at h
    rcases h with rfl | rfl <;> rfl
  · intro o h
    simp [t] at h
    subst o
    change 9#u32 ≠ 7#u32
    decide

theorem bits : Exact t live := by
  intro k o h i
  cases k with
  | zero => simp [t] at h; subst o; simp [live,added]
  | succ k => simp [t] at h

theorem selected : Selected t d :=
  ⟨0#usize,added,1#u32,0#u64,by rw [CopyOwners.owner_exact]; rfl,rfl,rfl,rfl,by simp [added]⟩

theorem transcript : refs (scan source) = [.Section 2#usize,.Name 2#usize] := by
  simp [scan,refs,calls,SectionTargets.targets,SectionTargets.Here,SectionTargets.Local]
  scalar_tac

def references : References t new where
  defs _ := d
  scan := scan
  read s h := by
    constructor
    · obtain ⟨r,mem,f,i⟩ := h
      obtain ⟨a,b⟩ := s
      change a = r.file at f
      subst a
      simp [t] at mem
      rcases mem with rfl | rfl <;> simp [caller,added] at i
      · rcases i with rfl | rfl <;> rfl
      · subst b; rfl
    · rintro i ⟨eq,rfl⟩
      change s = source at eq
      subst s
      exact .inr ⟨2#usize,by rw [transcript]; simp,rfl⟩
    · rintro n ⟨eq,rfl⟩
      change s = source at eq
      subst s
      exact ⟨2#usize,by rw [transcript]; simp,rfl⟩
  binding _ _ _ h := by obtain ⟨_,rfl⟩ := h; rfl
  valid r mem i here := by
    refine ⟨_,walked _,?_⟩
    by_cases eq : (r.file,i) = source
    · rw [eq,transcript]
      simp [t] at mem
      rcases mem with rfl | rfl
      · intro y h
        simp at h
        rcases h with rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact selected
      · exact False.elim ((by decide : (9#u32 : Std.U32) ≠ 7#u32) (congrArg Prod.fst eq))
    · simp [refs,scan,eq]

theorem positive : patch.has (7#u32,2) ∧ patch.has dest ∧ before.has source := by
  have kept := roots image bits source ⟨caller,by simp [t],rfl,by simp [caller,source]⟩
  exact ⟨own image bits references source 2 kept ⟨rfl,rfl⟩,
    names image bits references source x dest 0 kept ⟨rfl,rfl⟩ rfl,there image source kept (fun h => h rfl)⟩

theorem removed : ¬patch.has (5#u32,1) := by
  apply gone
  intro r h
  simp [t] at h
  rcases h with rfl | rfl <;> decide

theorem stale : ¬Selected t {d with currentSlot := fun _ => 0} := by
  rintro ⟨k,r,i,v,_,get,src,_⟩
  change some caller = some r at get
  cases get
  cases src

theorem lost : ¬Retained t (fun _ _ => False) dest := by
  rintro ⟨r,mem,file,h⟩
  simp [t] at mem
  rcases mem with rfl | rfl
  · exact (by decide : (9#u32 : Std.U32) ≠ 7#u32) file
  · simp [Present,added] at h

open SettledObjects bald_elf_replace_settle

/-- No cross-work requests. The caller is outside the work list. -/
def rules : Rules (List Nat) := ⟨fun _ r => r,fun l i => l.contains i,fun _ _ => [],fun _ _ => []⟩
def callbacks : rounds.Objects Unit (List Nat) :=
  { SettledObjectsCases.objects with uses := fun _ _ _ _ a => ok a, whole := fun _ _ _ _ a => ok a }

theorem follows : Follows callbacks () rules := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  intro again roots states
  refine PartialLoop.Gives.ret fun _ => ⟨by simp [SettledObjectsCases.worked],?_⟩
  intro k
  constructor
  · intro lt mem
    simp [-List.mem_map,SettledObjectsCases.worked,List.getElem?_mapIdx,List.getElem?_eq_getElem lt,mem,rules,rootsOf]
  · intro miss
    simp [-List.mem_map,SettledObjectsCases.worked,List.getElem?_mapIdx,miss]

theorem grows : Grows rules := by
  intro k r r' i sub h
  simp [rules] at h ⊢
  exact sub i h

def seed : alloc.vec.Vec Std.Usize := .from [1#usize] (by simp; scalar_tac)

theorem seeded : Seeds t rules [seed] := by
  refine ⟨rfl,?_,?_,?_,?_,?_,fun _ _ => rfl⟩
  · intro k o h i mem
    cases k with
    | zero => simp [t] at h; subst o; simpa [seed,rootsOf,added] using mem
    | succ k => simp [t] at h
  · intro k o _ r i _ h
    simpa [rules] using h
  · intro k i mem
    cases k with
    | zero => exact ⟨added.toObject,rfl,by simpa [seed,rootsOf,added] using mem⟩
    | succ k => simp [rootsOf] at mem
  · intro k r sub i h
    exact sub i (by simpa [rules] using h)
  · intro k i _ x h
    cases h

theorem outside : ¬allowed t 1 1 := by simp [allowed,t]

#print axioms follows
#print axioms grows
#print axioms seeded
#print axioms outside
/-- A new section index just beyond the owner's input cannot be kept,
even with a successful select_owner call. -/
theorem badSection : ¬Selected t {d with symbol := fun _ => some (2#u32,0#u64)} := by
  rintro ⟨k,r,i,v,_,get,_,sym,mem⟩
  change some added = some r at get
  cases get
  change some (2#u32,0#u64) = some (i,v) at sym
  cases sym
  simp [added] at mem

def selectedSlot (candidates : List Std.Usize) : Option Nat :=
  match (CopyOwners.patch (strong { d with candidates }) none).match with
  | .ok (some (some k)) => some k.val
  | _ => none

#guard selectedSlot [0#usize] == some 0
#guard selectedSlot [] == none
#guard selectedSlot [0#usize,0#usize] == none
#print axioms badSection


/-- Run the translated rounds with a one-object work list, then drop
the only root. These guards exercise the partial loop separately. -/
def replay (seed : alloc.vec.Vec Std.Usize) : List (Option (List Nat)) :=
  match (bald_elf_replace_settle.rounds.settle callbacks
    (.from [seed] (by simp; scalar_tac))
    (.from [SettledObjectsCases.blank] (by simp; scalar_tac))
    (.from [none] (by simp; scalar_tac)) ()).match with
  | .ok (.Ok out) => out.val
  | _ => []

#guard replay seed == [some [1]]
#guard replay (.new _) == [some []]

#print axioms image
#print axioms bits
#print axioms selected
#print axioms transcript
#print axioms references
#print axioms positive
#print axioms removed
#print axioms stale
#print axioms lost
end IncrementalElfRetained.Sample
