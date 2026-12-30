import ChunkPlaces
import ClassWords
import RunTypes

/-! The runs of one file: a `.text`, a `.data` and another `.text`. The two `.text` share a run. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks
open bald_layout_bin_chunks.lookup (ChunkLookup)
open ChunkPlaces (Entry Placed)
namespace ChunkExample

def text : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac)
def data : Slice Std.U8 := .from [46#u8,100#u8,97#u8,116#u8,97#u8] (by simp; scalar_tac)
theorem apart : text ≠ data := by decide

def look (lld : Bool) : ChunkLookup := ⟨lld,!lld,none⟩

def section_ (n : Slice Std.U8) (flags : Std.U64) (run offset : Nat) : Entry := ⟨⟨n,none,flags,1#u32⟩,⟨1,1⟩,run,offset,flags⟩
def chunk (n : Slice Std.U8) (flags size : Std.U64) : Chunk := ⟨n,none,flags,flags,1#u32,size,1#u64,none,false⟩

def log : List Entry := [section_ text 6#u64 0 0,section_ data 3#u64 1 0,section_ text 6#u64 0 1]
def chunks : List Chunk := [chunk text 6#u64 2#u64,chunk data 3#u64 1#u64]

theorem each {P : Nat → Chunk → Prop} (a : P 0 (chunk text 6#u64 2#u64)) (b : P 1 (chunk data 3#u64 1#u64)) : ∀ (i : Nat) (c : Chunk), chunks[i]? = some c → P i c := by
  intro i c h
  rcases i with _ | _ | i
  · cases h; exact a
  · cases h; exact b
  · simp [chunks] at h

theorem all {P : Entry → Prop} (a : P (section_ text 6#u64 0 0)) (b : P (section_ data 3#u64 1 0)) (c : P (section_ text 6#u64 0 1)) : ∀ e ∈ log, P e := by
  simpa [log] using ⟨a,b,c⟩

theorem one : AlignUp.Power 1#u64 := ⟨0,by decide,rfl⟩

private theorem joins (lld : Bool) (n : Slice Std.U8) (flags size : Std.U64) : ChunkOwners.Joins (look lld) (chunk n flags size) ⟨n,none,flags,1#u32⟩ :=
  ⟨rfl,rfl,.inr (ChunkOwners.together_refl _ _ _)⟩

theorem placed (lld : Bool) : Placed (look lld) chunks log id fun _ => False where
  ready := by
    refine ⟨by cases lld <;> decide,?_,each ⟨0,_,Nat.le_refl _,rfl,rfl,rfl,rfl⟩ ⟨1,_,Nat.le_refl _,rfl,rfl,rfl,rfl⟩,(by intro m h; cases h),(by intro m h; cases h)⟩
    intro i j c d hi hj _ _ joined
    have same : c.name = d.name := joined.1
    revert hi hj same
    refine fun hi => each (P := fun i c => ∀ hj : chunks[j]? = some d, c.name = d.name → i = j) (fun hj e => ?_) (fun hj e => ?_) i c hi
    · exact each (P := fun j d => text = d.name → 0 = j) (fun _ => rfl) (fun e => absurd e apart) j d hj e
    · exact each (P := fun j d => data = d.name → 1 = j) (fun e => absurd e.symm apart) (fun _ => rfl) j d hj e
  power := each one one
  filled := each (.inl ⟨⟨⟨⟨1,1⟩,[⟨1,1⟩],rfl,by decide⟩,⟨_,_,rfl,rfl⟩,by decide⟩,by decide⟩) (.inl ⟨⟨⟨⟨1,1⟩,[],rfl,by decide⟩,⟨_,_,rfl,rfl⟩,by decide⟩,by decide⟩)
  heads := each ⟨Nat.le_refl _,fun _ => rfl,_,rfl,rfl,joins _ _ _ _⟩ ⟨Nat.le_refl _,fun _ => rfl,_,rfl,rfl,joins _ _ _ _⟩
  newest := each (fun _ => ⟨by decide,rfl,fun j _ h => Nat.le_of_eq h⟩) (fun _ => ⟨by decide,rfl,fun j _ h => Nat.le_of_eq h⟩)
  owned := all ⟨by decide,_,rfl,rfl,joins _ _ _ _⟩ ⟨by decide,_,rfl,rfl,joins _ _ _ _⟩ ⟨by decide,_,rfl,rfl,joins _ _ _ _⟩
  order := by simp [log,section_]
  marks := by
    refine ⟨all (fun c h => ?_) (fun c h => ?_) (fun c h => ?_),each ⟨_,List.mem_cons_self,rfl,fun _ h => h⟩ ⟨section_ data 3#u64 1 0,by simp [log],rfl,fun _ h => h⟩,
      each (fun _ h => ⟨_,List.mem_cons_self,joins _ _ _ _,h⟩) (fun _ h => ⟨section_ data 3#u64 1 0,by simp [log],joins _ _ _ _,h⟩),
      each (fun _ => ⟨_,List.mem_cons_self,joins _ _ _ _,by decide⟩) (fun _ => ⟨section_ data 3#u64 1 0,by simp [log],joins _ _ _ _,by decide⟩),
      fun K _ key _ => ?_,all (fun c h => ?_) (fun c h => ?_) (fun c h => ?_),fun _ => each rfl rfl⟩
    · cases h; exact ⟨fun _ h => h,fun h => absurd h (by decide)⟩
    · cases h; exact ⟨fun _ h => h,fun h => absurd h (by decide)⟩
    · cases h; exact ⟨fun _ h => h,fun h => absurd h (by decide)⟩
    · show [key ⟨text,none,6#u64,1#u32⟩,key ⟨data,none,3#u64,1#u32⟩].eraseDups = [key ⟨text,none,6#u64,1#u32⟩,key ⟨data,none,3#u64,1#u32⟩,key ⟨text,none,6#u64,1#u32⟩].eraseDups
      by_cases e : key ⟨data,none,3#u64,1#u32⟩ = key ⟨text,none,6#u64,1#u32⟩ <;> simp [List.eraseDups_cons,e]
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl

/-! ## The theorems about runs -/

/-- The two `.text` lie back to back in their run, as if the file packed them alone. -/
theorem example_runs (lld : Bool) : log.Pairwise (fun a b => ChunkPlaces.Together (look lld) a.ask b.ask → a.run ≤ b.run) ∧
    RunPacking.placeAll 0 [(ChunkPlaces.inside log 0).map (·.item)] = RunPacking.pack 0 [⟨1,1⟩,⟨1,1⟩] :=
  ⟨ChunkPlaces.in_order (placed lld),ChunkPlaces.one_pass (placed lld) 0 0⟩

/-- A file starts without runs. The first section goes to a new one, or is refused. -/
theorem example_first : ∃ r new ds, (look false).place (.from [] (by simp)) ⟨⟨text,1#u32⟩,none,6#u64,6#u64,1#u64,1#u64⟩ 0#usize 3#usize = ok (r,new,ds) ∧
    ∀ i o, r = .Ok (i,o) → ∃ head, Placed new ds.val [⟨⟨text,none,6#u64,1#u32⟩,⟨1,1⟩,i.val,o.val,6#u64⟩] head fun _ => False := by
  obtain ⟨r,new,ds,run,-,then_⟩ := ChunkPlaces.place_exact (cs := .from [] (by simp)) (ChunkPlaces.placed_empty false true fun _ => rfl) ⟨text,none,6#u64,1#u32⟩ 6#u64 1#u64 1#u64 one
    (by simp) 0#usize 3#usize (by simp) (by simp; scalar_tac)
  exact ⟨r,new,ds,run,then_⟩

/-- The run with the number 3, at offset 2^32, survives the three words. -/
theorem example_words : ∃ p, PackedClass.new (.Normal 3#u32 4294967296#u64) = ok p ∧ p.get = ok (.Normal 3#u32 4294967296#u64) :=
  ClassWords.read_back _ (by show (3#u32 : Std.U32).val < _; decide)

/-- A run of zeros that takes a section with bytes stores bytes. -/
theorem example_type : ∃ r d, (look false).fill {chunk text 6#u64 2#u64 with sh_type := 8#u32} 0#usize ⟨⟨text,1#u32⟩,none,6#u64,6#u64,1#u64,1#u64⟩ = ok (r,d) ∧
    ∀ x, r = .Ok x → x.1 = 0#usize ∧ d.sh_type = 1#u32 := by
  obtain ⟨r,d,run,is⟩ := RunTypes.fill_type (look false) {chunk text 6#u64 2#u64 with sh_type := 8#u32} 0#usize ⟨⟨text,1#u32⟩,none,6#u64,6#u64,1#u64,1#u64⟩ one
  exact ⟨r,d,run,fun x e => ⟨(is x e).1,(is x e).2.trans (by decide)⟩⟩

/-- LLD mode takes `.ctors` for `.init_array`. -/
theorem example_folded : ChunkTypes.together true 3#u64 14#u32 3#u64 1#u32 = ChunkTypes.together true 3#u64 ChunkTypes.progbits 3#u64 1#u32 :=
  ChunkTypes.folded_arrays_match 3#u64 3#u64 (.inr ⟨rfl,rfl,.inl rfl⟩) (.inl rfl)

#print axioms example_runs
#print axioms example_first
#print axioms example_words
#print axioms example_type
#print axioms example_folded
end ChunkExample
