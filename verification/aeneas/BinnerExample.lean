import BinnerEnds
import FileRuns
import RunKinds
import ArrangeWitness

/-! The theorems about the two binners say something about a real link: two files, each with a `.text`, a `.data` and another `.text`. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks (Chunk)
open bald_layout_bin_chunks.lookup (ChunkLookup)
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open ArrangeWitness (text data)
open ChunkPlaces (Entry Placed)
open StoreInput StoreLink RunMembers
namespace BinnerExample

/-! ## The names -/

/-- The addresses of the two names. `.text` is a name with a hint. -/
inductive World : Type
instance : Foreign World where
  function0 n := ok (if n = text then (4096#usize,5#usize) else (8192#usize,5#usize))
  function1 n := ok (if n = text then some 0#usize else none)
  function2 _ := ok text

def names (n : Slice Std.U8) : Prop := n = text ∨ n = data

theorem apart : text ≠ data := by decide

theorem honest : RunLookup.Honest World names where
  spot n _ := by
    by_cases e : n = text
    · exact ⟨(4096#usize,5#usize),by simp [runs.spot,Foreign.function0,e],by decide⟩
    · exact ⟨(8192#usize,5#usize),by simp [runs.spot,Foreign.function0,e],by decide⟩
  same n m p hn hm a b := by
    have differ : ¬((8192#usize,5#usize) : Std.Usize × Std.Usize) = (4096#usize,5#usize) := by decide
    have a : (if n = text then (4096#usize,5#usize) else (8192#usize,5#usize)) = p := by simpa [runs.spot,Foreign.function0] using a
    have b : (if m = text then (4096#usize,5#usize) else (8192#usize,5#usize)) = p := by simpa [runs.spot,Foreign.function0] using b
    unfold names at hn hm
    rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
    · rfl
    · rw [ite_eq_left rfl] at a; rw [ite_eq_right apart.symm] at b; exact absurd (b.trans a.symm) differ
    · rw [ite_eq_right apart.symm] at a; rw [ite_eq_left rfl] at b; exact absurd (a.trans b.symm) differ
    · rfl
  hint n _ := ⟨if n = text then some 0#usize else none,rfl,fun k is => by
    split at is
    · cases is; rename_i e; exact ⟨by decide,by rw [e]; rfl⟩
    · cases is⟩

/-! ## One file -/

def look (lld : Bool) : ChunkLookup := ⟨lld,!lld,none⟩

def section_ (n : Slice Std.U8) (flags : Std.U64) (run offset : Nat) : Entry := ⟨⟨n,none,flags,1#u32⟩,⟨1,1⟩,run,offset,flags⟩
def chunk (n : Slice Std.U8) (flags size : Std.U64) : Chunk := ⟨n,none,flags,flags,1#u32,size,1#u64,none,false⟩

def log : List Entry := [section_ text 6#u64 0 0,section_ data 3#u64 1 0,section_ text 6#u64 0 1]
def chunks : List Chunk := [chunk text 6#u64 2#u64,chunk data 3#u64 1#u64]

private theorem each {P : Nat → Chunk → Prop} (a : P 0 (chunk text 6#u64 2#u64)) (b : P 1 (chunk data 3#u64 1#u64)) : ∀ (i : Nat) (c : Chunk), chunks[i]? = some c → P i c := by
  intro i c h
  rcases i with _ | _ | i
  · cases h; exact a
  · cases h; exact b
  · simp [chunks] at h

private theorem all {P : Entry → Prop} (a : P (section_ text 6#u64 0 0)) (b : P (section_ data 3#u64 1 0)) (c : P (section_ text 6#u64 0 1)) : ∀ e ∈ log, P e := by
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

/-! ## What the binners are given -/

def input (e : Entry) : Item := ArrangeWitness.item e.ask.name e.ask.flags e.ask.kind 1#u64
def run (c : Chunk) : Item := ArrangeWitness.item c.name c.wx c.sh_type c.size

theorem reads (lld : Bool) : ∀ e ∈ log, FileRuns.Reads lld e (input e) :=
  all ⟨rfl,rfl,rfl,rfl,id,fun _ => rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,id,fun _ => rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,id,fun _ => rfl,rfl⟩

theorem carries (lld : Bool) : ∀ c ∈ chunks, FileRuns.Reads lld (FileRuns.whole c) (run c) := by
  simpa [chunks] using ⟨⟨rfl,rfl,rfl,rfl,id,fun _ => rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,id,fun _ => rfl,rfl⟩⟩

theorem takes (lld : Bool) : ∀ e ∈ log, FileRuns.Takes lld e := by cases lld <;> exact all (by unfold FileRuns.Takes; decide) (by unfold FileRuns.Takes; decide) (by unfold FileRuns.Takes; decide)

/-- The runs of a file, and those of the link. -/
def file : List (Item × List Item) := FileRuns.runs chunks log run input
def link : List (Item × List Item) := file ++ file
def inputs : List Item := log.map input ++ log.map input

def start : OutSecs := ⟨false,.from [] (by simp),[],⟨[]⟩⟩
theorem starts : Start start := ⟨rfl,rfl,rfl⟩

theorem listed : inputs = [input (section_ text 6#u64 0 0),input (section_ data 3#u64 1 0),input (section_ text 6#u64 0 1),
    input (section_ text 6#u64 0 0),input (section_ data 3#u64 1 0),input (section_ text 6#u64 0 1)] := rfl

private theorem every {P : Item → Prop} (a : P (input (section_ text 6#u64 0 0))) (b : P (input (section_ data 3#u64 1 0))) : ∀ x ∈ inputs, P x := by
  simpa [listed] using ⟨a,b,a,a,b,a⟩

theorem linked : link = [(run (chunk text 6#u64 2#u64),[input (section_ text 6#u64 0 0),input (section_ text 6#u64 0 1)]),(run (chunk data 3#u64 1#u64),[input (section_ data 3#u64 1 0)]),
    (run (chunk text 6#u64 2#u64),[input (section_ text 6#u64 0 0),input (section_ text 6#u64 0 1)]),(run (chunk data 3#u64 1#u64),[input (section_ data 3#u64 1 0)])] := by rfl

private theorem every_run {P : Item × List Item → Prop} (a : ∀ q ∈ file, P q) : ∀ q ∈ link, P q := fun q m => (List.mem_append.mp m).elim (a q) (a q)

private theorem no_threads : ∀ x ∈ inputs ++ link.map (·.1), ThreadSections.tls x.flags = 0#64 := by
  rw [listed,linked]; decide

/-- Every input is alike, since none is thread-local. -/
private theorem same {xs : List Item} (sub : ∀ x ∈ xs, x ∈ inputs ++ link.map (·.1)) {r : Lookup} : xs.Pairwise fun x y => r.key x = r.key y → ThreadSections.tls x.flags = ThreadSections.tls y.flags :=
  List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun ma mb _ _ => (no_threads _ (sub _ ma)).trans (no_threads _ (sub _ mb)).symm) (List.pairwise_of_forall fun _ _ => trivial)

theorem from_file {q : Item × List Item} (m : q ∈ file) : ∃ c ∈ chunks, q.1 = run c := by
  obtain ⟨⟨c,i⟩,mz,rfl⟩ := List.mem_map.mp m
  have at_ := List.mem_zipIdx_iff_getElem?.mp mz
  exact ⟨c,List.mem_of_getElem? at_,rfl⟩

theorem named : ∀ q ∈ link, names q.1.called := by
  rw [linked]; simpa using ⟨.inl rfl,.inr rfl,.inl rfl,.inr rfl⟩

/-- **GNU mode: both binners get through this link, and they agree.** No output section mixes thread-local and other data. -/
theorem example_gnu : ∃ recent last last' ps ps', runs.Recent.new = ok recent ∧ RunLoop.GnuRuns recent start (link.map (·.1)) ps last ∧
    Filled StoreGnu.gnu (Serial false) start inputs ps' last' ∧ StoreGnu.gnu.keys last = StoreGnu.gnu.keys last' ∧
      (∀ k, (RunMembers.inputs link ps).filter (·.2.1 == k) = (places inputs ps').filter (·.2.1 == k)) ∧
      ∀ a ∈ RunMembers.inputs link ps, ∀ c ∈ RunMembers.inputs link ps, c.2.1 = a.2.1 → ThreadSections.tls c.1.flags = ThreadSections.tls a.1.flags := by
  have p := placed false
  have ready : ∀ q ∈ link, StoreGnu.gnu.Fit q.1 ∧ RunLoop.Trim false q.1 := every_run fun q m => by
    obtain ⟨c,mc,e⟩ := from_file m
    rw [e]; exact FileRuns.gnu_ready p rfl (takes false) (all (by decide) (by decide) (by decide)) mc (carries false c mc) rfl
  have files : Files StoreGnu.gnu link inputs := by
    have f := FileRuns.file_exact p (FileRuns.gnu_fits (look := look false) rfl rfl) (reads false) (carries false) (fun _ _ => rfl) (fun e m => all (P := fun e => e.ask.rank = none) rfl rfl rfl e m)
    exact files_append f f
  have fit : ∀ x ∈ inputs, x.look = x.flags ∧ x.flags.val &&& 16777216 = 0 := every ⟨rfl,by decide⟩ ⟨rfl,by decide⟩
  obtain ⟨recent,new,rem⟩ := RunLookup.new_remembers honest start
  obtain ⟨ps,last,filled⟩ := BinnerEnds.runs_end StoreGnu.gnu_rule starts (xs := link.map (·.1)) (by rw [linked]; decide)
    (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact (ready q mq).1) (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact (ready q mq).2)
    (by rw [linked]; decide) (same fun x m => List.mem_append_right _ m) (by rw [linked]; decide)
  have par := BinnerEnds.gnu_caches honest filled (start_stands starts) rem (by rw [linked]; decide)
    (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact (ready q mq).1) (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact (ready q mq).2)
    (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact named q mq)
  obtain ⟨ps',last',ser⟩ := BinnerEnds.serial_ends StoreGnu.gnu_rule starts (xs := inputs) (by decide)
    (every ⟨by decide,by decide,.inl (by decide)⟩ ⟨by decide,by decide,.inl (by decide)⟩) (by decide) (same fun x m => List.mem_append_left _ m) (by decide)
  obtain ⟨keys,agree⟩ := gnu_agree honest files new par ser starts starts (by decide) (by decide) ready named fit
  exact ⟨recent,last,last',ps,ps',new,par,ser,keys,agree,RunKinds.gnu_alike honest new par starts (by decide) ready
    (every_run (RunKinds.file_pure p (takes false) (reads false) (carries false))) named⟩

/-- **LLD mode: the same.** -/
theorem example_lld : ∃ recent hinted last last' ps ps', runs.Recent.new = ok recent ∧ RunLoop.LldRuns hinted recent start (link.map (·.1)) ps last ∧
    Filled StoreLld.lld (Serial true) start inputs ps' last' ∧ StoreLld.lld.keys last = StoreLld.lld.keys last' ∧
      ∀ k, (RunMembers.inputs link ps).filter (·.2.1 == k) = (places inputs ps').filter (·.2.1 == k) := by
  have p := placed true
  have ready : ∀ q ∈ link, StoreLld.lld.Fit q.1 ∧ RunLoop.Trim true q.1 := every_run fun q m => by
    obtain ⟨c,mc,e⟩ := from_file m
    rw [e]; exact FileRuns.lld_ready p (takes true) mc (carries true c mc) rfl
  have files : Files StoreLld.lld link inputs := by
    have f := FileRuns.file_exact p (FileRuns.lld_fits (look := look true) rfl) (reads true) (carries true) (fun _ _ => rfl) (fun e m => all (P := fun e => e.ask.rank = none) rfl rfl rfl e m)
    exact files_append f f
  obtain ⟨recent,new,rem⟩ := RunLookup.new_remembers honest start
  obtain ⟨hinted,newHints,hints⟩ := RunLookup.new_hints start
  obtain ⟨ps,last,filled⟩ := BinnerEnds.runs_end StoreLld.lld_rule starts (xs := link.map (·.1)) (by rw [linked]; decide)
    (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact (ready q mq).1) (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact (ready q mq).2)
    (by rw [linked]; decide) (same fun x m => List.mem_append_right _ m) (by rw [linked]; decide)
  have par := BinnerEnds.lld_caches honest filled (start_stands starts) hints rem (by rw [linked]; decide)
    (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact (ready q mq).1) (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact (ready q mq).2)
    (fun x m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m; exact named q mq)
  obtain ⟨ps',last',ser⟩ := BinnerEnds.serial_ends StoreLld.lld_rule starts (xs := inputs) (by decide)
    (every ⟨by decide,by decide⟩ ⟨by decide,by decide⟩) (by decide) (same fun x m => List.mem_append_left _ m) (by decide)
  obtain ⟨keys,agree⟩ := lld_agree honest files new newHints par ser starts starts (by decide) (by decide) ready named (every ⟨rfl,by decide⟩ ⟨rfl,by decide⟩)
  exact ⟨recent,hinted,last,last',ps,ps',new,par,ser,keys,agree⟩

#print axioms example_gnu
#print axioms example_lld
end BinnerExample
