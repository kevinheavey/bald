import BinnerEnds
import FileRuns
import RunKinds
import ArrangeWitness
import ChunkExample

/-! The theorems about the two binners say something about a real link: two files that are each like the one of `ChunkExample`. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks (Chunk)
open bald_layout_bin_chunks.lookup (ChunkLookup)
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open ChunkExample (text data apart look section_ chunk log chunks all placed)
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
