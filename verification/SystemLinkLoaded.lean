import SystemLinkCompareMovedProofs
import DynRuntime

/-! What the loader makes of a finished file in memory. A `View` says what each word stands
for. Here the loader maps the segments, writes every relocation and later binds functions at
their first call, in any order. Nothing here depends on which linker made the file. -/
namespace SystemLink.View
open Std Relr Relr.Elf Relr.Store Relr.Dynamic
open Relr.Dynamic.Runtime (Cell Call)

/-- What the loader brings with it, besides its choices: the words that it keeps for itself,
the pairs in TLS descriptors, where copied variables come from and what resolvers return. -/
structure Loader extends Choice where
  /-- By address in the file. -/
  own : Nat → Nat
  /-- Size of the definition chosen at run time, by symbol row. -/
  extent : Nat → Nat
  /-- The code and argument of a descriptor, by row and addend. -/
  descriptor : Nat → Nat → Nat × Nat
  /-- The address of the original variable, by row. -/
  source : Nat → Nat
  /-- The result of the resolver at an address, for each site. -/
  answer : Nat → Nat → Nat

variable (v : View) (b : ByteArray) (l : Loader)

/-- Memory before any relocation. -/
def mapped (bias : Nat) : File := fun p =>
  if bias ≤ p then (Mapping.loadedByte v.segments (bytes b) (p-bias)).getD 0 else 0

/-- A word of the file, as its address in the file. -/
def stored (a : Nat) : Nat := peek 8 (v.mapped b 0) a

/-- What the loader writes for one relocation. With lazy binding, a jump slot leads to the
resolver until the first call. -/
def action (e : Entry) : Runtime.Action :=
  match v.machine.request e.code with
  | some .relative => .data (Runtime.word (l.bias+e.addend))
  | some .pointer => .data (Runtime.word (l.find e.row+e.addend))
  | some .slot => .data (Runtime.word (l.find e.row))
  | some .jump => .jump (if v.eager then l.find e.row else l.bias+v.stored b e.site) (some ⟨.direct (l.find e.row),0⟩)
  | some .module => .data (Runtime.word (l.module e.row))
  | some .block => .data (Runtime.word (l.block e.row+e.addend))
  | some .thread => .data (Runtime.word (l.thread e.row+e.addend))
  | some .descriptor => .data (Runtime.word (l.descriptor e.row e.addend).1 ++ Runtime.word (l.descriptor e.row e.addend).2)
  | some .copy => .copy (l.source e.row) (v.written b e) (v.written b e)
  | some .indirect => .data (Runtime.word (l.answer e.site (l.bias+e.addend)))
  | none => .data (
    if v.machine == .x86 && e.code == 32 then order false (octets 4 ((l.extent e.row+e.addend) % 2^32))
    else if v.machine == .x86 && e.code == 33 then Runtime.word (l.extent e.row+e.addend)
    else Runtime.word (l.own e.site))

def cell (e : Entry) : Cell := ⟨l.bias+e.site,v.action b l e⟩

/-- The words that the loader fills in for itself. -/
def reserved : List Cell :=
  ((v.writes b).drop v.entries.length).map fun w =>
    ⟨l.bias+w.1,.data (List.range w.2 |>.map fun i => l.own (w.1+i))⟩

def cells : List Cell := (v.entries.map (v.cell b l) ++ v.reserved b l).filter fun c => c.size != 0

/-- Memory after startup and any calls of functions that are bound late. -/
def memory (history : List Call) : File := Runtime.loaded (v.mapped b l.bias) (v.cells b l) history

variable {v b l}

/-- This model of memory has addresses of eight bytes, lowest first. -/
abbrev Usual (v : View) : Prop := v.machine.format = {}

theorem written_eight (usual : v.Usual) : v.machine.word = 8 := by
  unfold Machine.word
  rw [usual]

theorem whole_usual (usual : v.Usual) : v.machine.distant = false := by
  unfold Usual at usual
  cases m : v.machine <;> rw [m] at usual <;> first | rfl | exact absurd usual (by decide)

theorem slot_eight (usual : v.Usual) : v.machine.slot = 8 := by
  unfold Usual at usual
  cases m : v.machine <;> rw [m] at usual <;> first | rfl | exact absurd usual (by decide)

theorem number_usual (usual : v.Usual) (b : ByteArray) (p n : Nat) : v.machine.read b p n = number b p n := by
  unfold Machine.read
  rw [usual]
  rfl

theorem address_usual (usual : v.Usual) (b : ByteArray) (p : Nat) : v.machine.format.address b p = number b p 8 := by
  rw [usual]
  rfl

theorem cell_size (usual : v.Usual) (e : Entry) : (v.cell b l e).size = v.written b e := by
  unfold cell action written Cell.size
  cases v.machine.request e.code with
  | none =>
    simp only [written_eight usual]
    split
    · simp
    · split <;> simp
  | some r => cases r <;> simp [Machine.written,slot_eight usual,written_eight usual]

theorem cell_spans (usual : v.Usual) : (v.entries.map (v.cell b l) ++ v.reserved b l).map (fun c => (c.site,c.size)) =
    (v.writes b).map fun w => (l.bias+w.1,w.2) := by
  have split : v.writes b = v.entries.map (fun e => (e.site,v.written b e)) ++ (v.writes b).drop v.entries.length := by
    unfold writes
    rw [List.drop_append_of_le_length (by simp),List.drop_eq_nil_of_le (by simp),List.nil_append]
  unfold reserved
  generalize (v.writes b).drop v.entries.length = rest at *
  rw [split]
  simp only [List.map_append,List.map_map]
  congr 1
  · exact List.map_congr_left fun e _ => by simp only [Function.comp_apply,cell_size usual]; rfl
  · exact List.map_congr_left fun w _ => by simp [Cell.size]

theorem cells_valid (usual : v.Usual) (apart : (v.writes b).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) : Runtime.valid (v.cells b l) = true := by
  have pairs : (v.entries.map (v.cell b l) ++ v.reserved b l).Pairwise Runtime.apart := by
    have h : ((v.entries.map (v.cell b l) ++ v.reserved b l).map fun c => (c.site,c.size)).Pairwise
        fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 := by
      rw [cell_spans usual]
      exact List.pairwise_map.mpr (apart.imp fun h => by simp only; omega)
    exact List.Pairwise.of_map (R := Runtime.apart) (fun c => (c.site,c.size)) (fun _ _ h => h) h
  have pairs : (v.cells b l).Pairwise Runtime.apart := pairs.filter _
  have solid : ∀ c ∈ v.cells b l, c.size ≠ 0 := fun c hc => by simpa using (List.mem_filter.mp hc).2
  simp only [Runtime.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · refine List.pairwise_map.mpr (pairs.imp_of_mem fun {c d} hc hd h => ?_)
    have := solid c hc
    have := solid d hd
    unfold Runtime.apart at h
    omega
  · intro c hc d hd
    by_cases eq : c = d
    · exact .inl (by rw [eq])
    · refine .inr ?_
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
      have at_ := List.pairwise_iff_getElem.mp pairs
      rcases Nat.lt_trichotomy i j with lt | same | lt
      · exact at_ i j hi hj lt
      · subst same; exact absurd rfl eq
      · exact (at_ j i hj hi lt).symm

theorem peek_word {m : File} {p n : Nat} (h : Store.read m p 8 = Runtime.word n) : peek 8 m p = n % 2^64 := by
  have back := read_write m ⟨p,Runtime.word n⟩
  simp only [Runtime.width] at back
  rw [peek,h,← back]
  exact read_word m p 8 (n % 2^64) false (Nat.mod_lt _ (by decide : 0 < 2^64))

/-- A relocation leaves its value at its site, whatever happens around it. -/
theorem entry_loaded (usual : v.Usual) (apart : (v.writes b).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) {e : Entry} (mem : e ∈ v.entries) (solid : v.written b e ≠ 0) (history : List Call) :
    Store.read (v.memory b l history) (l.bias+e.site) (v.written b e) =
      Runtime.content (Runtime.relocated (v.mapped b l.bias) (v.cells b l)) history (v.cell b l e) := by
  have hc : v.cell b l e ∈ v.cells b l :=
    List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem mem),by rw [cell_size usual]; simpa using solid⟩
  have := Runtime.effect (cells_valid (l := l) usual apart) (v.mapped b l.bias) history _ hc
  rwa [cell_size usual] at this

/-- SIZE32 reads the chosen definition's size and stores the low four
bytes of Z+A, independently of later lazy bindings. -/
theorem size32_loaded (machine : v.machine = .x86)
    (apart : (v.writes b).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1)
    {e : Entry} (mem : e ∈ v.entries) (code : e.code = 32) (history : List Call) :
    peek 4 (v.memory b l history) (l.bias+e.site) = (l.extent e.row+e.addend) % 2^32 := by
  have usual : v.Usual := by rw [Usual,machine]; rfl
  have width : v.written b e = 4 := by unfold written; rw [machine,code]; rfl
  have action32 : v.action b l e = .data (order false (octets 4 ((l.extent e.row+e.addend) % 2^32))) := by
    unfold action
    rw [machine,code]
    rfl
  have value := entry_loaded (l := l) usual apart mem (by rw [width]; decide) history
  rw [width,cell,action32] at value
  let n := (l.extent e.row+e.addend) % 2^32
  have back := read_write (v.memory b l history) ⟨l.bias+e.site,order false (octets 4 n)⟩
  simp only [word_size] at back
  change Store.read _ _ 4 = order false (octets 4 n) at value
  rw [peek,value,← back]
  exact read_word _ _ 4 n false (Nat.mod_lt _ (by decide : 0 < 2^32))

/-- A byte that nothing writes keeps its value from the file. -/
theorem untouched (usual : v.Usual) {p : Nat} (away : ∀ w ∈ v.writes b, p < w.1 ∨ w.1+w.2 ≤ p) (history : List Call) :
    v.memory b l history (l.bias+p) = v.mapped b l.bias (l.bias+p) := by
  apply Runtime.preserved
  intro c hc
  have : (c.site,c.size) ∈ (v.writes b).map fun w => (l.bias+w.1,w.2) := by
    rw [← cell_spans usual]
    exact List.mem_map_of_mem (List.mem_filter.mp hc).1
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp this
  injection eq with one two
  have := away w hw
  omega

end SystemLink.View
