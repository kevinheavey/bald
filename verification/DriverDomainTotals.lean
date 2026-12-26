import DriverGnuDomain
import DriverInputBounds
import ShortObjectProofs
import SystemLinkPrepareProofs

/-! Aggregate counts over the input list, before or after collection.
The reader supplies table lengths. No symbol contents or section payloads
are needed. -/
namespace LinkReference.Equivalence.DriverDomainTotals
open DriverGnuDomain SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (Files)
open Relr.Elf (number)

attribute [local irreducible] Relr.Elf.number Short.num

/-- Only the table length matters, even if several headers claim to be
symbol tables. The reader supplies uniqueness for a successful read. -/
private theorem table {b : ByteArray} {start len pos : Nat}
    (h : smallSection b start len pos = true) (kind : number b (pos+4) 4 = 2) :
    number b (pos+32) 8 / 24 ≤ 256 := by
  simp only [smallSection,kind,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2.1.2

/-- Use the existing directory and symbol table cardinalities of the reader.
No second reader or agreement of individual entries is required. -/
theorem counts {b : ByteArray} {path : String} {o : ObjectFile}
    (raw : regular b = true) (read : ObjectFile.read path b = .ok o) :
    o.sections.size ≤ 64 ∧ o.symbols.size ≤ 256 ∧ o.bytes.size ≤ 1048576 := by
  obtain ⟨_,r⟩ := ObjectFile.read_reads read
  have info := r.info
  have x86 : Machine.ofFile b = some .x86 := by
    have head := raw
    simp only [regular,header,Bool.and_eq_true,beq_iff_eq,and_assoc] at head
    obtain ⟨_,_,_,_,width,endian,_,_,_,code,_⟩ := head
    have fmt : Relr.Elf.Format.of b = {} := by
      simp [Relr.Elf.Format.of,width,endian]
      <;> rfl
    simp only [Machine.ofFile,fmt,show Relr.Elf.Format.number {} b 18 2 = 62 from code]
    rfl
  rw [Option.some.inj (r.machine.symm.trans x86)] at info
  have t := Short.readInfo_tables info
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at raw
  obtain ⟨_,size,few,_,_,_,_,_,_,_,index,_,_,_,_,each⟩ := raw
  have count : (Short.readSections b).size = number b 60 2 := by
    have pos : number b 60 2 ≠ 0 := by omega
    simp [Short.readSections, ← Short.num_eq,pos]
  rw [r.sections.1,r.symbols,r.bytes,t.sections,Array.size_map,Array.size_range,count]
  refine ⟨few,?_,size⟩
  rcases t.symbols with ⟨empty,_⟩ | ⟨st,_,unique,_,_,length,_⟩
  · simp [empty]
  rw [length]
  have found := Array.mem_filter.mp (show st ∈ _ from unique.symm ▸
    (show st ∈ #[st] by simp))
  rw [t.sections] at found
  obtain ⟨i,hi,eq⟩ := Array.mem_map.mp found.1
  have kind := eq_of_beq found.2
  subst st
  have lt := Array.mem_range.mp hi
  rw [count] at lt
  simp only [Short.row, Relr.Elf.Format.readSection, Short.usual_number, Short.usual_address,
    ← Short.num_eq, Nat.mul_comm i 64] at kind ⊢
  exact table (List.all_eq_true.mp each i (List.mem_range.mpr lt)) kind

def sections (fs : List ObjectFile) := (fs.map (·.sections.size)).sum
def symbols (fs : List ObjectFile) := (fs.map (·.symbols.size)).sum
def volume (fs : List ObjectFile) := (fs.map (·.bytes.size)).sum

/-- Binding may change the contents of a file. Charge its counts against
one successful original read per occurrence, with no path uniqueness. -/
def Charged (disk : Files) (f : ObjectFile) : Prop :=
  ∃ b o, disk.read f.path = some b ∧ ObjectFile.read f.path b = .ok o ∧
    f.sections.size ≤ o.sections.size ∧
    f.symbols.size ≤ o.symbols.size ∧ f.bytes.size ≤ o.bytes.size

theorem aggregate {disk : Files} {fs : List ObjectFile}
    (direct : ∀ path ∈ fs.map (·.path), Direct disk path)
    (paid : ∀ f ∈ fs, Charged disk f) :
    sections fs ≤ fs.length * 64 ∧ symbols fs ≤ fs.length * 256 ∧
      volume fs ≤ fs.length * 1048576 := by
  induction fs with
  | nil => simp [sections,symbols,volume]
  | cons f fs ih =>
    obtain ⟨b,o,d,read,a,c,e⟩ := paid f (by simp)
    obtain ⟨_,_,diskRead,raw⟩ := (direct f.path (by simp)).read
    cases diskRead.symm.trans d
    have one := counts raw read
    have rest := ih (fun p hp => direct p (by simp [hp])) (fun g hg => paid g (by simp [hg]))
    simp only [sections,symbols,volume,List.map_cons,List.sum_cons,List.length_cons] at rest ⊢
    omega

/-- A separate allowance for appended files, including the empty suffix. -/
def Fits (added : List ObjectFile) : Prop :=
  sections added ≤ 65536 ∧ symbols added ≤ 65536

structure Budget (r : Resolved) : Prop where
  places : (Live.places r).length ≤ 4096 + 65536
  symbols : DriverDomainTotals.symbols r.files.toList ≤ 16384 + 65536

private theorem enumerate (r : Resolved) :
    (List.range r.files.size).map (fun i => r.files[i]!) = r.files.toList := by
  apply List.ext_getElem
  · simp
  · intro i _ h
    have lt : i < r.files.size := by simpa using h
    simp only [List.getElem_map,List.getElem_range,Array.getElem_toList,getElem!_pos r.files i lt]

theorem places (r : Resolved) : (Live.places r).length = sections r.files.toList := by
  unfold Live.places sections
  rw [List.length_flatMap, ← enumerate r]
  simp only [List.map_map,Function.comp_def,List.length_map,List.length_range]

theorem bytes (p : Selection) : DriverInputBounds.bytes p = volume p.link.source.files.toList := by
  unfold DriverInputBounds.bytes volume
  rw [← enumerate p.link.source,List.map_map]
  rfl

/-- The prefix is in occurrence order. Equal paths use separate slots.
The bounds account for every header, even when selection drops it. -/
theorem budget {disk : Files} {fs added : List ObjectFile} {r : Resolved}
    (few : fs.length ≤ 64) (direct : ∀ path ∈ fs.map (·.path), Direct disk path)
    (paid : ∀ f ∈ fs, Charged disk f) (append : r.files.toList = fs ++ added)
    (fits : Fits added) : Budget r := by
  obtain ⟨a,b,_⟩ := aggregate direct paid
  obtain ⟨c,d⟩ := fits
  constructor
  · rw [places,append]
    simp only [sections,List.map_append,List.sum_append] at a c ⊢
    omega
  · rw [append]
    simp only [symbols,List.map_append,List.sum_append] at b d ⊢
    omega

theorem domain {disk : Files} {args : List String} {r : Resolved}
    (onDisk : Domain disk args)
    (source : ∀ strip paths, args = argv strip paths → paths ≠ [] →
      ∃ fs added, fs.map (·.path) = paths ∧ r.files.toList = fs ++ added ∧
        (∀ f ∈ fs, Charged disk f) ∧ Fits added) :
    Budget r := by
  obtain ⟨strip,paths,eq,ne,few,direct⟩ := onDisk
  obtain ⟨fs,added,rfl,append,paid,fits⟩ := source strip paths eq ne
  exact budget (by simpa using few) direct paid append fits

private theorem pairLength {xs ys : List Atom} (h : Choosing.Pairs Fitted xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Use the actual sublist from collection, so no extra distinctness
assumption about selected atom keys is needed. -/
theorem atomCount {disk : Files} {args : List String} {p : Selection}
    (ask : AsksSystemFor inv disk args p) :
    p.atoms.size ≤ (Live.places p.link.source).length := by
  obtain ⟨_,_,run,_⟩ := ask
  unfold System.program at run
  obtain ⟨_,_,run⟩ := System.snap_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨_,_⟩,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨last,atoms⟩,ok,run⟩ := CoreLink.bind_ok.mp run
  cases run
  obtain ⟨out,pairs,sel⟩ := gather_sections (trim_exact ok).1
  change atoms.toArray.size ≤ (Live.places last.link.source).length
  rw [List.size_toArray, ← pairLength pairs, List.length_map]
  simpa only [List.length_map] using sel.order.length_le

variable {disk : Files} {args : List String} {p : Selection}

theorem combined (ask : AsksSystemFor inv disk args p) (h : Budget p.link.source) :
    p.atoms.size + (Live.places p.link.source).length +
      symbols p.link.source.files.toList < 2^32 := by
  have := atomCount ask
  obtain ⟨_,_⟩ := h
  omega

/-- Full 64-path profile. Its 64 MiB maximum exceeds the 16 MiB shortcut
in DriverInputBounds.bounds. Charge the actual parts count instead. -/
theorem layout (ask : AsksSystemFor inv disk args p) (h : Budget p.link.source)
    (regular : DriverInputBounds.Regular p (2^21) (2^20))
    (kept : Section → Bool) (still : Bool) (extras : List Extra) (names : List String)
    (few : extras.length ≤ 4) (small : ∀ e ∈ extras, e.size ≤ 4096 ∧ e.align ≤ 4096)
    (used : names.length ≤ symbols p.link.source.files.toList + 65536) :
    let x := LayoutInput.of p kept still extras names
    x.load < 2^40 ∧ x.parts.length + x.extras.length + x.names.length < 2^31 := by
  have cost := (DriverInputBounds.parts regular kept).2
  have n := Nat.le_trans (atomCount ask) h.places
  have count : (placed p kept).length ≤ (List.range p.atoms.size).length :=
    List.length_filter_le _ _
  rw [List.length_range] at count
  have syms := h.symbols
  have tables : (extras.map fun e => e.size + e.align).sum ≤ extras.length * 8192 := by
    clear few
    induction extras with
    | nil => simp
    | cons e es ih =>
      have := ih (fun x m => small x (by simp [m]))
      have := small e (by simp)
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  simp only [LayoutInput.load,LayoutInput.of,List.map_map,Function.comp_def,List.length_map]
  omega

/-- For shorter inputs discharge the original byte premise as well.
Each occurrence costs at most one MiB, leaving the rest for additions. -/
theorem total {fs added : List ObjectFile} (append : p.link.source.files.toList = fs ++ added)
    (direct : ∀ path ∈ fs.map (·.path), Direct disk path)
    (paid : ∀ f ∈ fs, Charged disk f)
    (room : fs.length * 1048576 + volume added ≤ 2^24) :
    DriverInputBounds.bytes p ≤ 2^24 := by
  rw [bytes,append]
  have size := (aggregate direct paid).2.2
  simp only [volume,List.map_append,List.sum_append] at size room ⊢
  omega

#print axioms domain
#print axioms combined
#print axioms layout
#print axioms total
end LinkReference.Equivalence.DriverDomainTotals
