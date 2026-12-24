import CacheImage

/-! Stream 92: a relink cache reads back as it was written, and a damaged one is refused.

`Read d l` says what a link that opens a cache with the bytes `d` gets. `Image c d` says that `d` is the file for the
contents `c`. The two theorems at the end are the claim:

* `reads_back`: a link gets the contents of the file that was written.
* `damaged`: a link that opens any other bytes instead gets nothing that differs from these contents, except for
  the values in `Loose`. It may miss an input or its tables.

Limits, which are part of the statement:

* A checksum has 32 bits, so damage can go unnoticed. `Unforged` excludes this: where the bytes that a checksum covers have
  changed, the checksum in the file does not happen to fit them.
  This is acceptable since the claim is about damaged and stale caches. It says nothing about a forged one: whoever
  can write the file can also write checksums that fit.
* `Loose` lists what has no checksum, because each relink changes it in place: the hashes of the command, the output's
  identity and digest, the recording's name, the root of the repair state, the times of the inputs and one hint about
  speed. Stream 91 compares the first two with the command and the file on disk. A changed name finds no state beside
  the cache. A changed time makes the input look edited.
* Whether the contents still describe the files on disk is stream 91's question. Here, stale means a cache that
  another program wrote, whose tables this one could misread. `Ours` refuses it. -/
open Aeneas Aeneas.Std
namespace CacheClaims
open CacheImage

/-- What the cache keeps of one input. The tables are bytes here; their readers have theorems of their own. -/
structure Input where
  entry : Entry
  path : Bytes
  /-- Global symbols, COMDAT signatures and section lengths. -/
  names : List Bytes
  /-- The reach of its sections, and its merged fragments. -/
  rest : List Bytes
  /-- What a patch has to know of the last link. -/
  patch : Bytes

def Table.bytes (d : Bytes) (width : Nat) (t : Table) : Bytes := part d t.at_ (t.count * width)

/-- The bytes that an entry points to. `symbol` is the size of the record for a global symbol. -/
def input (symbol : Nat) (d : Bytes) (r : Entry) : Input :=
  ⟨r,Table.bytes d 1 r.path,[Table.bytes d symbol r.names,Table.bytes d symbol r.signatures,Table.bytes d 4 r.lengths],
    [Table.bytes d 1 r.reach,Table.bytes d 1 r.merged],Table.bytes d 1 r.patch⟩

/-- A table lies inside the file, at a multiple of `align`. -/
def Within (d : Bytes) (width align : Nat) (t : Table) : Prop := t.at_ + t.count * width ≤ d.length ∧ align ∣ t.at_

structure Bounded (symbol align : Nat) (d : Bytes) (r : Entry) : Prop where
  path : Within d 1 1 r.path
  names : Within d symbol align r.names
  signatures : Within d symbol align r.signatures
  lengths : Within d 4 4 r.lengths
  reach : Within d 1 8 r.reach
  merged : Within d 1 8 r.merged
  patch : Within d 1 8 r.patch

/-- What a link knows of an input after it opened the cache. The tables are only used if they fit their checksum. -/
structure Known where
  input : Input
  names : Bool
  tables : Bool
  patch : Bool

/-- Entry `i` as a link reads it: skipped if its checksum does not fit. -/
def RowRead (hash : Checksum) (symbol align : Nat) (d : Bytes) (i : Nat) (o : Option Known) : Prop :=
  ∃ r, Row (slot d i) r ∧ r.path.at_ + r.path.count ≤ d.length ∧
    if (keyCheck hash (slot d i) (Table.bytes d 1 r.path)).toNat = num (slot d i) 44 4 then
      Bounded symbol align d r ∧ ∃ k, o = some k ∧ k.input = input symbol d r ∧
        (k.names ↔ (namesCheck hash k.input.names).toNat = num (slot d i) 100 4) ∧
        (k.tables ↔ (tableCheck hash (keys d) k.input.names k.input.rest).toNat = num (slot d i) 68 4) ∧
        (k.patch ↔ (hash k.input.patch).toNat = num (slot d i) 84 4)
    else o = none

/-- What a link gets from the cache. Notes that do not fit their checksum are withheld: they prove nothing. -/
structure Loaded where
  header : Header
  keys : Bytes
  notes : Bytes
  inputs : List (Option Known)

def notesOf (d : Bytes) (h : Header) : Bytes := part d h.notesAt h.notesLength

/-- The link opens the bytes `d` and gets `l`. -/
structure Read (hash : Checksum) (exe symbol align : Nat) (d : Bytes) (l : Loaded) : Prop where
  ours : Ours exe symbol d d.length
  sealed_ : (headerCheck hash d).toNat = num d 60 4
  holds : Holds d l.header
  room : entryAt l.header.count ≤ d.length
  keys : l.keys = keys d
  notes : l.notes = if l.header.notesAt + l.header.notesLength ≤ d.length ∧ (hash (notesOf d l.header)).toNat = num d 40 4 then
      notesOf d l.header else []
  count : l.inputs.length = l.header.count
  inputs : ∀ i o, l.inputs[i]? = some o → RowRead hash symbol align d i o

/-! ### The writer -/

/-- What a full link keeps. -/
structure Contents where
  header : Header
  keys : Bytes
  notes : Bytes
  inputs : List Input

/-- `d` is the file for the contents `c`: every value is in its place, and every checksum fits. -/
structure Image (hash : Checksum) (exe symbol align : Nat) (c : Contents) (d : Bytes) : Prop where
  ours : Ours exe symbol d d.length
  sealed_ : (headerCheck hash d).toNat = num d 60 4
  holds : Holds d c.header
  room : entryAt c.header.count ≤ d.length
  keys : keys d = c.keys
  notes : notesOf d c.header = c.notes ∧ c.header.notesAt + c.header.notesLength ≤ d.length ∧ (hash c.notes).toNat = num d 40 4
  count : c.inputs.length = c.header.count
  inputs : ∀ i x, c.inputs[i]? = some x → Row (slot d i) x.entry ∧ input symbol d x.entry = x ∧ Bounded symbol align d x.entry ∧
    (keyCheck hash (slot d i) x.path).toNat = num (slot d i) 44 4 ∧
    (namesCheck hash x.names).toNat = num (slot d i) 100 4 ∧
    (tableCheck hash c.keys x.names x.rest).toNat = num (slot d i) 68 4 ∧ (hash x.patch).toNat = num (slot d i) 84 4

/-- Everything is there and fits. -/
def whole (c : Contents) : Loaded := ⟨c.header,c.keys,c.notes,c.inputs.map fun x => some ⟨x,true,true,true⟩⟩

variable {hash : Checksum} {exe symbol align : Nat}

/-- **What was written reads back.** -/
theorem reads_back {c : Contents} {d : Bytes} (w : Image hash exe symbol align c d) : Read hash exe symbol align d (whole c) := by
  refine ⟨w.ours,w.sealed_,w.holds,w.room,w.keys.symm,?_,by simpa [whole] using w.count,?_⟩
  · have := w.notes
    exact (Eq.trans (ite_eq_left ⟨this.2.1,by rw [show (whole c).header = c.header from rfl,this.1]; exact this.2.2⟩) this.1).symm
  intro i o at_
  simp only [whole,List.getElem?_map,Option.map_eq_some_iff] at at_
  obtain ⟨x,at_,rfl⟩ := at_
  obtain ⟨row,same,inside,key,names,tables,patch⟩ := w.inputs i x at_
  have path : Table.bytes d 1 x.entry.path = x.path := congrArg Input.path same
  refine ⟨x.entry,row,by simpa using inside.path.1,?_⟩
  rw [path,ite_eq_left key]
  exact ⟨inside,_,rfl,same.symm,by simpa using names,by rw [w.keys]; simpa using tables,by simpa using patch⟩

/-! ### Damage -/

/-- The values that no checksum covers. -/
structure Loose where
  generation : Bytes
  root : Bytes
  state : Nat
  strict : Nat
  rename : Nat
  output : List Nat
  digest : Option Digest
  recent : Bool

def loose (h : Header) : Loose := ⟨h.generation,h.root,h.state,h.strict,h.rename,h.output,h.digest,h.recent⟩
def Header.with (h : Header) (l : Loose) : Header :=
  { h with generation := l.generation, root := l.root, state := l.state, strict := l.strict, rename := l.rename,
           output := l.output, digest := l.digest, recent := l.recent }
/-- An entry with other times. -/
def Entry.timed (r : Entry) (stamp mtime : Nat) : Entry := { r with stamp := stamp, mtime := mtime }

/-- No checksum in `d` fits bytes that differ from the ones that it was computed for. `c` is what was written. -/
structure Unforged (hash : Checksum) (symbol : Nat) (c : Contents) (w d : Bytes) : Prop where
  header : (headerCheck hash d).toNat = num d 60 4 → fixed d = fixed w
  notes : ∀ a n, part w a n = c.notes → (hash (part d a n)).toNat = num d 40 4 → part d a n = c.notes
  key : ∀ i x r, c.inputs[i]? = some x → Row (slot d i) r →
    (keyCheck hash (slot d i) (Table.bytes d 1 r.path)).toNat = num (slot d i) 44 4 →
      masked (slot d i) = masked (slot w i) ∧ Table.bytes d 1 r.path = x.path
  names : ∀ i x l, c.inputs[i]? = some x → (namesCheck hash l).toNat = num (slot d i) 100 4 →
    l.map List.length = x.names.map List.length → l = x.names
  tables : ∀ i x l m, c.inputs[i]? = some x → (tableCheck hash c.keys l m).toNat = num (slot d i) 68 4 →
    l.map List.length = x.names.map List.length → m.map List.length = x.rest.map List.length → l = x.names ∧ m = x.rest
  patch : ∀ i x b, c.inputs[i]? = some x → (hash b).toNat = num (slot d i) 84 4 → b.length = x.patch.length → b = x.patch

/-- What a link may know of an input that was written as `x`: nothing, or the same entry with other times. Its tables
either are the ones written, or are known to be damaged. -/
def Agrees (x : Input) : Option Known → Prop
  | none => True
  | some k => (∃ stamp mtime, k.input.entry = Entry.timed x.entry stamp mtime) ∧ k.input.path = x.path ∧
      (k.names = true → k.input.names = x.names) ∧ (k.tables = true → k.input.names = x.names ∧ k.input.rest = x.rest) ∧
      (k.patch = true → k.input.patch = x.patch)

private theorem fixed_eq {d w : Bytes} (h : fixed d = fixed w) :
    part d 0 32 = part w 0 32 ∧ part d 64 38 = part w 64 38 ∧ part d 103 9 = part w 103 9 ∧ keys d = keys w := by
  simpa [fixed,keys] using h

private theorem num_of {d e : Bytes} {a n b m : Nat} (same : part d a n = part e a n) (lo : a ≤ b) (hi : b + m ≤ a + n) :
    num d b m = num e b m := congrArg Stub.unsigned (part_of same lo hi)

private theorem header_agrees {d w : Bytes} {h k : Header} (same : fixed d = fixed w) (x : Holds w h) (y : Holds d k) :
    k = Header.with h (loose k) := by
  obtain ⟨a,b,c,_⟩ := fixed_eq same
  have f : ∀ i, 103 ≤ i → i < 112 → flag d i = flag w i := fun i lo hi => by simp only [flag,num_of c lo (by omega : i + 1 ≤ 103 + 9)]
  have g : ∀ i, 64 ≤ i → i < 102 → flag d i = flag w i := fun i lo hi => by simp only [flag,num_of b lo (by omega : i + 1 ≤ 64 + 38)]
  cases h; cases k
  simp only [Header.with,loose,Header.mk.injEq,true_and]
  have e1 := num_of a (by omega : 0 ≤ 16) (by omega : 16 + 8 ≤ 0 + 32)
  have e2 := num_of b (by omega : 64 ≤ 64) (by omega : 64 + 8 ≤ 64 + 38)
  have e3 := num_of b (by omega : 64 ≤ 72) (by omega : 72 + 8 ≤ 64 + 38)
  have e4 := num_of b (by omega : 64 ≤ 80) (by omega : 80 + 8 ≤ 64 + 38)
  have e5 := num_of b (by omega : 64 ≤ 88) (by omega : 88 + 8 ≤ 64 + 38)
  have e6 := num_of b (by omega : 64 ≤ 96) (by omega : 96 + 4 ≤ 64 + 38)
  have e7 := num_of b (by omega : 64 ≤ 100) (by omega : 100 + 1 ≤ 64 + 38)
  exact ⟨y.count.symm.trans (e1.trans x.count),y.churn.symm.trans (e2.trans x.churn),y.notesAt.symm.trans (e3.trans x.notesAt),
    y.notesLength.symm.trans (e4.trans x.notesLength),y.idAt.symm.trans (e5.trans x.idAt),y.idLength.symm.trans (e6.trans x.idLength),
    y.idKind.symm.trans (e7.trans x.idKind),y.incremental.symm.trans ((g 101 (by omega) (by omega)).trans x.incremental),
    y.sizes.symm.trans ((f 103 (by omega) (by omega)).trans x.sizes)⟩

private theorem slot_part {b c : Bytes} (len : b.length = 152) (len' : c.length = 152) (same : masked b = masked c) :
    part b 0 12 = part c 0 12 ∧ part b 16 8 = part c 16 8 ∧ part b 32 12 = part c 32 12 ∧ part b 48 36 = part c 48 36 ∧
      part b 88 64 = part c 88 64 := by
  have p : ∀ k m, ((k + m ≤ 12 ∨ 16 ≤ k) ∧ (k + m ≤ 24 ∨ 32 ≤ k) ∧ (k + m ≤ 44 ∨ 48 ≤ k) ∧ (k + m ≤ 84 ∨ 88 ≤ k)) → part b k m = part c k m :=
    fun k m apart => by rw [← part_masked b k m len apart,same,part_masked c k m len' apart]
  exact ⟨p _ _ (by omega),p _ _ (by omega),p _ _ (by omega),p _ _ (by omega),p _ _ (by omega)⟩

private theorem entry_agrees {b c : Bytes} {r s : Entry} (len : b.length = 152) (len' : c.length = 152) (same : masked b = masked c)
    (x : Row b r) (y : Row c s) : r = Entry.timed s r.stamp r.mtime := by
  obtain ⟨a,e,f,g,h⟩ := slot_part len len' same
  cases r; cases s
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩ := x
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14⟩ := y
  simp only [Entry.timed,Entry.mk.injEq,true_and] at *
  rw [num_of a (by omega) (by omega : 0 + 8 ≤ 0 + 12),num_of a (by omega) (by omega : 8 + 4 ≤ 0 + 12)] at a1
  rw [num_of e (by omega) (by omega : 16 + 8 ≤ 16 + 8)] at a3
  rw [num_of f (by omega) (by omega : 32 + 4 ≤ 32 + 12)] at a5
  rw [num_of f (by omega) (by omega : 36 + 4 ≤ 32 + 12)] at a6
  rw [num_of f (by omega) (by omega : 40 + 4 ≤ 32 + 12)] at a7
  rw [num_of g (by omega) (by omega : 48 + 8 ≤ 48 + 36),num_of g (by omega) (by omega : 64 + 4 ≤ 48 + 36)] at a8
  rw [num_of g (by omega) (by omega : 56 + 8 ≤ 48 + 36)] at a9
  rw [num_of g (by omega) (by omega : 72 + 8 ≤ 48 + 36),num_of g (by omega) (by omega : 80 + 4 ≤ 48 + 36)] at a10
  rw [num_of h (by omega) (by omega : 88 + 8 ≤ 88 + 64),num_of h (by omega) (by omega : 96 + 4 ≤ 88 + 64)] at a11
  rw [num_of h (by omega) (by omega : 104 + 8 ≤ 88 + 64),num_of h (by omega) (by omega : 112 + 4 ≤ 88 + 64)] at a12
  rw [num_of h (by omega) (by omega : 120 + 8 ≤ 88 + 64),num_of h (by omega) (by omega : 128 + 4 ≤ 88 + 64)] at a13
  rw [num_of h (by omega) (by omega : 136 + 8 ≤ 88 + 64),num_of h (by omega) (by omega : 144 + 4 ≤ 88 + 64)] at a14
  exact ⟨a1.symm.trans b1,a3.symm.trans b3,a5.symm.trans b5,a6.symm.trans b6,a7.symm.trans b7,a9.symm.trans b9,a8.symm.trans b8,a10.symm.trans b10,
    a11.symm.trans b11,a12.symm.trans b12,a13.symm.trans b13,a14.symm.trans b14⟩

private theorem table_length {d : Bytes} {width align : Nat} {t : Table} (h : Within d width align t) :
    (Table.bytes d width t).length = t.count * width := part_length _ _ _ h.1

/-- **Other bytes are refused, or nothing in the answer that a checksum covers differs from what was written.** -/
theorem damaged {c : Contents} {w d : Bytes} {l : Loaded} (image : Image hash exe symbol align c w)
    (read : Read hash exe symbol align d l) (clean : Unforged hash symbol c w d) :
    l.header = Header.with c.header (loose l.header) ∧ l.keys = c.keys ∧ (l.notes = c.notes ∨ l.notes = []) ∧
      l.inputs.length = c.inputs.length ∧ ∀ (i : Nat) (x : Input) (o : Option Known), c.inputs[i]? = some x → l.inputs[i]? = some o → Agrees x o := by
  have same := clean.header read.sealed_
  have head := header_agrees same image.holds read.holds
  have keysSame : keys d = c.keys := (fixed_eq same).2.2.2.trans image.keys
  have count : l.header.count = c.header.count := by rw [head]; rfl
  have at_ : l.header.notesAt = c.header.notesAt := by rw [head]; rfl
  have length : l.header.notesLength = c.header.notesLength := by rw [head]; rfl
  refine ⟨head,read.keys.trans keysSame,?_,by rw [read.count,count,image.count],?_⟩
  · have given := read.notes
    split_ifs at given with fits
    · refine .inl (given.trans ?_)
      exact clean.notes _ _ (by rw [at_,length]; exact image.notes.1) fits.2
    · exact .inr given
  · intro i x o known asked
    obtain ⟨r,row,_,rest⟩ := read.inputs i o asked
    obtain ⟨row',content,bounded',_⟩ := image.inputs i x known
    split_ifs at rest with fits
    · obtain ⟨bounded,k,rfl,is,names,tables,patch⟩ := rest
      have here : i < c.header.count := by rw [← image.count]; exact (List.getElem?_eq_some_iff.mp known).1
      have reach : entryAt i + entryLength ≤ entryAt c.header.count := by simp only [entryAt,entryLength]; omega
      have room := read.room
      have room' := image.room
      rw [count] at room
      have len : (slot d i).length = 152 := part_length _ _ _ (by omega)
      have len' : (slot w i).length = 152 := part_length _ _ _ (by omega)
      obtain ⟨mask,path⟩ := clean.key i x r known row fits
      have entry := entry_agrees len len' mask row row'
      have eq : ∀ (get : Entry → Table), (∀ s a b, get (Entry.timed s a b) = get s) → get r = get x.entry := fun get h => by rw [entry,h]
      have sizes : ∀ (get : Entry → Table) (width al al' : Nat), (∀ s a b, get (Entry.timed s a b) = get s) → Within d width al (get r) →
          Within w width al' (get x.entry) → (Table.bytes d width (get r)).length = (Table.bytes w width (get x.entry)).length :=
        fun get width al al' h a b => by rw [table_length a,table_length b,eq get h]
      have namesLength : (input symbol d r).names.map List.length = x.names.map List.length := by
        rw [← content]
        simp only [input,List.map_cons,List.map_nil,sizes (·.names) _ _ _ (fun _ _ _ => rfl) bounded.names bounded'.names,
          sizes (·.signatures) _ _ _ (fun _ _ _ => rfl) bounded.signatures bounded'.signatures,
          sizes (·.lengths) _ _ _ (fun _ _ _ => rfl) bounded.lengths bounded'.lengths]
      have restLength : (input symbol d r).rest.map List.length = x.rest.map List.length := by
        rw [← content]
        simp only [input,List.map_cons,List.map_nil,sizes (·.reach) _ _ _ (fun _ _ _ => rfl) bounded.reach bounded'.reach,
          sizes (·.merged) _ _ _ (fun _ _ _ => rfl) bounded.merged bounded'.merged]
      have patchLength : (input symbol d r).patch.length = x.patch.length := by
        rw [← content]
        exact sizes (·.patch) _ _ _ (fun _ _ _ => rfl) bounded.patch bounded'.patch
      rw [is] at names tables patch
      refine ⟨⟨r.stamp,r.mtime,by rw [is]; exact entry⟩,by rw [is]; exact path,fun yes => ?_,fun yes => ?_,fun yes => ?_⟩
      · rw [is]; exact clean.names i x _ known (names.mp yes) namesLength
      · rw [is]; exact clean.tables i x _ _ known (by rw [← keysSame]; exact tables.mp yes) namesLength restLength
      · rw [is]; exact clean.patch i x _ known (patch.mp yes) patchLength
    · subst rest; trivial

#print axioms reads_back
#print axioms damaged
end CacheClaims
