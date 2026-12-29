import MachoLinkImageHeader
import MachoLinkTables

/-! Load commands as bytes, and what the reader of images makes of them. See clanker-docs/macho-link-claim.md.

`Load` has the commands of an ordinary image for dyld with their numbers. `header_reads` says that a file that starts with a Mach header and
the bytes of such commands is read as exactly those. So whoever writes them only has to show which bytes it writes. -/
namespace MachoLink.Loads
open CoreLink Tables Image

/-- Numbers with their widths in bytes. -/
def fields (l : List (Nat × Nat)) : List UInt8 := l.flatMap fun (n,v) => Tables.le n v

/-- The bytes that they take. -/
def widths (l : List (Nat × Nat)) : Nat := (l.map (·.1)).sum

theorem fields_length : ∀ l, (fields l).length = widths l
  | [] => rfl
  | (n,v) :: l => by
    have := fields_length l
    simp only [fields,widths,List.flatMap_cons,List.length_append,le_length,List.map_cons,List.sum_cons] at *
    omega

/-- The number `v` of `n` bytes is `o` bytes from the start. -/
def Lies : List (Nat × Nat) → Nat → Nat → Nat → Prop
  | [], _, _, _ => False
  | (w,x) :: l, o, n, v => (o = 0 ∧ w = n ∧ x = v) ∨ (w ≤ o ∧ Lies l (o-w) n v)

/-- Each number can be read back. -/
theorem read {b : ByteArray} : ∀ {l : List (Nat × Nat)} {m : List UInt8} {p o n v : Nat}, Holds b p (fields l ++ m) → Lies l o n v → v < 256^n →
    field b (p+o) n = .ok v
  | (w,x) :: l, m, p, o, n, v, h, lies, fit => by
    have h : Holds b p (Tables.le w x ++ (fields l ++ m)) := by simpa [fields] using h
    obtain ⟨first,rest⟩ := holds_append.mp h
    rcases lies with ⟨rfl,rfl,rfl⟩ | ⟨past,lies⟩
    · exact field_le first fit
    · rw [le_length] at rest
      have := read rest lies fit
      rwa [show p+w+(o-w) = p+o by omega] at this

/-- The bytes behind a name in a command of `size` bytes. -/
def padded (head : List UInt8) (name : List UInt8) (size : Nat) : List UInt8 :=
  head ++ name ++ List.replicate (size-head.length-name.length) 0

/-- A command's size with a name behind `head` bytes, a zero, and zeros up to a multiple of eight. -/
def room (head n : Nat) : Nat := (head+n+1+7)/8*8

private theorem string_go {b : ByteArray} : ∀ (l : List UInt8) (n p : Nat) (out : List UInt8), Holds b p (l ++ [0]) → (∀ c ∈ l, c ≠ 0) →
    l.length < n → string.go b n p out = .ok (out.reverse ++ l,p+l.length+1)
  | [], n+1, p, out, h, _, _ => by
    have at_ := holds_getElem h 0 (by simp)
    have : b.get! p = 0 := by
      have inside : p < b.data.size := h.1
      rw [ByteArray.get!,getElem!_pos b.data p inside]
      simpa using at_
    simp [string.go,show p < b.size from h.1,this]
  | c :: l, n+1, p, out, h, clean, big => by
    have at_ := holds_getElem h 0 (by simp)
    have here : b.get! p = c := by
      have inside : p < b.data.size := h.1
      rw [ByteArray.get!,getElem!_pos b.data p inside]
      simpa using at_
    have go := string_go l n (p+1) (c :: out) h.2.2 (fun x hx => clean x (List.mem_cons_of_mem _ hx)) (by simpa using big)
    rw [string.go]
    simp only [show p < b.size from h.1,ite_true,here,beq_iff_eq,clean c (List.mem_cons_self ..),ite_false,go,List.reverse_cons,List.append_assoc,
      List.length_cons,List.cons_append,List.nil_append]
    simp [Nat.add_assoc,Nat.add_comm 1]

/-- A name with a zero behind it. -/
theorem name_read {b : ByteArray} {p stop : Nat} {l : List UInt8} (h : Holds b p (l ++ [0])) (clean : ∀ c ∈ l, c ≠ 0) (fits : p+l.length < stop) :
    Image.name b stop p = .ok (Image.letters l) := by
  have go := string_go l (stop-p) p [] h clean (by omega)
  simp only [Image.name,Image.string,go]
  rfl

/-- A name in a fixed field, up to its first zero. -/
def titled (l : List UInt8) : String := Image.letters (l.takeWhile (· != 0))

private theorem byte_at {b : ByteArray} {p : Nat} {c : UInt8} {l : List UInt8} (h : Holds b p (c :: l)) : b.get! p = c := by
  have at_ := holds_getElem h 0 (by simp)
  have inside : p < b.data.size := h.1
  rw [ByteArray.get!,getElem!_pos b.data p inside]
  simpa using at_

private theorem zero_at {b : ByteArray} : ∀ {l : List UInt8} {p : Nat}, Holds b p l →
    findZero b p (p+l.length) = p+(l.takeWhile (· != 0)).length
  | [], p, _ => by rw [findZero]; simp
  | c :: l, p, h => by
    rw [findZero]
    simp only [byte_at h,show p < p+(c :: l).length by simp,ite_true,beq_iff_eq]
    by_cases z : c = 0
    · simp [z]
    · have rest := zero_at h.2.2
      rw [show p+1+l.length = p+(c :: l).length by simp; omega] at rest
      simp only [z,ite_false,rest]
      simp [z]; omega

theorem text_read {b : ByteArray} {p n : Nat} {l : List UInt8} (h : Holds b p l) (n_ : l.length = n) : text b p n = titled l := by
  subst n_
  have end_ := h.end
  rw [text,show min b.size (p+l.length) = p+l.length by omega,zero_at h]
  have cut : l = l.takeWhile (· != 0) ++ l.dropWhile (· != 0) := (List.takeWhile_append_dropWhile ..).symm
  rw [cut] at h
  have := slice_holds (holds_append.mp h).1
  have got := (slice_ok this).2
  rw [← got]
  rfl

/-! ## The commands -/

/-- A segment, with its name in 16 bytes. -/
structure Segment where
  title : List UInt8
  address : Nat
  size : Nat
  offset : Nat
  stored : Nat
  maximum : Nat
  protection : Nat
  flags : Nat

/-- A section of it. -/
structure Row where
  name : List UInt8
  segment : List UInt8
  address : Nat
  size : Nat
  offset : Nat
  /-- The exponent of the alignment. -/
  align : Nat
  flags : Nat
  reserved1 : Nat
  reserved2 : Nat

inductive Load where
  | segment (s : Segment) (rows : List Row)
  /-- A table in `__LINKEDIT`, by the number of its command. -/
  | table (code offset size : Nat)
  /-- LC_DYLD_INFO_ONLY: the place and size of five tables. -/
  | info (rebase bind weak lazy exports : Nat × Nat)
  /-- LC_SYMTAB: rows and their number, then names and their size. -/
  | symbols (rows count names size : Nat)
  /-- LC_DYSYMTAB: the first and the number of local symbols, definitions and imports, and the indirect symbols. -/
  | kinds (locals definitions imports indirect : Nat × Nat)
  | install (name : List UInt8) (current compatibility : Nat)
  | library (loading : Loading) (name : List UInt8) (current compatibility : Nat)
  | loader (name : List UInt8)
  | runpath (name : List UInt8)
  | uuid (bytes : List UInt8)
  | platform (id minimum sdk : Nat)
  /-- What images for old systems have in place of that. -/
  | old (id minimum sdk : Nat)
  | source (version : Nat)
  /-- LC_MAIN: the entry point from the header, and the stack's size. -/
  | main (offset stack : Nat)

def loadingCode : Loading → Nat
  | .regular => 0xc
  | .weak => 0x80000018
  | .reexport => 0x8000001f
  | .lazy => 0x20
  | .upward => 0x80000023

/-- LC_VERSION_MIN_*. -/
def oldCode (id : Nat) : Nat := if id = 1 then 0x24 else if id = 2 then 0x25 else if id = 3 then 0x2f else 0x30

def Row.bytes (r : Row) : List UInt8 :=
  r.name ++ r.segment ++ fields [(8,r.address),(8,r.size),(4,r.offset),(4,r.align),(4,0),(4,0),(4,r.flags),(4,r.reserved1),(4,r.reserved2),(4,0)]

/-- A command with a name at its end. -/
def named (code : Nat) (rest : List (Nat × Nat)) (name : List UInt8) : List UInt8 :=
  let head := 12+widths rest
  let size := room head name.length
  fields ([(4,code),(4,size),(4,head)] ++ rest) ++ name ++ List.replicate (size-head-name.length) 0

def Load.bytes : Load → List UInt8
  | .segment s rows => fields [(4,0x19),(4,72+80*rows.length)] ++ s.title ++ fields [(8,s.address),(8,s.size),(8,s.offset),(8,s.stored),
      (4,s.maximum),(4,s.protection),(4,rows.length),(4,s.flags)] ++ rows.flatMap Row.bytes
  | .table code offset size => fields [(4,code),(4,16),(4,offset),(4,size)]
  | .info a b c d e => fields [(4,0x80000022),(4,48),(4,a.1),(4,a.2),(4,b.1),(4,b.2),(4,c.1),(4,c.2),(4,d.1),(4,d.2),(4,e.1),(4,e.2)]
  | .symbols rows count names size => fields [(4,2),(4,24),(4,rows),(4,count),(4,names),(4,size)]
  | .kinds a b c d => fields [(4,0xb),(4,80),(4,a.1),(4,a.2),(4,b.1),(4,b.2),(4,c.1),(4,c.2),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,d.1),(4,d.2),
      (4,0),(4,0),(4,0),(4,0)]
  | .install name current compatibility => named 0xd [(4,1),(4,current),(4,compatibility)] name
  | .library loading name current compatibility => named (loadingCode loading) [(4,2),(4,current),(4,compatibility)] name
  | .loader name => named 0xe [] name
  | .runpath name => named 0x8000001c [] name
  | .uuid bytes => fields [(4,0x1b),(4,24)] ++ bytes
  | .platform id minimum sdk => fields [(4,0x32),(4,24),(4,id),(4,minimum),(4,sdk),(4,0)]
  | .old id minimum sdk => fields [(4,oldCode id),(4,16),(4,minimum),(4,sdk)]
  | .source version => fields [(4,0x2a),(4,16),(8,version)]
  | .main offset stack => fields [(4,0x80000028),(4,24),(8,offset),(8,stack)]

def Load.code : Load → Nat
  | .segment .. => 0x19
  | .table code .. => code
  | .info .. => 0x80000022
  | .symbols .. => 2
  | .kinds .. => 0xb
  | .install .. => 0xd
  | .library loading .. => loadingCode loading
  | .loader _ => 0xe
  | .runpath _ => 0x8000001c
  | .uuid _ => 0x1b
  | .platform .. => 0x32
  | .old id .. => oldCode id
  | .source _ => 0x2a
  | .main .. => 0x80000028

/-! ## What they say -/

def Segment.view (s : Segment) : MachoLink.Segment where
  region := ⟨titled s.title,s.address,s.size,s.offset,s.stored,bit s.protection 0,bit s.protection 1,bit s.protection 2⟩
  maximum := s.maximum
  flags := s.flags

def Row.view (r : Row) : OutputSection :=
  ⟨titled r.segment,titled r.name,r.address,r.size,r.offset,2^r.align,r.flags,r.reserved1,r.reserved2⟩

/-- The tables of commands that have a table each. -/
def tableName (code : Nat) : String :=
  if code = 0x80000034 then "chained fixups" else if code = 0x80000033 then "exports" else if code = 0x26 then "function starts"
  else if code = 0x29 then "data in code" else "code signature"

/-- A draft with a table, unless that is empty. -/
def put (d : Draft) (t : Table) : Draft := (d.table t).1

/-- The table, unless it is empty. -/
def kept (t : Table) : Option Table := if t.size == 0 then none else some t

/-- What a command adds to the reader's draft. -/
def Load.add (d : Draft) : Load → Draft
  | .segment s rows => { d with view.segments := d.view.segments.push s.view, view.sections := d.view.sections ++ (rows.map Row.view).toArray }
  | .table code offset size =>
    let t : Table := ⟨tableName code,offset,size⟩
    let d := put d t
    if code = 0x80000034 then { d with sources.chains := kept t } else if code = 0x80000033 then { d with sources.exports := kept t } else d
  | .info a b c l e =>
    let tables : List Table := [⟨"rebase",a.1,a.2⟩,⟨"bind",b.1,b.2⟩,⟨"weak bind",c.1,c.2⟩,⟨"lazy bind",l.1,l.2⟩,⟨"exports",e.1,e.2⟩]
    let d := tables.foldl put d
    { d with sources := { d.sources with rebase := kept ⟨"rebase",a.1,a.2⟩, bind := kept ⟨"bind",b.1,b.2⟩, weak := kept ⟨"weak bind",c.1,c.2⟩,
                                         lazy := kept ⟨"lazy bind",l.1,l.2⟩, exports := kept ⟨"exports",e.1,e.2⟩ } }
  | .symbols rows count names size =>
    let d := put (put d ⟨"symbols",rows,16*count⟩) ⟨"names",names,size⟩
    { d with sources.symtab := some (rows,count,names,size) }
  | .kinds a b c i =>
    let d := put d ⟨"indirect symbols",i.1,4*i.2⟩
    { d with sources.dysymtab := some #[a.1,a.2,b.1,b.2,c.1,c.2,0,0,0,0,0,0,i.1,i.2,0,0,0,0] }
  | .install name current compatibility => { d with view.install := some ⟨Image.letters name,.regular,current,compatibility⟩ }
  | .library loading name current compatibility =>
    { d with view.dependencies := d.view.dependencies.push ⟨Image.letters name,loading,current,compatibility⟩ }
  | .loader name => { d with view.loader := some (Image.letters name) }
  | .runpath name => { d with view.runpaths := d.view.runpaths ++ [Image.letters name] }
  | .uuid bytes => { d with view.uuid := some (Tables.file bytes) }
  | .platform id minimum sdk | .old id minimum sdk => { d with view.platforms := d.view.platforms ++ [⟨id,minimum,sdk⟩] }
  | .source _ => d
  | .main offset stack => { d with view.entry := some (.main offset stack) }

/-- The numbers fit their fields. -/
def Small (l : List (Nat × Nat)) : Prop := ∀ x ∈ l, x.2 < 256^x.1

/-- A name that can be stored, in a command whose size can. -/
def Clean (name : List UInt8) : Prop := (∀ c ∈ name, c ≠ 0) ∧ name.length+40 < 2^32

/-- No command so far has fixups. -/
def Free (s : Sources) : Prop := s.chains = none ∧ s.rebase = none ∧ s.bind = none ∧ s.weak = none ∧ s.lazy = none

/-- Whether the reader takes a command after those that made `d`. -/
def Load.Ready (d : Draft) : Load → Prop
  | .segment s rows => s.title.length = 16 ∧ Small [(8,s.address),(8,s.size),(8,s.offset),(8,s.stored),(4,s.maximum),(4,s.protection),
      (4,72+80*rows.length),(4,s.flags)] ∧ ∀ r ∈ rows, r.name.length = 16 ∧ r.segment.length = 16 ∧ titled r.segment = titled s.title ∧ r.align < 64 ∧
        Small [(8,r.address),(8,r.size),(4,r.offset),(4,r.flags),(4,r.reserved1),(4,r.reserved2)]
  | .table code offset size => Small [(4,offset),(4,size)] ∧ (code = 0x26 ∨ code = 0x29 ∨ code = 0x1d ∨
      code = 0x80000034 ∧ Free d.sources ∨
      code = 0x80000033 ∧ d.sources.exports = none)
  | .info a b c l e => Small [(4,a.1),(4,a.2),(4,b.1),(4,b.2),(4,c.1),(4,c.2),(4,l.1),(4,l.2),(4,e.1),(4,e.2)] ∧ Free d.sources ∧ d.sources.exports = none
  | .symbols rows count names size => Small [(4,rows),(4,count),(4,names),(4,size)] ∧ d.sources.symtab = none
  | .kinds a b c i => Small [(4,a.1),(4,a.2),(4,b.1),(4,b.2),(4,c.1),(4,c.2),(4,i.1),(4,i.2)] ∧ d.sources.dysymtab = none
  | .install name current compatibility => Clean name ∧ Small [(4,current),(4,compatibility)] ∧ d.view.install = none
  | .library _ name current compatibility => Clean name ∧ Small [(4,current),(4,compatibility)]
  | .loader name => Clean name ∧ d.view.loader = none
  | .runpath name => Clean name
  | .uuid bytes => bytes.length = 16 ∧ d.view.uuid = none
  | .platform id minimum sdk => Small [(4,id),(4,minimum),(4,sdk)] ∧ ∀ p ∈ d.view.platforms, p.id ≠ id
  | .old id minimum sdk => (id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4) ∧ Small [(4,minimum),(4,sdk)] ∧ ∀ p ∈ d.view.platforms, p.id ≠ id
  | .source _ => True
  | .main offset stack => Small [(8,offset),(8,stack)] ∧ d.view.entry = none

/-! ## Reading them back -/

private theorem run {x : α} {f : α → Result β} : (Except.ok x >>= f) = f x := rfl

private theorem met {p : Prop} [Decidable p] {m : String} (h : p) : require p m = .ok () := by simp [require,h]

private theorem yes {c : Bool} {m : String} (h : c = true) : require c m = .ok () := by simp [require,h]

private theorem pass {c : Bool} {m : String} {f : Unit → Result β} {r : Result β} (h : c = true) (go : f () = r) : (require c m >>= f) = r := by
  rw [yes h]; exact go

private theorem past {p : Prop} [Decidable p] {m : String} {f : Unit → Result β} {r : Result β} (h : p) (go : f () = r) :
    (require p m >>= f) = r := by
  rw [met h]; exact go

/-- Reading things one after another. -/
theorem each {f : Nat → Result β} {l : List β} (h : ∀ i (hi : i < l.length), f i = .ok l[i]) : (List.range l.length).mapM f = .ok l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have rest : (List.range l.length).mapM (f ∘ Nat.succ) = .ok l := ih fun i hi => h (i+1) (by simpa using hi)
    rw [List.length_cons,List.range_succ_eq_map,List.mapM_cons,h 0 (by simp),run,List.mapM_map]
    change ((List.range l.length).mapM (f ∘ Nat.succ) >>= fun x => pure (a :: x)) = _
    rw [rest,run]
    rfl

theorem parts_length {f : α → List UInt8} {n : Nat} : ∀ {l : List α}, (∀ x ∈ l, (f x).length = n) → (l.flatMap f).length = n*l.length
  | [], _ => rfl
  | a :: l, same => by
    simp only [List.flatMap_cons,List.length_append,List.length_cons,same a (by simp),parts_length fun x hx => same x (List.mem_cons_of_mem _ hx),
      Nat.mul_succ]
    omega

/-- Parts of the same size, one after another. -/
theorem holds_parts {b : ByteArray} {f : α → List UInt8} {n : Nat} : ∀ {l : List α} {p : Nat}, Holds b p (l.flatMap f) → (∀ x ∈ l, (f x).length = n) →
    ∀ i (hi : i < l.length), Holds b (p+n*i) (f l[i])
  | a :: l, p, h, same, 0, _ => by simpa using (holds_append.mp (by simpa using h)).1
  | a :: l, p, h, same, i+1, hi => by
    have rest := (holds_append.mp (show Holds b p (f a ++ l.flatMap f) by simpa using h)).2
    rw [same a (by simp)] at rest
    have := holds_parts rest (fun x hx => same x (by simp [hx])) i (by simpa using hi)
    rw [Nat.mul_succ,show p+(n*i+n) = p+n+n*i by omega]
    simpa using this

private theorem got {b : ByteArray} {l : List (Nat × Nat)} {m : List UInt8} {p o n v : Nat} (h : Holds b p (fields l ++ m)) (lies : Lies l o n v)
    (fit : v < 256^n) : field b (p+o) n = .ok v := read h lies fit

private theorem whole {b : ByteArray} {l : List (Nat × Nat)} {p : Nat} (h : Holds b p (fields l)) : Holds b p (fields l ++ []) := by simpa using h

theorem named_length (code : Nat) (rest : List (Nat × Nat)) (name : List UInt8) :
    (named code rest name).length = room (12+widths rest) name.length := by
  simp only [named,List.length_append,fields_length,List.length_replicate,widths,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  unfold room
  omega

/-- The name at the end of a command. -/
theorem held_read {b : ByteArray} {p code least : Nat} {rest : List (Nat × Nat)} {name : List UInt8} (h : Holds b p (named code rest name))
    (clean : ∀ c ∈ name, c ≠ 0) (small : 12+widths rest < 2^32) (enough : least ≤ 12+widths rest) (c : Command)
    (c_ : c = ⟨code,p,(named code rest name).length⟩) : held b c 8 least = .ok (Image.letters name) := by
  subst c_
  have size := named_length code rest name
  generalize e : (named code rest name).length = size_ at *
  unfold named at h
  dsimp only at h
  generalize r : room (12+widths rest) name.length = total at *
  have r : (12+widths rest+name.length+1+7)/8*8 = total := r
  rw [List.append_assoc] at h
  have first : field b (p+8) 4 = .ok (12+widths rest) := got h (by simp [Lies]) (by simpa using small)
  have behind := (holds_append.mp h).2
  rw [fields_length] at behind
  have long : widths ([(4,code),(4,total),(4,12+widths rest)] ++ rest) = 12+widths rest := by simp [widths]; omega
  rw [long] at behind
  obtain ⟨k,k_⟩ : ∃ k, total-(12+widths rest)-name.length = k+1 := ⟨total-(12+widths rest)-name.length-1,by omega⟩
  rw [k_,List.replicate_succ,show name ++ 0 :: List.replicate k 0 = (name ++ [0]) ++ List.replicate k 0 by simp] at behind
  have spelled := name_read (stop := p+size_) (holds_append.mp behind).1 clean (by omega)
  rw [held,first,run,met enough,run,spelled]

theorem Small.cons {x : Nat × Nat} {l : List (Nat × Nat)} : Small (x :: l) ↔ x.2 < 256^x.1 ∧ Small l := by simp [Small]

theorem Small.nil : Small [] := by simp [Small]

private theorem table_is (d : Draft) (t : Table) : d.table t = (put d t,kept t) := by
  unfold put Draft.table kept
  split <;> rfl

private theorem new {α : Type} {o : Option α} {m : String} (h : o = none) : fresh o m = .ok () := by subst h; rfl

/-- A command about a library. -/
theorem dependency_read {b : ByteArray} {p code stamp current compatibility : Nat} {name : List UInt8} {loading : Loading}
    (h : Holds b p (named code [(4,stamp),(4,current),(4,compatibility)] name)) (clean : Clean name) (small : Small [(4,current),(4,compatibility)])
    (stamp_ : stamp < 0x1a741800) (c : Command)
    (c_ : c = ⟨code,p,(named code [(4,stamp),(4,current),(4,compatibility)] name).length⟩) :
    dependency b c loading = .ok ⟨Image.letters name,loading,current,compatibility⟩ := by
  simp only [Small.cons,Small.nil,and_true] at small
  have name_ := held_read (least := 24) h clean.1 (by simp [widths]) (by simp [widths]) c c_
  subst c_
  unfold named at h
  dsimp only at h
  rw [List.append_assoc] at h
  unfold dependency
  dsimp only
  rw [got (o := 12) (v := stamp) h (by simp [Lies]) (by omega),run,met (by omega),run,name_,run,got h (by simp [Lies]) small.1,run,
    got h (by simp [Lies]) small.2,run]
  rfl

/-- **The reader takes a command as what it stands for.** -/
theorem load_read {b : ByteArray} {p : Nat} {d : Draft} (l : Load) (ready : l.Ready d) (h : Holds b p l.bytes) :
    d.add b ⟨l.code,p,l.bytes.length⟩ = .ok (l.add d) := by
  cases l with
  | segment s rows =>
    obtain ⟨title,small,rows_⟩ := ready
    simp only [Small.cons,Small.nil,and_true] at small
    have h : Holds b p (fields [(4,0x19),(4,72+80*rows.length)] ++ (s.title ++ (fields [(8,s.address),(8,s.size),(8,s.offset),(8,s.stored),
      (4,s.maximum),(4,s.protection),(4,rows.length),(4,s.flags)] ++ rows.flatMap Row.bytes))) := by simpa [Load.bytes] using h
    have h2 := holds_append.mp (holds_append.mp h).2
    have name_ : Holds b (p+8) s.title := h2.1
    have h3 := h2.2
    rw [title] at h3
    have h3 : Holds b (p+24) (fields [(8,s.address),(8,s.size),(8,s.offset),(8,s.stored),
      (4,s.maximum),(4,s.protection),(4,rows.length),(4,s.flags)] ++ rows.flatMap Row.bytes) := h3
    have h4 : Holds b (p+72) (rows.flatMap Row.bytes) := (holds_append.mp h3).2
    have long : ∀ r ∈ rows, (Row.bytes r).length = 80 := fun r hr => by
      simp [Row.bytes,fields_length,widths,(rows_ r hr).1,(rows_ r hr).2.1]
    have f (o : Nat) {n v : Nat} (lies : Lies [(8,s.address),(8,s.size),(8,s.offset),(8,s.stored),(4,s.maximum),(4,s.protection),(4,rows.length),(4,s.flags)] (o-24) n v)
        (fit : v < 256^n) (past : 24 ≤ o) : field b (p+o) n = .ok v := by
      have := got h3 lies fit
      rwa [show p+24+(o-24) = p+o by omega] at this
    have size : (Load.segment s rows).bytes.length = 72+80*rows.length := by
      have := parts_length long
      simp [Load.bytes,fields_length,widths,title,this]; omega
    have rows_read : (List.range rows.length).mapM (fun i => Image.row b (p+72+80*i)) = .ok (rows.map Row.view) := by
      have := each (l := rows.map Row.view) (f := fun i => Image.row b (p+72+80*i)) fun i hi => ?_
      · simpa using this
      · have hi : i < rows.length := by simpa using hi
        have one := holds_parts h4 long i hi
        obtain ⟨n1,n2,-,align,small⟩ := rows_ rows[i] (List.getElem_mem hi)
        simp only [Small.cons,Small.nil,and_true] at small
        rw [List.getElem_map]
        generalize rows[i] = r at *
        generalize p+72+80*i = q at *
        have one : Holds b q (r.name ++ (r.segment ++ (fields [(8,r.address),(8,r.size),(4,r.offset),(4,r.align),(4,0),(4,0),(4,r.flags),
          (4,r.reserved1),(4,r.reserved2),(4,0)] ++ []))) := by simpa [Row.bytes] using one
        have o2 := holds_append.mp (holds_append.mp one).2
        have o3 := o2.2
        rw [n1] at o2 o3
        rw [n2] at o3
        have g (o : Nat) {n v : Nat} (lies : Lies [(8,r.address),(8,r.size),(4,r.offset),(4,r.align),(4,0),(4,0),(4,r.flags),
            (4,r.reserved1),(4,r.reserved2),(4,0)] (o-32) n v) (fit : v < 256^n) (past : 32 ≤ o) : field b (q+o) n = .ok v := by
          have := got o3 lies fit
          rwa [show q+16+16+(o-32) = q+o by omega] at this
        change Image.row b q = _
        unfold Image.row
        rw [g 60 (v := 0) (by simp [Lies]) (by simp) (by omega),run]
        refine pass rfl ?_
        rw [g 52 (by simp [Lies]) (Nat.lt_trans align (by decide)) (by omega),run,met align,run,
          text_read (holds_append.mp one).1 n1,text_read o2.1 n2,
          g 32 (by simp [Lies]) small.1 (by omega),run,g 40 (by simp [Lies]) small.2.1 (by omega),run,g 48 (by simp [Lies]) small.2.2.1 (by omega),run,
          g 64 (by simp [Lies]) small.2.2.2.1 (by omega),run,g 68 (by simp [Lies]) small.2.2.2.2.1 (by omega),run,
          g 72 (by simp [Lies]) small.2.2.2.2.2 (by omega),run]
        rfl
    have seg : Image.segment b ⟨0x19,p,(Load.segment s rows).bytes.length⟩ = .ok (s.view,rows.map Row.view) := by
      unfold Image.segment
      dsimp only
      rw [f 64 (v := rows.length) (by simp [Lies]) (by omega) (by omega),run,met size,run,f 60 (by simp [Lies]) small.2.2.2.2.2.1 (by omega),run,
        text_read (n := 16) name_ title,f 24 (by simp [Lies]) small.1 (by omega),run,f 32 (by simp [Lies]) small.2.1 (by omega),run,
        f 40 (by simp [Lies]) small.2.2.1 (by omega),run,f 48 (by simp [Lies]) small.2.2.2.1 (by omega),run]
      refine (congrArg (· >>= _) rows_read).trans ?_
      rw [run,f 56 (by simp [Lies]) small.2.2.2.2.1 (by omega),run,f 68 (by simp [Lies]) small.2.2.2.2.2.2.2 (by omega),run]
      rfl
    simp only [Load.code,Draft.add]
    rw [seg,run]
    have named_ : ∀ (l : List OutputSection), (∀ r ∈ l, r.segment = s.view.region.name) → (forIn l PUnit.unit fun r _ => do
        require (r.segment == s.view.region.name) s!"section {r.name} of {s.view.region.name} names segment {r.segment}"
        pure (ForInStep.yield PUnit.unit) : Result PUnit) = .ok PUnit.unit := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons r l ih =>
        intro all
        rw [List.forIn_cons,yes (by simpa using all r (by simp)),run]
        exact ih fun x hx => all x (by simp [hx])
    refine (congrArg (· >>= _) (named_ _ ?_)).trans ?_
    · intro r hr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
      exact (rows_ x hx).2.2.1
    · rfl
  | table code offset size =>
    obtain ⟨small,which⟩ := ready
    simp only [Small.cons,Small.nil,and_true] at small
    have h := whole h
    have table_ (name : String) (n : Nat) : linkedit b ⟨n,p,(Load.table code offset size).bytes.length⟩ name = .ok ⟨name,offset,size⟩ := by
      have x := got (o := 8) (n := 4) h (by simp [Lies]) small.1
      have y := got (o := 12) (n := 4) h (by simp [Lies]) small.2
      simp only [linkedit,x,y,run]
      rfl
    rcases which with rfl | rfl | rfl | ⟨rfl,n1,n2,n3,n4,n5⟩ | ⟨rfl,none_⟩
    all_goals simp only [Load.code,Draft.add,table_,run]
    · rfl
    · rfl
    · rfl
    · rw [n1,n2,n3,n4,n5,table_is]; exact pass rfl rfl
    · rw [new none_,table_is]; rfl
  | info a b' c l e =>
    obtain ⟨small,⟨n1,n2,n3,n4,n5⟩,n6⟩ := ready
    simp only [Small.cons,Small.nil,and_true] at small
    have h := whole h
    have g (o : Nat) {v : Nat} (lies : Lies [(4,0x80000022),(4,48),(4,a.1),(4,a.2),(4,b'.1),(4,b'.2),(4,c.1),(4,c.2),(4,l.1),(4,l.2),(4,e.1),(4,e.2)] o 4 v)
        (fit : v < 256^4) := got h lies fit
    have here : ∀ i, p+8+8*i = p+(8+8*i) ∧ p+12+8*i = p+(12+8*i) := by omega
    rw [show d.add b ⟨(Load.info a b' c l e).code,p,(Load.info a b' c l e).bytes.length⟩ = (do
      require (d.sources.chains.isNone && d.sources.exports.isNone && d.sources.rebase.isNone &&
        d.sources.bind.isNone && d.sources.weak.isNone && d.sources.lazy.isNone) "repeated fixups or exports"
      infoTables b ⟨(Load.info a b' c l e).code,p,(Load.info a b' c l e).bytes.length⟩ d) from rfl,n1,n2,n3,n4,n5,n6]
    refine pass rfl ?_
    simp only [infoTables,here]
    refine past rfl ?_
    rw [g 8 (by simp [Lies]) small.1,run,g 12 (by simp [Lies]) small.2.1,run]
    simp only [pure_bind]
    rw [g 16 (by simp [Lies]) small.2.2.1,run,g 20 (by simp [Lies]) small.2.2.2.1,run]
    simp only [pure_bind]
    rw [g 24 (by simp [Lies]) small.2.2.2.2.1,run,g 28 (by simp [Lies]) small.2.2.2.2.2.1,run]
    simp only [pure_bind]
    rw [g 32 (by simp [Lies]) small.2.2.2.2.2.2.1,run,g 36 (by simp [Lies]) small.2.2.2.2.2.2.2.1,run]
    simp only [pure_bind]
    rw [g 40 (by simp [Lies]) small.2.2.2.2.2.2.2.2.1,run,g 44 (by simp [Lies]) small.2.2.2.2.2.2.2.2.2,run]
    simp only [pure_bind]
    simp only [table_is]
    rfl
  | symbols rows count names size =>
    obtain ⟨small,none_⟩ := ready
    simp only [Small.cons,Small.nil,and_true] at small
    have h := whole h
    simp only [Load.code,Draft.add]
    rw [new none_,run,got h (by simp [Lies]) small.1,run,got h (by simp [Lies]) small.2.1,run,got h (by simp [Lies]) small.2.2.1,run,
      got h (by simp [Lies]) small.2.2.2,run,table_is,table_is]
    rfl
  | kinds a b' c i =>
    obtain ⟨small,none_⟩ := ready
    simp only [Small.cons,Small.nil,and_true] at small
    have h := whole h
    let vs := [a.1,a.2,b'.1,b'.2,c.1,c.2,0,0,0,0,0,0,i.1,i.2,0,0,0,0]
    have all : (List.range 18).mapM (fun i => field b (p+8+4*i) 4) = .ok vs := each (l := vs) fun k hk => by
      have parts : Holds b (p+8) ((vs.map ((4,·) : Nat → Nat × Nat)).flatMap fun x => Tables.le x.1 x.2) := by
        have := (holds_append.mp (show Holds b p (fields [(4,0xb),(4,80)] ++ (vs.map ((4,·) : Nat → Nat × Nat)).flatMap fun x => Tables.le x.1 x.2) by
          simpa [Load.bytes,fields,vs] using h)).2
        exact this
      have one := holds_parts (n := 4) parts (by simp [vs]) k (by simpa using hk)
      simp only [List.getElem_map] at one
      refine field_le one ?_
      have : ∀ v ∈ vs, v < 256^4 := by simp only [vs,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; simp [small]
      exact this _ (List.getElem_mem hk)
    simp only [Load.code,Draft.add]
    rw [new none_,run,all,run]
    rfl
  | install name current compatibility =>
    obtain ⟨clean,small,none_⟩ := ready
    simp only [Load.code,Draft.add]
    rw [new none_,run,Load.bytes,dependency_read h clean small (by decide) _ rfl,run]
    rfl
  | library loading name current compatibility =>
    obtain ⟨clean,small⟩ := ready
    cases loading <;> simp only [Load.code,loadingCode,Draft.add] <;>
      rw [dependency_read (code := loadingCode _) h clean small (by decide) _ (by rfl),run] <;> rfl
  | loader name =>
    obtain ⟨⟨clean,small⟩,none_⟩ := ready
    simp only [Load.code,Draft.add]
    rw [new none_,run,Load.bytes,held_read (least := 12) h clean (by simp [widths]) (by simp [widths]) _ rfl]
    rfl
  | runpath name =>
    obtain ⟨clean,small⟩ := ready
    simp only [Load.code,Draft.add]
    rw [Load.bytes,held_read (least := 12) h clean (by simp [widths]) (by simp [widths]) _ rfl]
    rfl
  | uuid bytes =>
    obtain ⟨long,none_⟩ := ready
    simp only [Load.code,Draft.add]
    have := slice_holds (holds_append.mp h).2
    rw [long,show p+(fields [(4,0x1b),(4,24)]).length = p+8 from rfl] at this
    rw [new none_,run,met (by simp [Load.bytes,fields_length,widths,long]),run,this]
    rfl
  | platform id minimum sdk =>
    obtain ⟨small,other⟩ := ready
    simp only [Small.cons,Small.nil,and_true] at small
    have h := whole h
    simp only [Load.code,Draft.add]
    rw [got (v := 0) h (by simp [Lies]) (by simp),run,met (by simp [Load.bytes,fields_length,widths]),run,got h (by simp [Lies]) small.1,run,
      got h (by simp [Lies]) small.2.1,run,got h (by simp [Lies]) small.2.2,run,yes (by simpa using other)]
    rfl
  | old id minimum sdk =>
    obtain ⟨which,small,other⟩ := ready
    simp only [Small.cons,Small.nil,and_true] at small
    have h := whole h
    have x := got (o := 8) (n := 4) h (by simp [Lies]) small.1
    have y := got (o := 12) (n := 4) h (by simp [Lies]) small.2
    rcases which with rfl | rfl | rfl | rfl
    · rw [show (Load.old 1 minimum sdk).code = 0x24 from rfl]; simp only [Draft.add,x,y,run]; rw [yes (by simpa using other)]; rfl
    · rw [show (Load.old 2 minimum sdk).code = 0x25 from rfl]; simp only [Draft.add,x,y,run]; rw [yes (by simpa using other)]; rfl
    · rw [show (Load.old 3 minimum sdk).code = 0x2f from rfl]; simp only [Draft.add,x,y,run]; rw [yes (by simpa using other)]; rfl
    · rw [show (Load.old 4 minimum sdk).code = 0x30 from rfl]; simp only [Draft.add,x,y,run]; rw [yes (by simpa using other)]; rfl
  | source v => rfl
  | main offset stack =>
    obtain ⟨small,none_⟩ := ready
    simp only [Small.cons,Small.nil,and_true] at small
    have h := whole h
    simp only [Load.code,Draft.add]
    rw [new none_,run]
    refine past rfl ?_
    rw [got h (by simp [Lies]) small.1,run,got h (by simp [Lies]) small.2]
    rfl

/-! ## The whole header -/

theorem room_mod (head n : Nat) : room head n%8 = 0 ∧ head+n < room head n ∧ room head n ≤ head+n+8 := by unfold room; omega

/-- A command starts with its number and its size. -/
theorem load_starts {b : ByteArray} {p : Nat} {d : Draft} (l : Load) (ready : l.Ready d) (h : Holds b p l.bytes) :
    field b p 4 = .ok l.code ∧ field b (p+4) 4 = .ok l.bytes.length ∧ 8 ≤ l.bytes.length ∧ l.bytes.length%8 = 0 := by
  suffices ∃ (r : List (Nat × Nat)) (m : List UInt8) (n : Nat), l.bytes = fields ([(4,l.code),(4,n)] ++ r) ++ m ∧ l.bytes.length = n ∧ l.code < 256^4 ∧
      n < 256^4 ∧ 8 ≤ n ∧ n%8 = 0 by
    obtain ⟨r,m,n,is,size,c,s,low,mod⟩ := this
    rw [size]
    rw [is] at h
    exact ⟨read (o := 0) h (by simp [Lies]) c,read h (by simp [Lies]) s,low,mod⟩
  have name_ (code : Nat) (rest : List (Nat × Nat)) (name : List UInt8) (clean : Clean name) (c : code < 256^4) (w : widths rest ≤ 12) (w4 : widths rest%4 = 0) :
      ∃ (r : List (Nat × Nat)) (m : List UInt8) (n : Nat), named code rest name = fields ([(4,code),(4,n)] ++ r) ++ m ∧ (named code rest name).length = n ∧
        code < 256^4 ∧ n < 256^4 ∧ 8 ≤ n ∧ n%8 = 0 := by
    have ⟨m1,m2,m3⟩ := room_mod (12+widths rest) name.length
    have := clean.2
    refine ⟨(4,12+widths rest) :: rest,name ++ List.replicate (room (12+widths rest) name.length-(12+widths rest)-name.length) 0,_,?_,
      named_length code rest name,c,by omega,by omega,m1⟩
    simp [named]
  cases l with
  | segment s rows =>
    obtain ⟨title,small,rows_⟩ := ready
    simp only [Small.cons,Small.nil,and_true] at small
    have long : ∀ r ∈ rows, (Row.bytes r).length = 80 := fun r hr => by
      simp [Row.bytes,fields_length,widths,(rows_ r hr).1,(rows_ r hr).2.1]
    exact ⟨[],_,72+80*rows.length,by simp only [Load.bytes,List.append_assoc]; rfl,by
      simp only [Load.bytes,List.length_append,fields_length,widths,title,parts_length long]; simp,by simp [Load.code],small.2.2.2.2.2.2.1,by omega,by omega⟩
  | table code offset size =>
    refine ⟨[(4,offset),(4,size)],[],16,by simp [Load.bytes,Load.code],rfl,?_,by decide,by decide,by decide⟩
    rcases ready.2 with rfl | rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [Load.code]
  | info a b c l e => exact ⟨_,[],48,(List.append_nil _).symm,rfl,by simp [Load.code],by decide,by decide,by decide⟩
  | symbols rows count names size => exact ⟨_,[],24,(List.append_nil _).symm,rfl,by simp [Load.code],by decide,by decide,by decide⟩
  | kinds a b c i => exact ⟨_,[],80,(List.append_nil _).symm,rfl,by simp [Load.code],by decide,by decide,by decide⟩
  | install name current compatibility => exact name_ _ _ name ready.1 (by simp) (by simp [widths]) (by simp [widths])
  | library loading name current compatibility =>
    exact name_ _ _ name ready.1 (by cases loading <;> simp [loadingCode]) (by simp [widths]) (by simp [widths])
  | loader name => exact name_ _ _ name ready.1 (by simp) (by simp [widths]) (by simp [widths])
  | runpath name => exact name_ _ _ name ready (by simp) (by simp [widths]) (by simp [widths])
  | uuid bytes => exact ⟨[],bytes,24,by simp [Load.bytes,Load.code],by simp [Load.bytes,fields_length,widths,ready.1],by simp [Load.code],by decide,by decide,by decide⟩
  | platform id minimum sdk => exact ⟨_,[],24,(List.append_nil _).symm,rfl,by simp [Load.code],by decide,by decide,by decide⟩
  | old id minimum sdk =>
    exact ⟨_,[],16,(List.append_nil _).symm,rfl,by simp only [Load.code,oldCode]; split <;> (try split) <;> (try split) <;> decide,by decide,by decide,by decide⟩
  | source v => exact ⟨_,[],16,(List.append_nil _).symm,rfl,by simp [Load.code],by decide,by decide,by decide⟩
  | main offset stack => exact ⟨_,[],24,(List.append_nil _).symm,rfl,by simp [Load.code],by decide,by decide,by decide⟩

/-- The reader takes these commands one after another. -/
inductive Takes : Draft → List Load → Prop
  | nil {d} : Takes d []
  | cons {d l ls} (ready : l.Ready d) (rest : Takes (l.add d) ls) : Takes d (l :: ls)

def bytes (ls : List Load) : List UInt8 := ls.flatMap Load.bytes

private theorem commands_read {b : ByteArray} : ∀ {ls : List Load} {p : Nat} {d : Draft}, Takes d ls → Holds b p (bytes ls) →
    ∃ cs, commands b (p+(bytes ls).length) ls.length p = .ok cs ∧ cs.foldlM (Draft.add b) d = .ok (ls.foldl Load.add d)
  | [], p, d, _, _ => ⟨[],by simp [commands,bytes],rfl⟩
  | l :: ls, p, d, .cons ready rest, h => by
    have h := holds_append.mp (show Holds b p (l.bytes ++ bytes ls) by simpa [bytes] using h)
    obtain ⟨code,size,low,mod⟩ := load_starts l ready h.1
    obtain ⟨cs,read,fold⟩ := commands_read rest h.2
    have long : (bytes (l :: ls)).length = l.bytes.length+(bytes ls).length := by simp [bytes]
    refine ⟨⟨l.code,p,l.bytes.length⟩ :: cs,?_,?_⟩
    · rw [List.length_cons,commands,code,run,size,run,met ⟨low,mod,by omega⟩,run,long,← Nat.add_assoc,read]
      rfl
    · rw [List.foldlM_cons,load_read l ready h.1,run,fold]
      rfl

/-- The numbers of a Mach header. -/
structure Header where
  cpu : Nat
  subtype : Nat
  kind : Nat
  flags : Nat

/-- A header with its commands. -/
def file (x : Header) (ls : List Load) : List UInt8 :=
  fields [(4,0xfeedfacf),(4,x.cpu),(4,x.subtype),(4,x.kind),(4,ls.length),(4,(bytes ls).length),(4,x.flags),(4,0)] ++ bytes ls

/-- What the reader starts from. -/
def start (x : Header) (arch : Arch) (ls : List Load) : Draft :=
  ⟨{ (default : View) with arch, kind := x.kind, flags := x.flags, headers := 32+(bytes ls).length },{}⟩

/-- The entry point is an offset in the file, and the reader makes it an address. -/
def Entered (d : Draft) : Draft :=
  match d.view.entry with
  | some (.main offset stack) => { d with view.entry := some (.main (d.view.base+offset) stack) }
  | _ => d

/-- **A file that starts with a header and these commands is read as they say.** -/
theorem header_read {b : ByteArray} {x : Header} {arch : Arch} {ls : List Load} (h : Holds b 0 (file x ls)) (small : Small [(4,x.cpu),(4,x.subtype),(4,x.flags)])
    (long : ls.length < 256^4 ∧ (bytes ls).length < 256^4) (arch_ : imageArch x.cpu x.subtype = some arch) (kind : x.kind ∈ [2,6,8])
    (takes : Takes (start x arch ls) ls) : header b = .ok (Entered (ls.foldl Load.add (start x arch ls))) := by
  simp only [Small.cons,Small.nil,and_true] at small
  have f (o v : Nat) (lies : Lies [(4,0xfeedfacf),(4,x.cpu),(4,x.subtype),(4,x.kind),(4,ls.length),(4,(bytes ls).length),(4,x.flags),(4,0)] o 4 v)
      (fit : v < 256^4) : field b o 4 = .ok v := by
    have := read h lies fit
    rwa [Nat.zero_add] at this
  have kind_ : x.kind < 256^4 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with e | e | e <;> rw [e] <;> decide
  have behind : Holds b 32 (bytes ls) := (holds_append.mp h).2
  obtain ⟨cs,read_,fold⟩ := commands_read takes behind
  unfold header
  rw [f 0 0xfeedfacf (by simp [Lies]) (by decide),run]
  refine past rfl ?_
  rw [f 8 _ (by simp [Lies]) small.2.1,run,f 4 _ (by simp [Lies]) small.1,run,arch_]
  dsimp only
  rw [f 28 0 (by simp [Lies]) (by decide),run]
  refine past rfl ?_
  rw [f 12 _ (by simp [Lies]) kind_,run]
  refine past kind ?_
  rw [f 20 _ (by simp [Lies]) long.2,run,f 24 _ (by simp [Lies]) small.2.2,run,f 16 _ (by simp [Lies]) long.1,run,read_,run]
  refine (congrArg (· >>= _) fold).trans ?_
  rw [run]
  unfold Entered
  generalize ls.foldl Load.add (start x arch ls) = d
  cases d.view.entry with
  | none => rfl
  | some e => cases e <;> rfl

#print axioms header_read

end MachoLink.Loads
