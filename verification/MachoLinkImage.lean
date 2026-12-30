import MachoLinkImageRead
import Std.Data.HashSet

/-! What a finished image has to satisfy to load, whichever linker wrote
it. `check` reads the file and returns a view only with a proof of `Facts`.
`MachoLinkImageProofs` says what follows for a running program. -/
namespace MachoLink
open CoreLink Std

/-- Two ranges share no place. An empty range is apart from everything. -/
def Apart (a n c m : Nat) : Prop := n = 0 ∨ m = 0 ∨ a+n ≤ c ∨ c+m ≤ a

instance : Decidable (Apart a n c m) := inferInstanceAs (Decidable (_ ∨ _))

/-- A range lies within another. -/
def Within (a n c m : Nat) : Prop := c ≤ a ∧ a+n ≤ c+m

instance : Decidable (Within a n c m) := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether `n` bytes from `p` are zero. -/
def zeros (b : ByteArray) (p n : Nat) : Bool := (List.range' p n).all fun i => b.get! i == 0

def Stage.rank : Stage → Nat
  | .start => 0
  | .shared => 1
  | .call _ => 2

/-- Two pointers take eight different bytes each, or the same eight at
different stages. -/
def Pointer.Clear (p q : Pointer) : Prop :=
  p.address+8 ≤ q.address ∨ q.address+8 ≤ p.address ∨ (p.address = q.address ∧ p.stage.rank ≠ q.stage.rank)

/-- The order in which `ordered` compares neighbors. -/
def Pointer.before (p q : Pointer) : Bool :=
  p.address+8 ≤ q.address || (p.address == q.address && p.stage.rank < q.stage.rank)

/-- Whether each element comes before the next one. -/
def ordered (r : α → α → Bool) : List α → Bool
  | a :: b :: rest => r a b && ordered r (b :: rest)
  | _ => true

def Pointer.sorted (ps : List Pointer) : List Pointer :=
  ps.mergeSort fun p q => p.address < q.address || (p.address == q.address && p.stage.rank ≤ q.stage.rank)

/-- A name that dyld looks up is in the symbol table: undefined, with its
library and whether it may be missing, or for a search through several
images just by name. `has` lists the undefined symbols, and `knows` those
and the definitions. -/
def Pointer.Imported (has : String × Origin × Bool → Prop) (knows : String → Prop) (p : Pointer) : Prop :=
  match p.word with
  | .rebase _ => True
  | .bind (.library k) n _ w => has (n,.library k,w)
  | .bind .main n _ w => has (n,.main,w)
  | .bind _ n _ _ => knows n

instance (has : String × Origin × Bool → Prop) (knows : String → Prop) [DecidablePred has] [DecidablePred knows] (p : Pointer) :
    Decidable (p.Imported has knows) := by
  unfold Pointer.Imported; split <;> infer_instance

/-- `n` bits as a two's complement number. -/
def extend (n value : Nat) : Int := if value < 2^(n-1) then value else (value : Int)-2^n

/-- The slot that the stub at an address jumps through, and the signature
that it expects there, from its machine code at a file position. -/
def stubSlot (b : ByteArray) (arch : Arch) (address p : Nat) : Option (Nat × Option Auth) :=
  let word := fun i => Relr.Elf.number b (p+4*i) 4
  -- adrp, to the start of a page
  let page : Int := address/4096*4096+4096*extend 21 (4*Image.bits (word 0) 5 19+Image.bits (word 0) 29 2)
  let near := Image.bits (word 1) 10 12
  let isAdrp := fun register => word 0 &&& 0x9f00001f = 0x90000000+register
  -- jmpq *slot(%rip)
  if arch = .x64 then
    if p+6 ≤ b.size ∧ b.get! p = 0xff ∧ b.get! (p+1) = 0x25 then
      some (((address : Int)+6+extend 32 (Relr.Elf.number b (p+2) 4)).toNat,none) else none
  -- adrp x16, slot; ldr x16, [x16, slot]; br x16
  else if p+12 ≤ b.size ∧ isAdrp 16 ∧ word 1 &&& 0xffc003ff = 0xf9400210 ∧ word 2 = 0xd61f0200 then
    some ((page+8*near).toNat,none)
  -- adrp x17, slot; add x17, x17, slot; ldr x16, [x17]; braa x16, x17
  else if arch = .arm64e ∧ p+16 ≤ b.size ∧ isAdrp 17 ∧ word 1 &&& 0xffc003ff = 0x91000231 ∧
      word 2 = 0xf9400230 ∧ word 3 = 0xd71f0a11 then
    some ((page+near).toNat,some ⟨0,0,true⟩)
  else none

/-- The number that a stub helper passes to dyld: the entry in the lazy
binding stream. -/
def helper (b : ByteArray) (arch : Arch) (p : Nat) : Option Nat :=
  match arch with
  -- pushq $entry
  | .x64 => if p+5 ≤ b.size ∧ b.get! p = 0x68 then some (Relr.Elf.number b (p+1) 4) else none
  -- ldr w16, #8
  | .arm64 | .arm64e =>
    if p+12 ≤ b.size ∧ Relr.Elf.number b p 4 = 0x18000050 then some (Relr.Elf.number b (p+8) 4) else none

namespace View
variable (b : ByteArray) (v : View)

/-- The library that a lookup starts in exists. -/
def reaches : Origin → Prop
  | .library n => n < v.dependencies.size
  | _ => True

instance (o : Origin) : Decidable (v.reaches o) := by unfold reaches; split <;> infer_instance

/-- The instruction at an address is in a section for code, in a segment
that may be executed. -/
def runs (address : Nat) : Prop :=
  (v.arch ≠ .x64 → address%4 = 0) ∧ ∃ i ∈ v.sections.toList, i.code = true ∧ i.address ≤ address ∧ address < i.address+i.size ∧
    ∃ s ∈ v.segments.toList, s.region.execute = true ∧ Within i.address i.size s.region.address s.region.size

instance (a : Nat) : Decidable (v.runs a) := inferInstanceAs (Decidable (_ ∧ _))

/-- An address in a segment, or just after one. -/
def owns (address : Nat) : Prop :=
  ∃ s ∈ v.segments.toList, s.region.address ≤ address ∧ address ≤ s.region.address+s.region.size

instance (a : Nat) : Decidable (v.owns a) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- The program starts at code, and dyld calls the main function. -/
def Starts : Entry → Prop
  | .main a _ => v.runs a ∧ v.loader ∈ [some "/usr/lib/dyld",some "/System/DriverKit/usr/lib/dyld"]
  | .thread a => v.runs a

instance (e : Entry) : Decidable (v.Starts e) := by unfold Starts; split <;> infer_instance

def Bound (p : Pointer) : Prop :=
  match p.word with
  | .bind o _ _ _ => v.reaches o
  | .rebase _ => True

instance (p : Pointer) : Decidable (v.Bound p) := by unfold Bound; split <;> infer_instance

/-- The section is where its segment says, in memory and in the file. -/
def Placed (i : OutputSection) : Prop :=
  i.address%i.align = 0 ∧ ∃ s ∈ v.segments.toList, s.region.name = i.segment ∧
    Within i.address i.size s.region.address s.region.size ∧
    if i.zero then i.offset = 0 ∧
      -- The file can hold part of a zero-filled section, on the segment's last page.
      zeros b (s.region.offset+(i.address-s.region.address))
        (min i.size (s.region.stored-(i.address-s.region.address))) = true
    else i.size = 0 ∨ s.region.position i.address i.size = some i.offset ∧ v.headers ≤ i.offset

instance (i : OutputSection) : Decidable (v.Placed b i) := inferInstanceAs (Decidable (_ ∧ _))

/-- `__LINKEDIT` comes last, holds every table and ends the file. -/
def Closes : Prop :=
  match v.segments.back? with
  | none => False
  | some s => s.region.name = "__LINKEDIT" ∧ s.region.read = true ∧ s.region.write = false ∧
    s.region.execute = false ∧ s.region.offset+s.region.stored = b.size ∧
    ∀ t ∈ v.tables.toList, Within t.offset t.size s.region.offset s.region.stored

instance : Decidable (v.Closes b) := by unfold Closes; split <;> infer_instance

/-- An export leads to a place of its kind. -/
def Leads : ExportTarget → Prop
  | .regular a => v.owns a
  | .absolute _ => True
  | .threadLocal a => ∃ i ∈ v.sections.toList, i.type = 0x13 ∧ Within a 24 i.address i.size ∧ (a-i.address)%24 = 0
  | .reexport n _ _ => n < v.dependencies.size
  | .resolver s f => v.runs s ∧ v.runs f

instance (t : ExportTarget) : Decidable (v.Leads t) := by unfold Leads; split <;> infer_instance

/-- A symbol's section holds it. The header's own symbol names the first section. -/
def Sits : Place → Prop
  | .undefined o _ => v.reaches o
  | .inside k a => a = v.base ∨ ∃ i, v.sections[k]? = some i ∧ i.address ≤ a ∧ a ≤ i.address+i.size
  | _ => True

instance (p : Place) : Decidable (v.Sits p) := by
  unfold Sits
  split
  · infer_instance
  · rename_i k a
    exact match h : v.sections[k]? with
      | none => if e : a = v.base then .isTrue (.inl e) else .isFalse (by simp [e])
      | some i => if e : a = v.base ∨ (i.address ≤ a ∧ a ≤ i.address+i.size) then
          .isTrue (e.imp_right fun e => ⟨i,rfl,e⟩)
        else .isFalse fun g => e (g.imp_right fun ⟨_,g,r⟩ => by cases g; exact r)
  · infer_instance

/-- What dyld puts at an address, at some stage or before the program
starts. Pointers with a tag in the high byte are left out. -/
def words : List (Nat × Word) := (v.pointers.toList.filter (·.high == 0)).map fun p => (p.address,p.word)

def signed : List ((Nat × Word) × Option Auth) :=
  (v.pointers.toList.filter (·.high == 0)).map fun p => ((p.address,p.word),p.auth)

def places : List (Nat × Word) :=
  (v.pointers.toList.filter fun p => p.high == 0 && p.stage == .start).map fun p => (p.address,p.word)

/-- The image names from other images, by their row in the symbol table. -/
def imports : List (String × Origin × Bool) :=
  v.symbols.toList.filterMap fun s => match s.place with
    | .undefined o w => some (s.name,o,w)
    | _ => none

/-- The definitions that other images see, by their row in the symbol table,
with N_WEAK_DEF. -/
def offers : List (String × Nat × Bool) :=
  v.symbols.toList.filterMap fun s => match s.place with
    | .inside _ a => if s.external && !s.hidden then some (s.name,a,Image.bit s.desc 7) else none
    | .absolute a => if s.external && !s.hidden then some (s.name,a,Image.bit s.desc 7) else none
    | _ => none

/-- What comes before the first `sep`. -/
def ahead [BEq α] (sep : List α) : List α → List α
  | [] => []
  | c :: cs => if sep.isPrefixOf (c :: cs) then [] else c :: ahead sep cs

/-- Whether rustc made up a name: a v0 name, or an older one that ends in a
hash, before what LLVM adds. -/
def mangled (name : String) : Bool :=
  let path := ahead ".llvm.".toList name.toList
  let hash := path.drop (path.length-20)
  "__R".toList.isPrefixOf name.toList || "__ZN".toList.isPrefixOf name.toList && hash.take 3 == "17h".toList && hash.length == 20 &&
    ((hash.drop 3).take 16).all (fun c => c.isDigit || 'a' ≤ c && c ≤ 'f') && hash.getLast? == some 'E'

/-- The export trie has a definition of the symbol table, with the same
address and strength. A program may leave out names that rustc made up,
since nothing looks them up. dyld must see weak ones to merge them. -/
def Offered (answers : String × Nat × Bool → Prop) (exported : String → Prop) (s : String × Nat × Bool) : Prop :=
  answers s ∨ v.kind = 2 ∧ s.2.2 = false ∧ mangled s.1 = true ∧ ¬exported s.1

instance {answers exported} [DecidablePred answers] [DecidablePred exported] :
    DecidablePred (v.Offered answers exported) := fun _ => by unfold Offered; infer_instance

/-- A static program has no dyld. It can leave out the indirect symbol table,
and then its slots and stubs are like any other bytes. -/
def alone : Bool := v.kind == 2 && v.loader.isNone && v.indirect.isEmpty

/-- The slots of the sections that the indirect symbol table describes,
with their entries. -/
def slots : List (Nat × Option Indirect) :=
  if v.alone then [] else (v.sections.toList.filter fun i => i.type ∈ [6,7,0x14]).flatMap fun i =>
    (List.range (i.size/8)).map fun k => (i.address+8*k,v.indirect[i.reserved1+k]?)

/-- The addresses of the stubs, with their entries in that table. -/
def stubs : List (Nat × Option Indirect) :=
  if v.alone then [] else (v.sections.toList.filter fun i => i.type == 8).flatMap fun i =>
    (List.range (i.size/i.reserved2)).map fun k => (i.address+i.reserved2*k,v.indirect[i.reserved1+k]?)

/-- Slots that hold pointers to functions to call at load or at exit. -/
def callbacks : List Nat :=
  (v.sections.toList.filter fun i => i.type ∈ [9,0xa]).flatMap fun i =>
    (List.range (i.size/8)).map fun k => i.address+8*k

/-- A number that the file stores at an address. -/
def stored (address : Nat) : Option Nat := (v.position address 8).map fun p => Relr.Elf.number b p 8

/-- A program without MH_PIE always loads where it was linked, so a linker
can store addresses that dyld need not change. -/
def fixed : Bool := v.kind == 2 && !Image.bit v.flags 21

/-- The running program finds an address of this image here. -/
def Leading (has : Nat × Word → Prop) (address target : Nat) : Prop :=
  has (address,Word.rebase target) ∨ v.fixed = true ∧ v.stored b address = some target

instance (has : Nat × Word → Prop) [DecidablePred has] (a t : Nat) : Decidable (v.Leading b has a t) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- dyld puts at this slot what the indirect symbol table says. `has` tells
which words it puts where at some stage. -/
def Filled (has : Nat × Word → Prop) (s : Nat × Option Indirect) : Prop :=
  match s.2 with
  | none => False
  | some .unnamed => True
  | some (.symbol k) => match v.symbols[k]? with
    | none => False
    | some y => match y.place with
      | .undefined o w => has (s.1,Word.bind o y.name 0 w) ∨ has (s.1,Word.bind .weak y.name 0 w)
      | .inside _ a => v.Leading b has s.1 a ∨
        -- Another image may replace the definition.
        ∃ o ∈ [Origin.weak,.flat,.self], has (s.1,Word.bind o y.name 0 false)
      | .absolute a => v.stored b s.1 = some a
      | .indirect _ => True

instance (has : Nat × Word → Prop) [DecidablePred has] (s : Nat × Option Indirect) : Decidable (v.Filled b has s) := by
  unfold Filled; split <;> (try split) <;> (try split) <;> infer_instance

/-- Room for a later link to add a stub: it has no name and holds only zeros. -/
def Spare (s : Nat × Option Indirect) : Prop :=
  let size := if v.arch = .x64 then 6 else 12
  s.2 = some .unnamed ∧ ((v.position s.1 size).any fun p => zeros b p size) = true

instance (s : Nat × Option Indirect) : Decidable (v.Spare b s) := inferInstanceAs (Decidable (_ ∧ _))

/-- A stub jumps through a slot that holds what the stub is named after,
signed as the stub expects. -/
def Jumps (has : (Nat × Word) × Option Auth → Prop) (s : Nat × Option Indirect) : Prop :=
  v.Spare b s ∨ match (v.position s.1 6).bind (stubSlot b v.arch s.1) with
  | none => False
  | some (slot,auth) => v.Filled b (fun w => has (w,auth)) (slot,s.2)

instance (has : (Nat × Word) × Option Auth → Prop) [DecidablePred has] (s : Nat × Option Indirect) : Decidable (v.Jumps b has s) := by
  unfold Jumps; split <;> infer_instance

/-- An initializer slot holds a pointer, and to code if it is in this image. -/
def Calls (p : Pointer) : Prop :=
  match p.word with
  | .rebase t => p.high = 0 ∧ v.runs t
  | .bind .. => True

instance (p : Pointer) : Decidable (v.Calls p) := by unfold Calls; split <;> infer_instance

/-- An initializer slot is filled in, or in a program with a fixed address
already leads to code. -/
def Ready (filled : Nat → Prop) (address : Nat) : Prop :=
  filled address ∨ v.fixed = true ∧ ∃ t ∈ v.stored b address, v.runs t

instance (filled : Nat → Prop) [DecidablePred filled] (a : Nat) : Decidable (v.Ready b filled a) := by
  unfold Ready; infer_instance

/-- Until its first call, a lazy pointer leads to code that asks dyld for
that pointer. -/
def Deferred (has : Nat × Word → Prop) (p : Pointer) : Prop :=
  match p.stage with
  | .call n => match v.stored b p.address with
    | none => False
    | some t => v.Leading b has p.address t ∧ v.runs t ∧
      ((v.position t 12).bind (helper b v.arch)) = some n
  | _ => True

instance (has : Nat × Word → Prop) [DecidablePred has] (p : Pointer) : Decidable (v.Deferred b has p) := by
  unfold Deferred; split <;> (try split) <;> infer_instance

/-- The value of an export that has an address of its own. -/
def value : ExportTarget → Option Nat
  | .regular a | .threadLocal a | .absolute a => some a
  | .resolver s _ => some s
  | .reexport .. => none

/-- The names that others can see or that come from them. -/
def names : List String := v.imports.map (·.1) ++ v.offers.map (·.1)

/-- The names and addresses in the export trie. -/
def answers : List (String × Nat × Bool) :=
  v.exports.toList.filterMap fun e => (value e.target).map fun a => (e.name,a,e.weak)

end View

open View in
/-- What the check establishes about the bytes of a file and its view. -/
structure Facts (b : ByteArray) (v : View) : Prop where
  /-- Segments share no memory and no bytes of the file. -/
  memory : v.segments.toList.Pairwise fun s t => Apart s.region.address s.region.size t.region.address t.region.size
  file : v.segments.toList.Pairwise fun s t => Apart s.region.offset s.region.stored t.region.offset t.region.stored
  fits : ∀ s ∈ v.segments.toList, s.region.stored ≤ s.region.size ∧ s.region.offset+s.region.stored ≤ b.size ∧
    s.region.address+s.region.size ≤ 2^63
  paged : ∀ s ∈ v.segments.toList, s.region.address%v.arch.page = 0 ∧
    (s.region.stored ≠ 0 → s.region.offset%v.arch.page = 0)
  /-- A segment never starts with an access that it may not be given. The
  system refuses writable code on arm64. -/
  access : ∀ s ∈ v.segments.toList,
    (s.region.read = true → Image.bit s.maximum 0 = true) ∧ (s.region.write = true → Image.bit s.maximum 1 = true) ∧
    (s.region.execute = true → Image.bit s.maximum 2 = true) ∧
    (v.arch ≠ .x64 → ¬(s.region.write = true ∧ s.region.execute = true))
  /-- A null pointer in a program leads nowhere. -/
  null : v.kind = 2 → ∀ s ∈ v.segments.toList,
    (s.region.read || s.region.write || s.region.execute) = true → v.arch.page ≤ s.region.address
  header : ∃ s ∈ v.segments.toList, s.region.offset = 0 ∧ v.headers ≤ s.region.stored ∧ s.region.read = true
  placed : ∀ i ∈ v.sections.toList, v.Placed b i
  sections : v.sections.toList.Pairwise fun i j => Apart i.address i.size j.address j.size
  /-- The tables for dyld are in the last segment, which ends the file. -/
  last : v.Closes b
  tables : v.tables.toList.Pairwise fun s t => Apart s.offset s.size t.offset t.size
  /-- Programs have an entry point, and dylibs a name. -/
  entry : v.entry.isSome = decide (v.kind = 2) ∧ v.install.isSome = decide (v.kind = 6)
  starts : ∀ e ∈ v.entry, v.Starts e
  initializers : ∀ a ∈ v.initializers.toList, v.runs a
  /-- Each pointer has stored bytes in one writable segment. -/
  writable : ∀ p ∈ v.pointers.toList, ∃ s ∈ v.segments.toList, s.region.write = true ∧
    (s.region.position p.address 8).isSome = true
  /-- No pointer is filled in twice at the same stage, and none overlap. -/
  once : v.pointers.toList.Pairwise Pointer.Clear
  origins : ∀ p ∈ v.pointers.toList, v.Bound p
  deferred : ∀ p ∈ v.pointers.toList, v.Deferred b (· ∈ v.places) p
  exports : ∀ e ∈ v.exports.toList, v.Leads e.target
  symbols : ∀ s ∈ v.symbols.toList, v.Sits s.place
  /-- MH_DYLDLINK says that there is a loader to ask for exports. -/
  offered : Image.bit v.flags 2 = true → ∀ s ∈ v.offers, v.Offered (· ∈ v.answers) (· ∈ v.exports.toList.map (·.name)) s
  /-- The symbol table lists what dyld binds by name. -/
  imported : ∀ p ∈ v.pointers.toList, p.Imported (· ∈ v.imports) (· ∈ v.names)
  slots : ∀ s ∈ v.slots, v.Filled b (· ∈ v.words) s
  stubs : ∀ s ∈ v.stubs, v.Jumps b (· ∈ v.signed) s
  callbacks : (∀ a ∈ v.callbacks, v.Ready b (· ∈ v.places.map (·.1)) a) ∧
    ∀ p ∈ v.pointers.toList, p.address ∈ v.callbacks → v.Calls p
  /-- dyld merges weak definitions only if the flags ask for it. -/
  weak : ((v.exports.any (·.weak)) = true → Image.bit v.flags 15 = true) ∧
    ((v.pointers.any fun p => match p.word with | .bind .weak .. => true | _ => false) = true → Image.bit v.flags 16 = true)
  threads : (v.sections.any (·.type == 0x13)) = true → Image.bit v.flags 23 = true
  passes : Image.bit v.flags 20 = true → ∀ d ∈ v.dependencies.toList, d.loading ≠ .reexport
  /-- MH_DYLDLINK says that dyld loads the image. -/
  linked : Image.bit v.flags 2 = (v.loader.isSome || v.kind ≠ 2)
  /-- MH_PIE: the system runs no dynamic arm64 program without it. -/
  moves : v.arch ≠ .x64 → v.kind = 2 → v.loader.isSome = true → Image.bit v.flags 21 = true

theorem listed_mem [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {l : List α} {a : α} :
    a ∈ HashSet.ofList l ↔ a ∈ l := by
  rw [HashSet.mem_ofList,List.contains_iff_mem]

private theorem same_members [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (l : List α) : (· ∈ HashSet.ofList l) = (· ∈ l) :=
  funext fun _ => propext listed_mem

/-- An order that neighbors respect holds between all elements. -/
theorem ordered_pairwise {r : α → α → Bool} (trans : ∀ a b c, r a b = true → r b c = true → r a c = true) :
    ∀ {l : List α}, ordered r l = true → l.Pairwise fun a b => r a b = true
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [ordered,Bool.and_eq_true] at h
    have tail := ordered_pairwise trans h.2
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_,tail⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact trans a b c h.1 ((List.pairwise_cons.mp tail).1 c hc)

theorem Pointer.before_trans (p q r : Pointer) (h : p.before q = true) (k : q.before r = true) : p.before r = true := by
  simp only [Pointer.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at *
  omega

theorem Pointer.clear_symm {p q : Pointer} (h : p.Clear q) : q.Clear p := by
  unfold Pointer.Clear at *
  omega

/-- Comparing neighbors after sorting is enough. -/
theorem clear_all {ps : List Pointer} (h : ordered Pointer.before (Pointer.sorted ps) = true) :
    ps.Pairwise Pointer.Clear := by
  have all := (ordered_pairwise Pointer.before_trans h).imp (S := Pointer.Clear) fun {p q} h => by
    simp only [Pointer.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    unfold Pointer.Clear
    omega
  exact (List.Perm.pairwise_iff (fun h => Pointer.clear_symm h) (List.mergeSort_perm ps _)).mp all

/-- Prove `Facts` for a view, or say what is wrong. -/
def facts (b : ByteArray) (v : View) : Result (PLift (Facts b v)) := do
  let places := HashSet.ofList v.places
  let words := HashSet.ofList v.words
  let signed := HashSet.ofList v.signed
  let answers := HashSet.ofList v.answers
  let exported := HashSet.ofList (v.exports.toList.map (·.name))
  let imports := HashSet.ofList v.imports
  let names := HashSet.ofList v.names
  let filled := HashSet.ofList (v.places.map (·.1))
  let memory ← need _ "two segments overlap in memory"
  let file ← need _ "two segments overlap in the file"
  let fits ← needAll _ _ fun s => s!"segment {s.region.name} does not fit in memory or in the file"
  let paged ← needAll _ _ fun s => s!"segment {s.region.name} does not start on a page"
  let access ← needAll _ _ fun s => s!"segment {s.region.name} has access that it may not have"
  let null ← need _ "the first page of a program is mapped"
  let header ← need _ "no segment maps the header and load commands"
  let placed ← needAll _ _ fun i => s!"section {i.name} is misplaced in {i.segment}"
  let sections ← need _ "two sections overlap"
  let last ← need _ "__LINKEDIT is not the last segment or does not hold every table"
  let tables ← need _ "two tables overlap"
  let entry ← need _ "the file type needs or forbids an entry point or a dylib name"
  let starts ← need _ "the entry point is not code, or no loader starts it"
  let initializers ← needAll _ _ fun a => s!"the initializer at {a} is not code"
  let writable ← needAll _ _ fun p => s!"the pointer at {p.address} is not writable or not in the file"
  let once ← need (ordered Pointer.before (Pointer.sorted v.pointers.toList) = true) "two pointers overlap"
  let origins ← needAll _ _ fun p => s!"the pointer at {p.address} is bound to a library that is not loaded"
  let deferred ← needAll v.pointers.toList (v.Deferred b (· ∈ places)) fun p =>
    s!"the lazy pointer at {p.address} does not start at its helper"
  let exports ← needAll _ _ fun e => s!"export {e.name} leads nowhere"
  let symbols ← needAll _ _ fun s => s!"symbol {s.name} is outside its section, or its library is not loaded"
  let offered ← needAll (if Image.bit v.flags 2 then v.offers else []) (v.Offered (· ∈ answers) (· ∈ exported)) fun s =>
    s!"symbol {s.1} is not exported at {s.2.1}, or not as weak"
  let imported ← needAll v.pointers.toList (·.Imported (· ∈ imports) (· ∈ names)) fun p =>
    s!"the name bound at {p.address} is not in the symbol table"
  let slots ← needAll v.slots (v.Filled b (· ∈ words)) fun s =>
    s!"the slot at {s.1} does not hold what its indirect symbol says"
  let stubs ← needAll v.stubs (v.Jumps b (· ∈ signed)) fun s =>
    s!"the stub at {s.1} does not jump through its symbol's slot"
  let callbacks ← needAll v.callbacks (v.Ready b (· ∈ filled)) fun a => s!"the initializer slot at {a} holds no pointer"
  let functions := HashSet.ofList v.callbacks
  let calls ← needAll v.pointers.toList (fun p => p.address ∈ functions → v.Calls p) fun p =>
    s!"the initializer slot at {p.address} does not lead to code"
  let weak ← need _ "the flags do not mention weak definitions or bindings"
  let threads ← need _ "the flags do not mention thread-local variables"
  let passes ← need _ "the flags deny a re-exported library"
  let linked ← need _ "the flags disagree with the loader"
  let moves ← need _ "an arm64 program has a fixed address"
  return ⟨{
    memory := memory.down, file := file.down, fits := fits.down, paged := paged.down, access := access.down
    null := null.down, header := header.down, placed := placed.down, sections := sections.down, last := last.down
    tables := tables.down, entry := entry.down, starts := starts.down, initializers := initializers.down
    writable := writable.down, once := clear_all once.down, origins := origins.down
    deferred := by have h := deferred.down; simp only [places,same_members] at h; exact h
    exports := exports.down, symbols := symbols.down
    offered := by have h := offered.down; simp only [answers,exported,same_members] at h; intro d; simpa [d] using h
    imported := by have h := imported.down; simp only [imports,names,same_members] at h; exact h
    slots := by have h := slots.down; simp only [words,same_members] at h; exact h
    stubs := by have h := stubs.down; simp only [signed,same_members] at h; exact h
    callbacks := ⟨by have h := callbacks.down; simp only [filled,same_members] at h; exact h,fun p hp ha => calls.down p hp (listed_mem.mpr ha)⟩
    weak := weak.down, threads := threads.down, passes := passes.down, linked := linked.down
    moves := moves.down }⟩

/-- Read an image and check it. -/
def check (b : ByteArray) : Result View := do
  let v ← Image.read b
  match facts b v with
  | .error e => .error e
  | .ok _ => .ok v

/-- The checker accepts only images that satisfy the specification. -/
theorem check_sound {b : ByteArray} {v : View} (ok : check b = .ok v) : Image.read b = .ok v ∧ Facts b v := by
  simp only [check,bind,Except.bind] at ok
  cases r : Image.read b with
  | error => simp [r] at ok
  | ok w =>
    cases f : facts b w with
    | error => simp [r,f] at ok
    | ok p =>
      simp only [r,f,Except.ok.injEq] at ok
      exact ⟨by rw [ok],ok ▸ p.down⟩

end MachoLink
