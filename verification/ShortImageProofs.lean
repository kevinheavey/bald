import ShortObjectProofs
import ShortProgram
import SystemLinkLoadedProofs

/-! The short description and the Lean linker read a finished program in the same way. `SystemLink.View` is the
reference's reader. Its headers are those of `Short.headers`, and the bytes that it finds at an address are those that
the kernel maps there. -/
namespace Short
open SystemLink (View)
open CoreLink (bind_ok)
open Relr
open Relr.Elf (Format)

def Header.segment (h : Header) : Mapping.Segment := ⟨h.kind,h.offset,h.address,h.stored,h.size⟩

/-- What the reader of the Lean linker takes from the headers of a file. -/
structure Reads (b : ByteArray) (v : View) : Prop where
  machine : v.machine = .x86
  access : v.access = (headers b).map fun h => (h.segment,h.flags,h.align)
  segments : v.segments = (headers b).map Header.segment
  kind : v.kind = num b 16 2
  start : v.start = num b 24 8
  ident : (List.range 7).all (fun i => Relr.Elf.bytes b i == ((Format.ident {})[i]?.getD 0).toNat) = true
  sizes : num b 18 2 = 62 ∧ num b 54 2 = 56
  interp : v.interp = none → ∀ h ∈ headers b, h.kind ≠ 3

/-- The entries that the startup code of a program without a dynamic section applies: records of 24 bytes from `first` to `last`. -/
structure Started (b : ByteArray) (first last : Nat) (v : View) : Prop where
  tags : v.tags = []
  static : v.segments.filter (·.kind == 2) = []
  whole : first ≤ last ∧ (last-first) % 24 = 0
  entries : first = last ∧ v.entries = [] ∨ first ≠ last ∧ ∃ off, Mapping.mapRange v.segments b.size first (last-first) = some off ∧
    v.entries = (List.range ((last-first)/24)).filterMap fun i => let p := off+24*i
      if num b (p+8) 8 % 2^32 == 0 then none else some ⟨num b p 8,num b (p+8) 8 % 2^32,num b (p+8) 8 / 2^32,num b (p+16) 8⟩

attribute [local irreducible] Format.address Format.number in
theorem view_reads {b : ByteArray} {first last : Nat} {v : View} (ok : View.read b .x86 (some (first,last)) = .ok v) :
    Reads b v ∧ Started b first last v := by
  unfold View.read at ok
  obtain ⟨w,parsed,last_⟩ := bind_ok.mp ok
  clear ok
  split at last_ <;> cases last_
  suffices Reads b w ∧ Started b first last w from ⟨⟨this.1.1,this.1.2,this.1.3,this.1.4,this.1.5,this.1.6,this.1.7,this.1.8⟩,⟨this.2.1,this.2.2,this.2.3,this.2.4⟩⟩
  obtain ⟨_,head,parsed⟩ := bind_ok.mp parsed
  dsimp only at parsed
  obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
  obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
  generalize rows : List.map (fun i => Format.readProgram _ b _) _ = rs at parsed
  generalize segs : List.map _ (List.map _ rs) = ss at parsed
  split at parsed
  · rename_i no; cases no
  · rename_i no_dynamic same
    cases same
    have read : ∀ {w : View}, (w.machine,w.access,w.segments,w.kind,w.start) =
        (.x86,rs.map (fun h => ((⟨h.kind,h.offset,h.addr,h.filesz,h.memsz⟩ : Mapping.Segment),h.flags,h.align)),ss,
          SystemLink.Machine.read .x86 b 16 2,SystemLink.Machine.read .x86 b 24 8) →
        (∃ loader, w.interp = (ss.find? (·.kind == 3)).map loader) → Reads b w := by
      intro w same ⟨_,a6⟩
      simp only [Prod.mk.injEq,machine_read] at same
      obtain ⟨a1,a2,a3,a4,a5⟩ := same
      have rows : rs = (List.range (num b 56 2)).map fun i => let p := num b 32 8+56*i
          (⟨num b p 4,num b (p+4) 4,num b (p+8) 8,num b (p+16) 8,num b (p+24) 8,num b (p+32) 8,num b (p+40) 8,num b (p+48) 8⟩ : Format.Program) := by
        rw [← rows]
        simp only [x86_format,Format.programs,Format.program,usual_address,usual_number,Format.readProgram]
        rfl
      have segs : ss = (headers b).map Header.segment := by
        rw [← segs,rows]
        simp only [headers,List.map_map]
        rfl
      have start := checked head
      simp only [machine_read,x86_format,Bool.and_eq_true,beq_iff_eq] at start
      refine ⟨a1,?_,a3.trans segs,a4,a5,by simpa using start.1.1.2,⟨start.1.2,start.2⟩,?_⟩
      · rw [a2,rows]
        simp only [headers,List.map_map]
        rfl
      · intro none_ h mem loader
        rw [a6] at none_
        simp only [Option.map_eq_none_iff,List.find?_eq_none,segs,List.mem_map] at none_
        exact none_ _ ⟨h,mem,rfl⟩ (by simp [Header.segment,loader])
    obtain ⟨_,shape,parsed⟩ := bind_ok.mp parsed
    by_cases empty : (first == last) = true
    · rw [ite_eq_left empty] at parsed
      obtain ⟨_,none_,parsed⟩ := bind_ok.mp parsed
      cases none_
      obtain ⟨_,table,parsed⟩ := bind_ok.mp parsed
      cases table
      dsimp only [Elf.payload] at parsed
      rw [show (if (SystemLink.Machine.x86.format == {}) = true then readIncremental [] else
        some (readWire SystemLink.Machine.x86.word SystemLink.Machine.x86.format.big [])) = some [] from by decide] at parsed
      obtain ⟨_,loop,parsed⟩ := bind_ok.mp parsed
      cases loop
      obtain ⟨_,main,parsed⟩ := bind_ok.mp parsed
      cases main
      obtain ⟨_,direct,parsed⟩ := bind_ok.mp parsed
      cases direct
      obtain ⟨_,none_,parsed⟩ := bind_ok.mp parsed
      cases none_
      obtain ⟨_,none_,parsed⟩ := bind_ok.mp parsed
      cases none_
      obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
      cases parsed
      refine ⟨read rfl ⟨_,rfl⟩,rfl,no_dynamic,by simpa [SystemLink.Machine.relocation,SystemLink.Machine.inPlace,x86_format,Format.relocation] using checked shape,.inl ⟨by simpa using empty,rfl⟩⟩
    · rw [ite_eq_right empty] at parsed
      split at parsed
      · rename_i off mapped
        obtain ⟨_,some_,parsed⟩ := bind_ok.mp parsed
        cases some_
        obtain ⟨_,table,parsed⟩ := bind_ok.mp parsed
        cases table
        dsimp only [Elf.payload] at parsed
        rw [show (if (SystemLink.Machine.x86.format == {}) = true then readIncremental [] else
          some (readWire SystemLink.Machine.x86.word SystemLink.Machine.x86.format.big [])) = some [] from by decide] at parsed
        obtain ⟨_,loop,parsed⟩ := bind_ok.mp parsed
        cases loop
        obtain ⟨_,main,parsed⟩ := bind_ok.mp parsed
        cases main
        obtain ⟨_,direct,parsed⟩ := bind_ok.mp parsed
        cases direct
        obtain ⟨_,none_,parsed⟩ := bind_ok.mp parsed
        cases none_
        obtain ⟨_,none_,parsed⟩ := bind_ok.mp parsed
        cases none_
        obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
        cases parsed
        refine ⟨read rfl ⟨_,rfl⟩,rfl,no_dynamic,by simpa [SystemLink.Machine.relocation,SystemLink.Machine.inPlace,x86_format,Format.relocation] using checked shape,.inr ⟨by simpa using empty,off,mapped,?_⟩⟩
        refine Eq.trans (b := (List.range ((last-first)/24)).filterMap fun i => let p := off+24*i
          if (Format.info {} (Format.address {} b (p+8))).2 == 0 then none else
            some ⟨Format.address {} b p,(Format.info {} (Format.address {} b (p+8))).2,(Format.info {} (Format.address {} b (p+8))).1,
              Format.address {} b (p+16)⟩) rfl ?_
        simp only [usual_address]
        rfl
      · cases parsed
  · cases parsed
/-! ## Memory -/

variable {b : ByteArray} {v : View} {moves : Bool}

theorem mem_loads {h : Header} : h ∈ loads b ↔ h ∈ headers b ∧ h.kind = 1 := by simp [loads]

theorem covers_iff {h : Header} {a : Nat} : h.covers a = true ↔ h.address/page*page ≤ a ∧ a < up page (h.address+h.size) := by
  simp [Header.covers]

theorem covers_inside {h : Header} {a : Nat} (low : h.address ≤ a) (high : a < h.address+h.size) : h.covers a = true := by
  rw [covers_iff]
  unfold up page
  omega

/-- Only one segment has a page. -/
theorem covers_first (k : Loads moves b) {h : Header} (mem : h ∈ loads b) {a : Nat} (here : h.covers a = true) :
    (loads b).find? (·.covers a) = some h := by
  have only : ∀ {hs : List Header}, hs.Pairwise (fun g h => up page (g.address+g.size) ≤ h.address/page*page ∨
      up page (h.address+h.size) ≤ g.address/page*page) → h ∈ hs → hs.find? (·.covers a) = some h := by
    intro hs apart mem
    induction hs with
    | nil => cases mem
    | cons g hs ih =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [here]
      · have no : g.covers a = false := by
          rw [Bool.eq_false_iff]
          intro yes
          have := first h mem
          rw [covers_iff] at yes here
          omega
        rw [List.find?_cons,no]
        exact ih rest mem
  exact only k.apart mem

/-- The program header behind a range of stored bytes. -/
theorem offset_header (r : Reads b v) {a n p : Nat} (at_ : v.offset b a n = some p) : ∃ h ∈ loads b,
    h.address ≤ a ∧ a < h.address+h.stored ∧ a+n ≤ h.address+h.stored ∧ h.stored ≤ h.size ∧ p = h.offset+(a-h.address) := by
  obtain ⟨s,found,well,fits,rfl⟩ := Mapping.mapRange_spec.mp at_
  have mem := List.mem_of_find?_eq_some found
  have hit := List.find?_some found
  rw [r.segments,List.mem_map] at mem
  obtain ⟨h,mem,rfl⟩ := mem
  have hit := of_decide_eq_true hit
  have well := of_decide_eq_true well
  simp only [Header.segment] at hit well fits
  exact ⟨h,mem_loads.mpr ⟨mem,hit.1⟩,hit.2.1,by omega,fits,well.1,rfl⟩

/-- The bytes that the Lean linker finds at an address are there after `execve`. -/
theorem offset_mapped (r : Reads b v) (k : Loads moves b) {a n p : Nat} (at_ : v.offset b a n = some p) {i : Nat} (lt : i < n) :
    mapped b (a+i) = some (byte b (p+i)) := by
  obtain ⟨h,mem,low,some_,high,le,rfl⟩ := offset_header r at_
  unfold mapped
  rw [covers_first k mem (covers_inside (by omega) (by omega)),Option.map_some,ite_eq_left (by omega)]
  congr 2
  omega

theorem offset_number (r : Reads b v) (k : Loads moves b) {a n p : Nat} (at_ : v.offset b a n = some p) :
    Memory.number (fun a => (mapped b a).map .byte) a n = some (num b p n) := by
  have all : ∀ i ∈ List.range n, mapped b (a+i) = some (byte b (p+i)) := fun i hi => offset_mapped r k at_ (List.mem_range.mp hi)
  unfold Memory.number num
  generalize List.range n = is at all
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldr_cons,ih fun j hj => all j (List.mem_cons_of_mem _ hj),all i List.mem_cons_self,Option.map_some]

/-- A segment with these flags has the span. -/
theorem allows_header (r : Reads b v) {flags a n : Nat} (ok : v.allows flags a n = true) :
    ∃ h ∈ loads b, h.flags &&& flags = flags ∧ h.address ≤ a ∧ a+n ≤ h.address+h.size := by
  unfold View.allows at ok
  rw [r.access,List.any_map,List.any_eq_true] at ok
  obtain ⟨h,mem,ok⟩ := ok
  simp only [Function.comp_apply,Header.segment,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ⟨h,mem_loads.mpr ⟨mem,ok.1.1.1⟩,ok.1.1.2,ok.1.2,ok.2⟩

theorem access_header (k : Loads moves b) {h : Header} (mem : h ∈ loads b) {a : Nat} (low : h.address ≤ a) (high : a < h.address+h.size) :
    access b a = h.flags := by
  unfold access
  rw [covers_first k mem (covers_inside low high)]
  rfl

theorem allows_access (r : Reads b v) (k : Loads moves b) {flags a n : Nat} (ok : v.allows flags a n = true) {i : Nat} (lt : i < n) :
    access b (a+i) &&& flags = flags := by
  obtain ⟨h,mem,has,low,high⟩ := allows_header r ok
  rw [access_header k mem (by omega) (by omega)]
  exact has

/-- Zeros, stored or not. -/
theorem zeros_mapped (r : Reads b v) (k : Loads moves b) {a n : Nat} (ok : v.zeros b a n = true) {i : Nat} (lt : i < n) :
    mapped b (a+i) = some 0 := by
  unfold View.zeros at ok
  rcases Bool.or_eq_true_iff.mp ok with ok | ok
  · rw [r.access,List.any_map,List.any_eq_true] at ok
    obtain ⟨h,mem,ok⟩ := ok
    simp only [Function.comp_apply,Header.segment,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    have mem := mem_loads.mpr ⟨mem,ok.1.1⟩
    unfold mapped
    rw [covers_first k mem (covers_inside (by omega) (by omega)),Option.map_some,ite_eq_right (by omega)]
  · cases at_ : v.offset b a n with
    | none => rw [at_] at ok; simp only [beq_iff_eq] at ok; omega
    | some p =>
      rw [at_] at ok
      rw [offset_mapped r k at_ lt]
      have fits : p+n ≤ b.size := (Mapping.mapRange_sound at_).2
      have size : b.data.size = b.size := rfl
      have := Array.all_eq_true.mp ok i (by simp [ByteArray.data_extract]; omega)
      simp only [ByteArray.data_extract,Array.getElem_extract,beq_iff_eq] at this
      unfold byte
      rw [dite_eq_left (show p+i < b.size by omega)]
      exact congrArg (some ∘ UInt8.toNat) this

/-! ## The startup code of a static program -/

/-- The words that the resolvers fill, as the short description has them. -/
def choicesOf (v : View) : List Choice := v.entries.map fun e => ⟨e.site,e.addend⟩

/-- What glibc's `apply_irel` needs: each record is for a resolver, and has a word that the program can write. -/
structure Resolves (first last : Nat) (v : View) : Prop where
  all : v.entries.length = (last-first)/24
  each : ∀ e ∈ v.entries, e.code = 37 ∧ e.row = 0 ∧ v.allows 2 e.site 8 = true

private theorem filterMap_whole {f : α → Option β} : ∀ {xs : List α}, (xs.filterMap f).length = xs.length →
    ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, f x = some y ∧ (xs.filterMap f)[i]? = some y
  | [], _, _, _, h => by simp at h
  | x::xs, len, i, z, h => by
    have le := List.length_filterMap_le f xs
    cases here : f x with
    | none => rw [List.filterMap_cons_none here] at len; simp at len; omega
    | some y =>
      rw [List.filterMap_cons_some here] at len ⊢
      cases i with
      | zero => cases h; exact ⟨y,here,rfl⟩
      | succ i => exact filterMap_whole (by simpa using len) i z (by simpa using h)

private theorem word_num {p a : Nat} (all : ∀ i < 8, mapped b (a+i) = some (byte b (p+i))) :
    (List.range 8).foldr (fun i v => (mapped b (a+i)).getD 0 + 256*v) 0 = num b p 8 := by
  unfold num
  have all : ∀ i ∈ List.range 8, mapped b (a+i) = some (byte b (p+i)) := fun i hi => all i (List.mem_range.mp hi)
  generalize List.range 8 = is at all
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldr_cons,ih fun j hj => all j (List.mem_cons_of_mem _ hj),all i List.mem_cons_self,Option.getD_some]

attribute [local irreducible] num byte in
theorem started_choices {first last : Nat} (r : Reads b v) (k : Loads moves b) (s : Started b first last v) (all : Resolves first last v) :
    Choices b first last (choicesOf v) := by
  obtain ⟨le,whole⟩ := s.whole
  have len := all.all
  refine ⟨by unfold choicesOf; rw [List.length_map]; omega,?_⟩
  rcases s.entries with ⟨_,none_⟩ | ⟨_,off,at_,rows⟩
  · simp [choicesOf,none_]
  · intro ⟨x,i⟩ mem
    rw [List.mem_zipIdx_iff_getElem?] at mem
    simp only [choicesOf,List.getElem?_map,Option.map_eq_some_iff] at mem
    obtain ⟨e,he,rfl⟩ := mem
    have lt : i < (last-first)/24 := by rw [← len]; exact (List.getElem?_eq_some_iff.mp he).1
    have sound := all.each e (List.mem_of_getElem? he)
    rw [rows] at len he
    obtain ⟨y,hy,again⟩ := filterMap_whole (by rw [List.length_range]; exact len) i i (by rw [List.getElem?_range lt])
    cases Option.some.inj (he.symm.trans again)
    dsimp only at hy
    split at hy
    · cases hy
    · cases hy
      have at_ : ∀ j < last-first, mapped b (first+j) = some (byte b (off+j)) := fun j lt => offset_mapped r k at_ lt
      obtain ⟨code,row,write⟩ := sound
      dsimp only at code row write ⊢
      have word : ∀ d, d+8 ≤ 24 → (List.range 8).foldr (fun i_1 v => (mapped b (first+24*i+d+i_1)).getD 0 + 256*v) 0 = num b (off+24*i+d) 8 :=
        fun d hd => word_num fun j hj => by
          rw [show first+24*i+d+j = first+(24*i+d+j) by omega,at_ _ (by omega)]
          congr 2; omega
      refine ⟨word 0 (by omega),(word 8 (by omega)).trans ?_,word 16 (by omega),fun j hj => allows_access r k write hj⟩
      generalize num b (off+24*i+8) 8 = z at code row
      omega

/-- The startup code leaves these bytes alone. -/
def Still (v : View) (a n : Nat) : Prop := ∀ e ∈ v.entries, e.site+8 ≤ a ∨ a+n ≤ e.site

theorem fixed_still {a n : Nat} (still : Still v a n) {i : Nat} (lt : i < n) :
    (Image.fixed b (choicesOf v)).memory (a+i) = (mapped b (a+i)).map .byte := by
  unfold Image.fixed Memory.choose
  have none_ : (choicesOf v).find? (fun c => decide (c.site ≤ a+i) && decide (a+i < c.site+8)) = none := by
    rw [List.find?_eq_none]
    intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    have := still e he
    simp; omega
  simp only [none_]

theorem fixed_number (r : Reads b v) (k : Loads moves b) {a n p : Nat} (at_ : v.offset b a n = some p) (still : Still v a n) :
    (Image.fixed b (choicesOf v)).memory.number a n = some (num b p n) := by
  rw [← offset_number r k at_]
  unfold Memory.number
  have all : ∀ i ∈ List.range n, (Image.fixed b (choicesOf v)).memory (a+i) = (mapped b (a+i)).map .byte :=
    fun i hi => fixed_still still (List.mem_range.mp hi)
  generalize List.range n = is at all
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.foldr_cons,ih fun j hj => all j (List.mem_cons_of_mem _ hj),all i List.mem_cons_self]

theorem fixed_word (r : Reads b v) (k : Loads moves b) {a p : Nat} (at_ : v.offset b a 8 = some p) (still : Still v a 8) :
    (Image.fixed b (choicesOf v)).memory.word a = some (.number (num b p 8)) := by
  unfold Memory.word
  have first := fixed_still (b := b) still (i := 0) (by decide)
  rw [Nat.add_zero] at first
  rw [first,show mapped b a = some (byte b p) from offset_mapped r k at_ (i := 0) (by decide),fixed_number r k at_ still]
  rfl

/-- After startup, the word at the place of a record holds the choice of its resolver. -/
theorem fixed_chosen (apart : v.entries.Pairwise fun e f => e.site+8 ≤ f.site ∨ f.site+8 ≤ e.site) {e : SystemLink.Entry} (mem : e ∈ v.entries) :
    (Image.fixed b (choicesOf v)).memory.word e.site = some (.chosen e.addend) := by
  have here : ∀ i < 8, (Image.fixed b (choicesOf v)).memory (e.site+i) = some (.chosen e.addend i) := by
    intro i lt
    have found : (choicesOf v).find? (fun c => decide (c.site ≤ e.site+i) && decide (e.site+i < c.site+8)) = some ⟨e.site,e.addend⟩ := by
      unfold choicesOf
      generalize v.entries = es at apart mem
      induction es with
      | nil => cases mem
      | cons f es ih =>
        obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [List.map_cons,List.find?_cons]
          simp [lt]
        · have := first e mem
          rw [List.map_cons,List.find?_cons,show (decide (f.site ≤ e.site+i) && decide (e.site+i < f.site+8)) = false by simp; omega]
          exact ih rest mem
    unfold Image.fixed Memory.choose
    simp only [found,Nat.add_sub_cancel_left]
  unfold Memory.word
  rw [show (Image.fixed b (choicesOf v)).memory e.site = some (.chosen e.addend 0) from here 0 (by decide)]
  have all : ((List.range 8).all fun i => (Image.fixed b (choicesOf v)).memory (e.site+i) == some (.chosen e.addend i)) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [here i (List.mem_range.mp hi)]
    exact beq_self_eq_true _
  simp only [all,ite_true]

end Short
