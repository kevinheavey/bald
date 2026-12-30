import ShortLiftProofs
import SystemLinkMeaning

/-! The detailed description of a program implies the short one, for programs that run without a loader, at a fixed address or
anywhere. This is the part about references: if `Case.field` accepts a field, the field means in memory what the short description asks for. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat}

/-- The number of bytes of a jump through a word, with what can come before it. -/
def jumpSize (c : Case) (a : Nat) : Nat := c.skip a-a+if c.has (c.skip a) [0xf2] then 7 else 6

/-- A program that runs without a loader, `β` bytes behind the addresses of its file. Either it has a fixed address and its startup code calls the
resolvers of a list, or it can be anywhere and applies its own relocations. -/
structure Alone (c : Case) (β : Nat) : Prop where
  reads : Reads c.bytes c.view
  loads : Loads (c.view.kind != 2) c.bytes
  codes : ∀ e ∈ c.view.entries, e.code = 37 ∨ c.view.kind ≠ 2 ∧ e.code = 8
  writes : ∀ e ∈ c.view.entries, c.view.allows 2 e.site 8 = true
  shared : c.shared = false
  /-- No script places anything. -/
  plain : c.options.script = none
  /-- There is no loader to find a name. -/
  free : ∀ k, c.dynamic k = false
  /-- The list for the startup code of a program at a fixed address. -/
  begins : c.view.kind = 2 → ∃ first last, c.places.startup = some (first,last) ∧ Started c.bytes first last c.view ∧ Resolves first last c.view
  own : c.view.kind ≠ 2 → c.places.startup = none ∧ View.read c.bytes .x86 none = .ok c.view
  fixed : c.view.kind = 2 → β = 0
  small : β ≤ 2^46
  round : 2^21 ∣ β

/-- The program in memory, at the addresses of its file. -/
def image (c : Case) (β : Nat) : Image := if c.view.kind = 2 then .fixed c.bytes (choicesOf c.view) else .near c.bytes β

/-- The program in memory, where it is. -/
abbrev running (c : Case) (β : Nat) : Image := (image c β).lift β

theorem running_word (a : Nat) : (running c β).memory.word (β+a) = ((image c β).memory.word a).map (·.lift β) := lift_word a

theorem image_file : (image c β).file = c.bytes := by unfold image; split <;> rfl
theorem image_access : (image c β).access = Short.access c.bytes := by unfold image; split <;> rfl
theorem image_headers : (image c β).headers = headers c.bytes := by unfold image; split <;> rfl
theorem image_entry : (image c β).entry = num c.bytes 24 8 := by unfold image; split <;> rfl

theorem any_some {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x,rfl,h⟩

theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  unfold guard
  split <;> simp_all [failure]

theorem number_two {m : Memory} {p x y : Nat} (a : m p = some (.byte x)) (b : m (p+1) = some (.byte y)) : m.number p 2 = some (x+256*y) := by
  simp [Memory.number,List.range,List.range.loop,a,b]

/-- A part of some stored bytes is at the same distance in the file. -/
theorem near_part {a n p d m : Nat} (near : c.near a n = some p) (fits : d+m ≤ n) (some_ : 0 < m) : c.near (a+d) m = some (p+d) := by
  unfold Case.near View.offset at near ⊢
  exact Mapping.mapRange_subrange c.file.read.layout near d m (by omega) fits

/-- The file has this byte there, and nothing changes it. -/
def Firm (c : Case) (a v : Nat) : Prop := ∃ p, c.near a 1 = some p ∧ Still c.view a 1 ∧ byte c.bytes p = v

theorem firm_once {a v w : Nat} (x : Firm c a v) (y : Firm c a w) : v = w := by
  obtain ⟨p,one,_,rfl⟩ := x
  obtain ⟨q,two,_,rfl⟩ := y
  cases one.symm.trans two
  rfl

namespace Alone

theorem written {v : View} {b : ByteArray} (machine : v.machine = .x86) {e : SystemLink.Entry} (code : e.code = 37 ∨ e.code = 8) : v.written b e = 8 := by
  unfold View.written
  rw [machine]
  rcases code with code | code <;> rw [code] <;> rfl

theorem code (h : Alone c β) {e : SystemLink.Entry} (mem : e ∈ c.view.entries) : e.code = 37 ∨ e.code = 8 := (h.codes e mem).imp_right (·.2)

theorem size (h : Alone c β) {e : SystemLink.Entry} (mem : e ∈ c.view.entries) : c.view.written c.bytes e = 8 := written h.reads.machine (h.code mem)

theorem apart (h : Alone c β) : c.view.entries.Pairwise fun e f => e.site+8 ≤ f.site ∨ f.site+8 ≤ e.site := by
  refine (List.pairwise_map.mp (List.pairwise_append.mp c.file.read.apart).1).imp_of_mem fun he hf far => ?_
  dsimp only at far
  rwa [show c.file.view.written c.file.bytes _ = 8 from h.size he,show c.file.view.written c.file.bytes _ = 8 from h.size hf] at far

theorem still (h : Alone c β) {a n : Nat} (ok : c.file.still a n = true) : Still c.view a n := by
  intro e mem
  unfold File.still at ok
  have := List.all_eq_true.mp ok (e.site,c.view.written c.bytes e) (List.mem_append_left _ (List.mem_map.mpr ⟨e,mem,rfl⟩))
  rw [h.size mem] at this
  simpa using this

/-- The program relocates itself. -/
theorem owns (h : Alone c β) (moves : c.view.kind ≠ 2) : Own (moves := c.view.kind != 2) c.bytes c.view := ⟨h.loads.toMappable,(h.own moves).2,fun _ => h.code,h.apart⟩

theorem still_byte (h : Alone c β) {a n : Nat} (s : Still c.view a n) {i : Nat} (lt : i < n) : (image c β).memory (a+i) = (mapped c.bytes (a+i)).map .byte := by
  unfold image
  split
  · exact fixed_still s lt
  · rename_i moves; exact near_still (h.owns moves) s lt

theorem chosen (h : Alone c β) {e : SystemLink.Entry} (mem : e ∈ c.view.entries) (code : e.code = 37) : (image c β).memory.word e.site = some (.chosen e.addend) := by
  unfold image
  split
  · exact fixed_chosen h.apart mem
  · rename_i moves; exact near_chosen (h.owns moves) mem code

/-- A word that the program moves with itself. -/
theorem moved (h : Alone c β) {e : SystemLink.Entry} (mem : e ∈ c.view.entries) (code : e.code = 8) : c.view.kind ≠ 2 ∧
    (image c β).memory.word e.site = some (.number ((β+e.addend) % 2^64)) := by
  rcases h.codes e mem with no | ⟨moves,_⟩
  · omega
  · refine ⟨moves,?_⟩
    unfold image
    rw [ite_eq_right moves]
    exact near_moved (h.owns moves) mem code

theorem still_part {v : View} {a n d m : Nat} (s : Still v a n) (fits : d+m ≤ n) : Still v (a+d) m := fun e mem => by
  have := s e mem
  omega

theorem number (h : Alone c β) {a n v : Nat} (at_ : c.number a n = some v) (s : Still c.view a n) :
    (image c β).memory.number a n = some v := by
  obtain ⟨p,near,rfl⟩ := Option.map_eq_some_iff.mp at_
  rw [num_eq,← offset_number h.reads h.loads near]
  unfold Memory.number
  have all : ∀ i ∈ List.range n, (image c β).memory (a+i) = (mapped c.bytes (a+i)).map .byte := fun i hi => h.still_byte s (List.mem_range.mp hi)
  generalize List.range n = is at all
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.foldr_cons,ih fun j hj => all j (List.mem_cons_of_mem _ hj),all i List.mem_cons_self]

/-- The same where the program is. -/
theorem raised (h : Alone c β) {a n v : Nat} (at_ : c.number a n = some v) (s : Still c.view a n) :
    (running c β).memory.number (β+a) n = some v := (lift_number ..).trans (h.number at_ s)

theorem byte_there (h : Alone c β) {a n p : Nat} (near : c.near a n = some p) (s : Still c.view a n) {i : Nat} (lt : i < n) :
    (image c β).memory (a+i) = some (.byte (byte c.bytes (p+i))) := by
  rw [h.still_byte s lt,offset_mapped h.reads h.loads near lt]
  rfl

theorem word (h : Alone c β) {a p : Nat} (near : c.near a 8 = some p) (s : Still c.view a 8) : (image c β).memory.word a = some (.number (num c.bytes p 8)) := by
  unfold Memory.word
  have first := h.byte_there near s (i := 0) (by decide)
  have number := h.number (a := a) (n := 8) (v := Elf.number c.bytes p 8) (by unfold Case.number; rw [near]; rfl) s
  rw [Nat.add_zero] at first
  rw [first,number,num_eq]
  rfl

/-- The segments end before the largest address of a program. -/
theorem low (h : Alone c β) {a : Nat} (there : (image c β).memory a ≠ none) : a < 2^47 := by
  have site : ∀ e ∈ c.view.entries, e.site+8 ≤ 2^46 := fun e mem => by
    obtain ⟨g,gm,_,_,le⟩ := allows_header h.reads (h.writes e mem)
    have := (h.loads.fits g gm).2.2.2.2
    omega
  by_cases s : Still c.view a 1
  · have := h.still_byte s (i := 0) (by decide)
    rw [Nat.add_zero] at this
    rw [this] at there
    cases at_ : mapped c.bytes a with
    | none => rw [at_] at there; exact absurd rfl there
    | some v =>
      obtain ⟨g,found,_⟩ := Option.map_eq_some_iff.mp at_
      have mem := List.mem_of_find?_eq_some found
      have covers := covers_iff.mp (List.find?_some (p := fun h : Header => h.covers a) found)
      have := (h.loads.fits g mem).2.2.2.2
      have := covers.2
      unfold up page at this
      omega
  · apply Classical.byContradiction
    intro high
    refine s fun e mem => .inl ?_
    have := site e mem
    omega

theorem low_word (h : Alone c β) {a : Nat} {w : Word} (at_ : (image c β).memory.word a = some w) : a < 2^47 := by
  refine h.low fun none_ => ?_
  unfold Memory.word at at_
  rw [none_] at at_
  have : (image c β).memory.number a 8 = none := by simp [Memory.number,List.range,List.range.loop,none_]
  rw [this] at at_
  cases at_

theorem low_jump (h : Alone c β) {x : Inputs} {l : Layout} {a : Nat} {w : Word} (j : l.Jumps x (image c β).memory a w) : a < 2^47 := by
  obtain ⟨front,_,_,op,_⟩ := j
  refine Nat.lt_of_le_of_lt (Nat.le_add_right a front.length) (h.low fun none_ => ?_)
  simp [Memory.number,List.range,List.range.loop,none_] at op

theorem there (h : Alone c β) {a v : Nat} (f : Firm c a v) : (image c β).memory a = some (.byte v) := by
  obtain ⟨p,near,still,rfl⟩ := f
  exact h.byte_there near still (i := 0) (by decide)

theorem has_firm {a : Nat} {code : List Nat} (ok : c.has a code = true) (s : Still c.view a code.length)
    {i : Nat} (lt : i < code.length) : Firm c (a+i) code[i]! := by
  obtain ⟨p,near,same⟩ := any_some (Case.has_near (by omega) ok)
  refine ⟨p+i,near_part near (d := i) (m := 1) (by omega) (by decide),still_part s (by omega),?_⟩
  have := congrArg (·[i]!) (beq_iff_eq.mp same)
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.getD_some,byte_eq] at this ⊢
  rw [this]

theorem has_there (h : Alone c β) {a : Nat} {code : List Nat} (ok : c.has a code = true) (s : Still c.view a code.length)
    {i : Nat} (lt : i < code.length) : (image c β).memory (a+i) = some (.byte code[i]!) := h.there (has_firm ok s lt)

theorem displacement (h : Alone c β) {a : Nat} {d : Int} (at_ : c.displacement a 4 = some d) (s : Still c.view a 4) (addend : Int) :
    (image c β).memory.names a 4 addend = some ((d+a-addend) % 2^64).toNat := by
  obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp at_
  unfold Memory.names
  rw [h.number read s]
  rfl

theorem leads (h : Alone c β) {a t : Nat} (at_ : c.leads a = some t) (s : Still c.view a 4) :
    (image c β).memory.names a 4 (-4) = some t := by
  obtain ⟨d,read,rfl⟩ := Option.map_eq_some_iff.mp at_
  rw [h.displacement read s]
  congr 3
  omega

/-- No resolver fills a word in the segment of a constant. -/
theorem constant_still (h : Alone c β) {a n flags b m p : Nat} (ok : c.constant a n flags = true) (near : c.near b m = some p)
    (low : a ≤ b) (high : b < a+n) : Still c.view b m := by
  simp only [Case.constant,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨allows,sealed⟩,_⟩ := ok
  intro e mem
  apply Classical.byContradiction
  intro hit
  obtain ⟨g,gm,_,g1,g2⟩ := allows_header h.reads allows
  obtain ⟨k,km,k1,k2,k3,k4,_⟩ := offset_header h.reads near
  obtain ⟨w,wm,w0,w1,w2⟩ := allows_header h.reads (h.writes e mem)
  have same : ∀ {x y : Header} {i : Nat}, x ∈ Short.loads c.bytes → y ∈ Short.loads c.bytes → x.address ≤ i → i < x.address+x.size → y.address ≤ i →
      i < y.address+y.size → x = y := fun xm ym x1 x2 y1 y2 =>
    Option.some.inj ((covers_first h.loads xm (covers_inside x1 x2)).symm.trans (covers_first h.loads ym (covers_inside y1 y2)))
  have : g = k := same gm km (i := b) (by omega) (by omega) (by omega) (by omega)
  subst this
  have : w = g := same wm gm (i := max b e.site) (by omega) (by omega) (by omega) (by omega)
  subst this
  rw [c.writable_plain h.plain] at sealed
  rw [h.reads.access,List.any_map,List.any_eq_false] at sealed
  refine sealed w (mem_loads.mp wm).1 ?_
  simp only [Function.comp_apply,Header.segment,(mem_loads.mp wm).2]
  simp only [w0]
  simp
  omega

/-! ## The PLT -/

theorem request_indirect (h : Alone c β) {e : SystemLink.Entry} (code : e.code = 37) : c.view.machine.request e.code = some .indirect := by
  rw [h.reads.machine,code]
  rfl

theorem request_relative (h : Alone c β) {e : SystemLink.Entry} (code : e.code = 8) : c.view.machine.request e.code = some .relative := by
  rw [h.reads.machine,code]
  rfl

theorem word_relative (h : Alone c β) {site : Nat} {e : SystemLink.Entry} (hit : c.view.sites[site]? = some e) (code : e.code = 8) :
    c.view.word c.bytes site = some (.moved e.addend) := by
  unfold View.word
  simp only [hit,h.request_relative code]

theorem word_indirect (h : Alone c β) {site : Nat} {e : SystemLink.Entry} (hit : c.view.sites[site]? = some e) (code : e.code = 37) :
    c.view.word c.bytes site = none := by
  unfold View.word
  simp only [hit,h.request_indirect code]

/-- A word that `Case.bound` accepts is one that the resolver of this function fills. -/
theorem bound_entry (h : Alone c β) {site : Nat} {k : Key} (ok : c.bound site k = true) : ∃ e ∈ c.view.entries, e.site = site ∧ e.code = 37 ∧
    ∀ g n off, c.place k = .inside g n off → c.home (g,n) off = some e.addend := by
  unfold Case.bound at ok
  cases hit : c.view.sites[site]? with
  | none => rw [hit] at ok; cases ok
  | some e =>
    obtain ⟨mem,site_⟩ := c.file.read.listed hit
    rcases h.code mem with code | code
    · simp only [hit,h.request_indirect code,h.word_indirect hit code,beq_self_eq_true,Bool.and_true] at ok
      split at ok
      · refine ⟨e,mem,site_,code,fun g n off place => ?_⟩
        rw [place] at ok
        exact beq_iff_eq.mp ok
      · cases ok
    · simp only [hit,h.request_relative code,h.word_relative hit code,show (some SystemLink.LoaderRequest.relative == some .indirect) = false by decide,Bool.and_false] at ok
      cases ok

theorem bound_word (h : Alone c β) {site f : Nat} {k : Key} (ok : c.bound site k = true) {g n off : Nat} (place : c.place k = .inside g n off)
    (home : c.home (g,n) off = some f) : (image c β).memory.word site = some (.chosen f) := by
  obtain ⟨e,mem,rfl,code,is⟩ := h.bound_entry ok
  cases home.symm.trans (is g n off place)
  exact h.chosen mem code

/-- The function of a word that a resolver fills is in the program. -/
theorem bound_home (h : Alone c β) {site : Nat} {k : Key} (ok : c.bound site k = true) {g n off : Nat} (place : c.place k = .inside g n off) :
    ∃ f, c.home (g,n) off = some f :=
  let ⟨_,_,_,_,is⟩ := h.bound_entry ok
  ⟨_,is g n off place⟩

theorem calls_home (h : Alone c β) {a : Nat} {k : Key} {seen : Bool} (ok : c.calls a k seen = true) {g n off : Nat} (place : c.place k = .inside g n off) :
    ∃ f, c.home (g,n) off = some f := by
  obtain ⟨site,_,ok⟩ := any_some ok
  have ok := (Bool.and_eq_true_iff.mp ok).1
  exact h.bound_home ok place

/-- What `Case.calls` accepts is code that jumps to the choice of the function's resolver. -/
theorem jumps {x : Inputs} {l : Layout} (h : Alone c β) {a f : Nat} {k : Key} {seen : Bool} (ok : c.calls a k seen = true) {g n off : Nat}
    (place : c.place k = .inside g n off) (home : c.home (g,n) off = some f) (ten : c.plan.kind k = 10)
    (alone : ∀ s, c.foreign s = true → l.Quiet x s) : l.Jumps x (image c β).memory a (.chosen f) := by
  obtain ⟨site,entry,bound⟩ := any_some ok
  obtain ⟨bound,free⟩ := Bool.and_eq_true_iff.mp bound
  have quiet : l.Quiet x site := by
    refine alone site ?_
    unfold Case.indirect at free
    rw [ten,h.free] at free
    simpa using free
  have chosen := h.bound_word bound place home
  unfold Case.entry at entry
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,Option.pure_def,Option.some.injEq] at entry
  obtain ⟨_,good,s,jump,_,_,rfl⟩ := entry
  have solid : c.constant a (jumpSize c a) 5 = true := (Bool.and_eq_true_iff.mp good).1
  have there : ∀ {p : Nat} {code : List Nat}, c.has p code = true → a ≤ p → p < a+jumpSize c a → ∀ i < code.length, (image c β).memory (p+i) = some (.byte code[i]!) :=
    fun has low high i lt => by
      obtain ⟨_,near,_⟩ := any_some (Case.has_near (by omega) has)
      exact h.has_there has (h.constant_still solid near low high) lt
  have go : ∀ {p : Nat}, a ≤ p → p+6 = a+jumpSize c a → c.has p [0xff,0x25] = true → c.leads (p+2) = some s → (image c β).memory.number p 2 = some 0x25ff ∧
      ∃ d ∈ (image c β).memory.number (p+2) 4, let q := (p+6+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64
        (image c β).memory.word q = some (.chosen f) ∧ l.Quiet x q := by
    intro p low high code to
    refine ⟨number_two (there code low (by omega) 0 (by decide)) (there code low (by omega) 1 (by decide)),?_⟩
    obtain ⟨_,dist,to⟩ := Option.map_eq_some_iff.mp to
    obtain ⟨d,read,rfl⟩ := Option.map_eq_some_iff.mp dist
    obtain ⟨q,near,_⟩ := Option.map_eq_some_iff.mp read
    refine ⟨d,h.number read (h.constant_still solid near (by omega) (by omega)),?_⟩
    suffices (p+6+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64 = s by
      dsimp only
      rw [this]
      exact ⟨chosen,quiet⟩
    rw [← to]
    unfold Case.signed
    by_cases small : d < 2^31
    · rw [ite_eq_left small,ite_eq_left (show d < 2^(8*4-1) from small)]; omega
    · rw [ite_eq_right small,ite_eq_right (show ¬d < 2^(8*4-1) from small)]; omega
  unfold Case.jump at jump
  unfold jumpSize at go there
  unfold Case.skip at go there jump
  unfold Layout.Jumps
  by_cases e : c.has a Case.endbr = true <;> simp only [e,ite_true,ite_false,Bool.false_eq_true] at go there jump
  · have front := there e (Nat.le_refl a) (by omega)
    by_cases b : c.has (a+4) [0xf2] = true <;> simp only [b,ite_true,ite_false,Bool.false_eq_true] at go there jump
    · split at jump
      · rename_i code
        refine ⟨[0xf3,0x0f,0x1e,0xfa,0xf2],by simp,fun i lt => ?_,go (p := a+5) (by omega) (by omega) code jump⟩
        by_cases last : i < 4
        · rw [front i last]; congr 2
          match i,last with | 0,_ | 1,_ | 2,_ | 3,_ => rfl
        · obtain rfl : i = 4 := by simp at lt; omega
          exact there b (by omega) (by omega) 0 (by decide)
      · cases jump
    · split at jump
      · rename_i code
        exact ⟨[0xf3,0x0f,0x1e,0xfa],by simp,front,go (p := a+4) (by omega) (by omega) code jump⟩
      · cases jump
  · by_cases b : c.has a [0xf2] = true <;> simp only [b,ite_true,ite_false,Bool.false_eq_true] at go there jump
    · split at jump
      · rename_i code
        exact ⟨[0xf2],by simp,there b (by omega) (by omega),go (p := a+1) (by omega) (by omega) code jump⟩
      · cases jump
    · split at jump
      · rename_i code
        exact ⟨[],by simp,fun i lt => absurd lt (Nat.not_lt_zero i),go (p := a) (by omega) (by omega) code jump⟩
      · cases jump

/-- The same where the program is. -/
theorem leaps {x : Inputs} {l : Layout} (h : Alone c β) {a f : Nat} {k : Key} {seen : Bool} (ok : c.calls a k seen = true) {g n off : Nat}
    (place : c.place k = .inside g n off) (home : c.home (g,n) off = some f) (ten : c.plan.kind k = 10)
    (alone : ∀ s, c.foreign s = true → l.Quiet x s) : a < 2^47 ∧ (l.shift β).Jumps x (running c β).memory (β+a) (.chosen (β+f)) :=
  have j := h.jumps ok place home ten alone
  ⟨h.low_jump j,lift_jumps h.small (fun _ => h.low) j⟩

end Alone

/-! ## Numbers in fields -/

theorem number_small {m : Memory} (small : ∀ a v, m a = some (.byte v) → v < 256) {p n raw : Nat} (ok : m.number p n = some raw) : raw < 256^n := by
  have all : ∀ (is : List Nat) (raw : Nat), is.foldr (fun i v => match m (p+i), v with
      | some (.byte c), some v => some (c+256*v)
      | _, _ => none) (some 0) = some raw → raw < 256^is.length := by
    intro is
    induction is with
    | nil => intro raw ok; cases ok; decide
    | cons i is ih =>
      intro raw ok
      rw [List.foldr_cons] at ok
      split at ok
      · rename_i c v here rest
        cases ok
        have := ih v rest
        have := small _ _ here
        rw [List.length_cons,Nat.pow_succ]
        omega
      · cases ok
  have := all (List.range n) raw ok
  rwa [List.length_range] at this

theorem holds_wrap {m : Memory} {p raw : Nat} {v : Int} (small : raw < 256^8) (read : m.number p 8 = some raw) (same : (v-raw) % 2^64 = 0) : m.holds p 8 .wrap v := by
  refine ⟨read.trans ?_,trivial⟩
  congr 1
  omega

theorem holds_unsigned {m : Memory} {p n raw : Nat} {v : Int} (small : raw < 256^n) (read : m.number p n = some raw) (size : n = 1 ∨ n = 2 ∨ n = 4)
    (same : (v-raw) % 2^64 = 0) : m.holds p n .unsigned v := by
  rcases size with rfl | rfl | rfl <;> refine ⟨read.trans ?_,?_⟩ <;> first | (congr 1; omega) | (dsimp only; omega)

theorem holds_signed {m : Memory} {p n raw : Nat} {v : Int} (small : raw < 256^n) (read : m.number p n = some raw) (size : n = 1 ∨ n = 2 ∨ n = 4)
    (same : (v-Case.signed n raw) % 2^64 = 0) : m.holds p n .signed v := by
  unfold Case.signed at same
  rcases size with rfl | rfl | rfl <;> refine ⟨read.trans ?_,?_⟩ <;> first | (congr 1; split at same <;> omega) | (dsimp only [signed]; split at same <;> split <;> omega)

theorem holds_either {m : Memory} {p n raw : Nat} {v : Int} (small : raw < 256^n) (read : m.number p n = some raw) (size : n = 1 ∨ n = 2 ∨ n = 4)
    (same : (v-raw) % 2^64 = 0 ∨ (v-Case.signed n raw) % 2^64 = 0) : m.holds p n .either v := by
  rcases same with same | same
  · obtain ⟨a,b⟩ := holds_unsigned small read size same
    exact ⟨a,.inl b⟩
  · obtain ⟨a,b⟩ := holds_signed small read size same
    refine ⟨a,?_⟩
    unfold Case.signed at same
    dsimp only [signed] at b ⊢
    rcases size with rfl | rfl | rfl <;> split at same <;> split at b <;> omega

/-! ## A field -/

/-- The number `n-m` as an address. -/
def less (n m : Int) : Nat := ((n-m) % 2^64).toNat

theorem less_small (n m : Int) : less n m < 2^64 := by unfold less; omega

/-- A distance from a place that moved leads to a place that moved. -/
theorem less_moved {v n : Int} (small : β ≤ 2^46) (low : less v n < 2^47) : less (β+v) n = β+less v n := by
  unfold less at *
  omega

/-- The word in the GOT that a field names, if its instruction is still that of the input. `Case.slots` looks at these. -/
def slotAt (c : Case) (base file : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc) : Option Nat := do
  let rule ← SystemLink.X86.rule r.code
  let from_ ← match rule.value with
    | .slotRelative .address | .slotRelative .threadOffset => some (base+r.offset)
    | .slotOffset _ => c.table
    | _ => none
  let kept := (r.offset,rule.width)
  guard (if Case.threadCode r.code then (c.access base file d r none none).any (·.change == kept) else c.field base file d r rule == some kept)
  return less ((from_ : Nat)+(← c.displacement (base+r.offset) rule.width)) r.addend

theorem slotAt_offset {base file : Nat} {d : SystemLink.Contribution} {r : SystemLink.Reloc} {width raw got : Nat} {fit : CoreLink.Patch.Fit}
    (known : SystemLink.X86.rule r.code = some (.whole (.slotOffset .address) width fit)) (ordinary : Case.threadCode r.code = false)
    (read : c.number (base+r.offset) width = some raw) (table : c.table = some got)
    (ok : c.field base file d r (.whole (.slotOffset .address) width fit) = some (r.offset,width)) :
    slotAt c base file d r = some (less ((got : Int)+Case.signed width raw) r.addend) := by
  have ok : c.field base file d r (.whole (.slotOffset .address) width fit) == some (r.offset,width) := beq_iff_eq.mpr ok
  unfold slotAt Case.displacement
  simp only [known,ordinary,read,table,bind,Option.bind,Option.map_some,SystemLink.Rule.whole,Bool.false_eq_true,ite_false] at ok ⊢
  rw [guard_some (u := ()).mpr ok]
  rfl

theorem slotAt_relative {base file : Nat} {d : SystemLink.Contribution} {r : SystemLink.Reloc} {width raw : Nat} {fit : CoreLink.Patch.Fit}
    (known : SystemLink.X86.rule r.code = some (.whole (.slotRelative .address) width fit)) (ordinary : Case.threadCode r.code = false)
    (read : c.number (base+r.offset) width = some raw)
    (ok : c.field base file d r (.whole (.slotRelative .address) width fit) = some (r.offset,width)) :
    slotAt c base file d r = some (less (((base+r.offset : Nat) : Int)+Case.signed width raw) r.addend) := by
  have ok : c.field base file d r (.whole (.slotRelative .address) width fit) == some (r.offset,width) := beq_iff_eq.mpr ok
  unfold slotAt Case.displacement
  simp only [known,ordinary,read,bind,Option.bind,Option.map_some,SystemLink.Rule.whole,Bool.false_eq_true,ite_false] at ok ⊢
  rw [guard_some (u := ()).mpr ok]
  rfl

/-- The field belongs to a `call` or `jmp`. -/
def calling (d : SystemLink.Contribution) (r : SystemLink.Reloc) : Bool :=
  r.offset != 0 && d.code && [0xe8,0xe9].contains (Elf.bytes d.data (r.offset-1)) && r.addend == -4

/-- The size of a symbol's definition. -/
def extentOf (c : Case) (k : Key) : Int :=
  match c.plan.libraryRow k, c.link.definition k with
  | some s, _ | _, some (_,s) => s.size
  | _, _ => 0

variable (x : Inputs) (l : Layout)

/-- How far the address of a symbol moves with the program. -/
def drift (c : Case) (k : Key) (β : Nat) : Nat := if c.immobile k then 0 else β

/-- Code at `a` jumps to the choice for the function at `f`, for some symbol. -/
def Called (c : Case) (f a : Nat) : Prop := ∃ k seen g n off, c.calls a k seen = true ∧ c.plan.kind k = 10 ∧ c.place k = .inside g n off ∧ c.home (g,n) off = some f

/-- The second address of an indirect function is that of the detailed description, if there is code that jumps to the function. -/
def StubAt (l : Layout) (c : Case) (f : Nat) (spot : Option Nat) : Prop :=
  (∀ a, spot = some a → Called c f a → l.stub f = some a) ∧ (spot = none → l.stub f = none)

/-- What the two descriptions know about one relocation. The short one says that it is to `t`, a thing of this `kind` and `size`. -/
structure Agrees (β : Nat) (c : Case) (base file : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc) (width : Nat) (t : Target) (kind size : Nat) : Prop where
  sort_ : c.plan.kind (c.link.key file r.symbol) = kind
  /-- An optional name that nothing defines is the address zero for both. -/
  missing : c.place (c.link.key file r.symbol) = .missing → (absent x t = true ∨ r.code ∈ [9,41,42,43] ∧ Elf.bytes d.data (r.offset-2) ≠ 0xff) ∧ (r.code ∈ [2,13,15,24] → calling d r = false)
  /-- Where the detailed description accepts an address, the short one has it too. -/
  plain : kind ≠ 10 → ∀ (a : Nat) (n : Int), a < 2^64 → (n = r.addend ∨ ∀ n, spot x t kind n = (t,n)) → ∀ seen, c.stands (c.link.key file r.symbol) a n seen = true →
    (l.shift β).address x (spot x t kind r.addend).1 < 2^64 ∧
      (((l.shift β).address x (spot x t kind r.addend).1 : Int)+(spot x t kind r.addend).2-r.addend-(drift c (c.link.key file r.symbol) β+a)) % 2^64 = 0
  /-- An indirect function has one address for all who can see it: that of one PLT entry or that which its resolver returns. -/
  indirect : kind = 10 → ∃ g n off, c.place (c.link.key file r.symbol) = .inside g n off ∧
    (∀ f, c.home (g,n) off = some f → (l.shift β).address x t = β+f ∧ StubAt l c f c.places.spot[((g,n),off)]?) ∧ (r.code ∈ [2,13,15,24] → calling d r = false)
  /-- The program doesn't write the words from which its code takes addresses. -/
  quiet : ∀ s, slotAt c base file d r = some s → l.Quiet x s
  foreign : ∀ s, c.foreign s = true → l.Quiet x s
  table : ∀ a, c.places.edge["_GLOBAL_OFFSET_TABLE_"]? = some a → ((l.shift β).names (ascii "_GLOBAL_OFFSET_TABLE_")).getD 0 = β+a
  same : r.code ∈ [3,25,27,30,31] → ∀ a, c.table = some a → ((l.shift β).names (ascii "_GLOBAL_OFFSET_TABLE_")).getD 0 = β+a
  /-- The size that the detailed description finds, which the field can hold. -/
  extent : r.code ∈ [32,33] → (size : Int) = extentOf c (c.link.key file r.symbol) ∧ 0 ≤ (size : Int)+r.addend ∧ (size : Int)+r.addend < 256^width
  /-- Only fields with an address or a distance select an entry of a mergeable section by the addend. -/
  slot : r.code ∉ [1,2,10,11,12,13,14,15,24,25] → ∀ n, spot x t kind n = (t,n)
  /-- Code refers to a string or constant by a name of its own, since its distances count from the end of the instruction. -/
  named : r.code ∈ [2,13,15,24] → d.code = true → ∀ n, spot x t kind n = (t,n)

variable {x : Inputs} {l : Layout} {base file : Nat} {d : SystemLink.Contribution} {r : SystemLink.Reloc} {t : Target} {kind size width : Nat}

/-- The field is right as it is. -/
abbrev Right (x : Inputs) (l : Layout) (β : Nat) (c : Case) (base : Nat) (r : SystemLink.Reloc) (t : Target) (kind size gap : Nat) : Prop :=
  Means x (running c β) (l.shift β) gap (spot x t kind r.addend).1 kind size r.code (spot x t kind r.addend).2 (β+(base+r.offset))

theorem spot_function (n : Int) : spot x t 10 n = (t,n) := by
  unfold spot
  split
  · rw [ite_eq_right (fun h => by cases h.1)]
  · rfl

theorem stands_function {a : Nat} {n : Int} {seen : Bool} {k : Key} (h : Alone c β) (ten : c.plan.kind k = 10) {g i off : Nat}
    (place : c.place k = .inside g i off) : c.stands k a n seen = (c.calls a k seen && (!seen || c.places.spot[((g,i),off)]? == some a)) := by
  unfold Case.stands
  simp only [place,h.free,Case.indirect,ten]
  rfl

/-- What is in the program moves with it. -/
theorem drift_inside {k : Key} {g n off : Nat} (place : c.place k = .inside g n off) : drift c k β = β := by
  unfold drift Case.immobile
  simp [place]

theorem drift_moves {k : Key} (ok : (!c.immobile k) = true) : drift c k β = β := by
  unfold drift
  rw [Bool.not_eq_true'] at ok
  simp [ok]

theorem drift_fixed (h : Alone c β) {k : Key} (ok : (c.view.kind == 2 || c.immobile k) = true) : drift c k β = 0 := by
  unfold drift
  rcases Bool.or_eq_true_iff.mp ok with two | ok
  · rw [h.fixed (beq_iff_eq.mp two)]; exact ite_self _
  · rw [ok]; rfl

/-- Where the program can see an address, it is that of the symbol. -/
theorem Agrees.seen (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {a : Nat} {n : Int} (lt : a < 2^64)
    (way : n = r.addend ∨ ∀ n, spot x t kind n = (t,n))
    (ok : c.stands (c.link.key file r.symbol) a n true = true) : ∃ w : Nat, (l.shift β).word x (spot x t kind r.addend).1 kind = .number w ∧ w < 2^64 ∧
      ((w : Int)+(spot x t kind r.addend).2-r.addend-(drift c (c.link.key file r.symbol) β+a)) % 2^64 = 0 := by
  unfold Layout.word
  by_cases ten : kind = 10
  · subst ten
    obtain ⟨g,n',off,place,is,_⟩ := s.indirect rfl
    rw [stands_function h s.sort_ place] at ok
    obtain ⟨f,home⟩ := h.calls_home (Bool.and_eq_true_iff.mp ok).1 place
    obtain ⟨at_,stub⟩ := is f home
    have same := beq_iff_eq.mp ((Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).resolve_left (by decide))
    have called := (Bool.and_eq_true_iff.mp ok).1
    have low := (h.leaps called place home s.sort_ s.foreign).1
    have := h.small
    have stub : (l.shift β).stub (β+f) = some (β+a) := by
      show (if β ≤ β+f then (l.stub (β+f-β)).map (β+·) else none) = _
      rw [ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left,stub.1 _ same ⟨_,_,g,n',off,called,s.sort_,place,home⟩]
      rfl
    refine ⟨β+a,?_,by omega,?_⟩
    · simp only [spot_function,at_,stub,ite_true,Option.map_some,Option.getD_some]
    · simp only [spot_function,drift_inside place]
      omega
  · have := s.plain ten a n lt way true ok
    exact ⟨_,by simp only [ten,ite_false],this.1,this.2⟩

/-- The bytes of the program are numbers below 256. -/
theorem image_small : ∀ a v, (running c β).memory a = some (.byte v) → v < 256 := by
  have there : ∀ a v, (mapped c.bytes a).map Cell.byte = some (.byte v) → v < 256 := by
    intro a v at_
    obtain ⟨w,at_,same⟩ := Option.map_eq_some_iff.mp at_
    cases same
    unfold mapped at at_
    obtain ⟨h,_,rfl⟩ := Option.map_eq_some_iff.mp at_
    split
    · exact byte_small _ _
    · decide
  have small : ∀ a v, (image c β).memory a = some (.byte v) → v < 256 := by
    intro a v at_
    unfold image at at_
    split at at_
    · unfold Image.fixed Memory.choose at at_
      dsimp only at at_
      split at at_
      · cases at_
      · exact there a v at_
    · unfold Image.near at at_
      dsimp only at at_
      split at at_
      · split at at_
        · cases at_
        · cases at_
          exact Nat.mod_lt _ (by decide)
      · exact there a v at_
  intro a v at_
  change (if β ≤ a then ((image c β).memory (a-β)).map (·.lift β) else none) = _ at at_
  split at at_
  · obtain ⟨w,here,same⟩ := Option.map_eq_some_iff.mp at_
    cases w with
    | byte w => cases same; exact small _ _ here
    | chosen f i => cases same
  · cases at_

theorem near_small (a v : Nat) (at_ : (image c β).memory a = some (.byte v)) : v < 256 := image_small (β := β) (β+a) v (lift_byte at_)

section
variable (c : Case) (base file : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc)

/-! `Case.field` for each value that a relocation can have. -/
private def give (ok : Bool) (ch : Case.Change) : Option Case.Change := if ok then some ch else none

private theorem give_some {ok : Bool} {ch new : Case.Change} : give ok ch = some new ↔ ok = true ∧ new = ch := by
  unfold give
  split <;> simp_all [eq_comm]

private theorem field_address (w : Nat) (fit : CoreLink.Patch.Fit) : c.field base file d r (.whole .address w fit) =
    (c.number (base+r.offset) w).bind fun raw => let k := c.link.key file r.symbol
      if w == 8 then give (c.points (base+r.offset) k r.addend) (r.offset,w) else
      give (c.file.still (base+r.offset) w && (c.view.kind == 2 || c.immobile k) && (fit != .signed && c.stands k (less raw r.addend) r.addend true ||
        fit != .unsigned && c.stands k (less (Case.signed w raw) r.addend) r.addend true)) (r.offset,w) := rfl

private theorem field_relative (w : Nat) (fit : CoreLink.Patch.Fit) : c.field base file d r (.whole .relative w fit) =
    (c.number (base+r.offset) w).bind fun raw => let k := c.link.key file r.symbol
      let target := less (((base+r.offset : Nat) : Int)+Case.signed w raw) r.addend
      if r.offset != 0 && d.code && [0xe8,0xe9].contains (Elf.bytes d.data (r.offset-1)) && r.addend == -4 then
        give (c.file.still (base+r.offset) w && c.reaches k target) (r.offset,w) else
      give (c.file.still (base+r.offset) w && !c.immobile k && c.stands k target (if d.code then r.addend+4 else r.addend) (d.code || c.plan.kind k != 3)) (r.offset,w) := rfl

private theorem field_branch (w : Nat) (fit : CoreLink.Patch.Fit) : c.field base file d r (.whole .branch w fit) =
    (c.number (base+r.offset) w).bind fun raw => let k := c.link.key file r.symbol
      let target := less (((base+r.offset : Nat) : Int)+Case.signed w raw) r.addend
      give (c.file.still (base+r.offset) w && c.reaches k target (r.addend+4)) (r.offset,w) := rfl

private theorem field_table (w : Nat) (fit : CoreLink.Patch.Fit) : c.field base file d r (.whole .tableRelative w fit) =
    (c.number (base+r.offset) w).bind fun raw =>
      let target := less (((base+r.offset : Nat) : Int)+Case.signed w raw) r.addend
      give (c.file.still (base+r.offset) w && c.places.edge["_GLOBAL_OFFSET_TABLE_"]? == some target) (r.offset,w) := rfl

private theorem field_from (w : Nat) (fit : CoreLink.Patch.Fit) : c.field base file d r (.whole .fromTable w fit) =
    (c.number (base+r.offset) w).bind fun raw => (c.table).bind fun t => let k := c.link.key file r.symbol
      let to := less ((t : Int)+Case.signed w raw) r.addend
      give (c.file.still (base+r.offset) w && (!c.immobile k && c.stands k to r.addend true)) (r.offset,w) := rfl

private theorem field_branch_from (w : Nat) (fit : CoreLink.Patch.Fit) : c.field base file d r (.whole .branchFromTable w fit) =
    (c.number (base+r.offset) w).bind fun raw => (c.table).bind fun t => let k := c.link.key file r.symbol
      let to := less ((t : Int)+Case.signed w raw) r.addend
      give (c.file.still (base+r.offset) w && c.reaches k to r.addend) (r.offset,w) := rfl

private theorem field_slot_from (w : Nat) (fit : CoreLink.Patch.Fit) : c.field base file d r (.whole (.slotOffset .address) w fit) =
    (c.number (base+r.offset) w).bind fun raw => (c.table).bind fun t => let k := c.link.key file r.symbol
      let to := less ((t : Int)+Case.signed w raw) r.addend
      give (c.file.still (base+r.offset) w && c.points to k 0) (r.offset,w) := rfl

private theorem field_size (w : Nat) (fit : CoreLink.Patch.Fit) : c.field base file d r (.whole .size w fit) =
    (c.number (base+r.offset) w).bind fun raw => let k := c.link.key file r.symbol
      match c.view.sites[base+r.offset]? with
      | some e => give (w == c.view.written c.bytes e && c.dynamic k && e.code == r.code && e.addend == (r.addend % 2^64).toNat && c.asks e.row k) (r.offset,w)
      | none =>
        give (c.file.still (base+r.offset) w && (raw : Int) == (extentOf c k+r.addend) % 2^(8*w)) (r.offset,w) := rfl

private def operandOf (op register : Nat) : Option (Nat × Nat) :=
  match op with
  | 0x8b => some (0xc7,0xc0+register)
  | 0x85 => some (0xf7,0xc0+register)
  | op => if op % 8 == 3 && op < 0x40 then some (0x81,0xc0+op+register-3) else none

private theorem field_slot (w : Nat) (fit : CoreLink.Patch.Fit) : c.field base file d r (.whole (.slotRelative .address) w fit) =
    (c.number (base+r.offset) w).bind fun raw => let k := c.link.key file r.symbol
      let a := base+r.offset
      let there := Case.signed w raw
      let target := less ((a : Nat)+there) r.addend
      let quiet := c.file.still a w
      let old := fun i => Elf.bytes d.data (r.offset-i)
      let new := fun i => (c.number (a-i) 1).getD 256
      let register := old 1/8%8
      let load := old 1 % 64/8*8+5 == old 1
      let may := r.offset ≥ 2 && r.addend == -4 && [9,41,42,43].contains r.code
      if may && load && old 2 == 0x8b && new 2 == 0x8d && new 1 == old 1 then
        give (quiet && !c.immobile k && c.stands k target 0 true) (r.offset-2,6)
      else if r.offset ≥ 2 && r.addend == -4 && [9,41].contains r.code && old 2 == 0xff && old 1 == 0x15 && new 2 == 0x67 && new 1 == 0xe8 then
        give (quiet && c.reaches k target) (r.offset-2,6)
      else if r.offset ≥ 2 && r.addend == -4 && [9,41].contains r.code && old 2 == 0xff && old 1 == 0x25 && new 2 == 0xe9 && c.has (a+3) [0x90] then
        give (c.file.still (a-2) 6 && (c.leads (a-1)).any (c.reaches k ·)) (r.offset-2,6)
      else
        if may && load && r.code != 9 && operandOf (old 2) register == some (new 2,new 1) then
          let long := r.code != 41 && old 3/8%2 == 1
          let ok := quiet && (c.view.kind == 2 || c.immobile k) && (c.stands k (less there 0) 0 true || !long && c.stands k raw 0 true)
          if r.code == 41 then give ok (r.offset-2,6) else
          let prefix_ := if r.code == 42 then old 3/8*8+old 3/4%2 else old 3/8%2*8+old 3/64%2*16+old 3/4%2
          give (ok && r.offset ≥ 3 && new 3 == prefix_) (r.offset-3,7)
        else
          let calls := r.offset ≥ 2 && r.addend == -4 && old 2 == 0xff && [0x15,0x25].contains (old 1)
          give (quiet && (c.points target k 0 || calls && c.runs target k)) (r.offset,w) := by
  unfold less
  simp only [Int.sub_zero]
  rfl
end

theorem address_right (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {fit : CoreLink.Patch.Fit} {range : Range} {ch : Case.Change} {gap : Nat}
    (mine : formula r.code = some (.plain,width,range))
    (sizes : width = 1 ∨ width = 2 ∨ width = 4) (fits : fit = .signed ∧ range = .signed ∨ fit = .unsigned ∧ range = .unsigned ∨ fit = .either ∧ range = .either)
    (ok : c.field base file d r (.whole .address width fit) = some ch) : ch = (r.offset,width) ∧ Right x l β c base r t kind size gap := by
  rw [field_address] at ok
  obtain ⟨raw,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  rw [ite_eq_right (show ¬(width == 8) = true by rcases sizes with rfl | rfl | rfl <;> decide)] at ok
  obtain ⟨yes,rfl⟩ := give_some.mp ok
  refine ⟨rfl,?_⟩
  simp only [Bool.and_eq_true,Bool.or_eq_true] at yes
  obtain ⟨still,yes⟩ := yes
  have here := h.raised read (h.still still.1)
  have small := number_small image_small here
  have zero := drift_fixed h (k := c.link.key file r.symbol) (by simpa using still.2)
  unfold Right Means
  simp only [mine]
  rcases yes with ⟨kind_,yes⟩ | ⟨kind_,yes⟩
  · obtain ⟨w,word,_,same⟩ := s.seen h (less_small _ _) (.inl rfl) yes
    simp only [word]
    have same : ((w : Int)+(spot x t kind r.addend).2-raw) % 2^64 = 0 := by rw [zero] at same; unfold less at same; omega
    rcases fits with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases kind_
    · exact holds_unsigned small here sizes same
    · exact holds_either small here sizes (.inl same)
  · obtain ⟨w,word,_,same⟩ := s.seen h (less_small _ _) (.inl rfl) yes
    simp only [word]
    have same : ((w : Int)+(spot x t kind r.addend).2-Case.signed width raw) % 2^64 = 0 := by rw [zero] at same; unfold less at same; omega
    rcases fits with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact holds_signed small here sizes same
    · cases kind_
    · exact holds_either small here sizes (.inr same)

/-- What `Case.points` says about a word: it has the address, or a resolver fills it. -/
theorem points_word (h : Alone c β) {site : Nat} {k : Key} {n : Int} (ok : c.points site k n = true) :
    (∃ v m : Nat, (image c β).memory.word site = some (.number v) ∧ v < 2^64 ∧ ((v : Int)-(drift c k β+m)) % 2^64 = 0 ∧ c.stands k (less m n) n true = true) ∨
      n = 0 ∧ c.plan.kind k = 10 ∧ c.bound site k = true ∧ ∀ g i off, c.place k = .inside g i off → c.places.spot[((g,i),off)]? = none := by
  -- A word that a resolver fills.
  have filled : ∀ {rest : Bool}, (n == 0 && c.indirect k && c.bound site k && rest) = true → (rest = true → ∀ g i off, c.place k = .inside g i off →
      c.places.spot[((g,i),off)]? = none) →
      n = 0 ∧ c.plan.kind k = 10 ∧ c.bound site k = true ∧ ∀ g i off, c.place k = .inside g i off → c.places.spot[((g,i),off)]? = none := by
    intro rest ok only
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have ten := ok.1.1.2
    unfold Case.indirect at ten
    simp only [Bool.and_eq_true,beq_iff_eq] at ten
    exact ⟨ok.1.1.1,ten.1,ok.1.2,only ok.2⟩
  have alone : (match c.place k with
      | .inside g i off => !c.places.spot.contains ((g,i),off)
      | _ => false) = true → ∀ g i off, c.place k = .inside g i off → c.places.spot[((g,i),off)]? = none := by
    intro yes g i off place
    rw [place] at yes
    simp only [Bool.not_eq_true'] at yes
    refine Std.HashMap.getElem?_eq_none fun mem => ?_
    rw [← Std.HashMap.contains_iff_mem,yes] at mem
    cases mem
  unfold Case.points at ok
  cases hit : c.view.sites[site]? with
  | some e =>
    obtain ⟨mem,site_⟩ := c.file.read.listed hit
    rcases h.code mem with code | code
    · simp only [h.word_indirect hit code] at ok
      exact .inr (filled ok alone)
    · simp only [h.word_relative hit code,Bool.and_eq_true] at ok
      obtain ⟨moves,ok⟩ := ok
      have stands : c.stands k (less e.addend n) n true = true := by
        cases place : c.place k <;> rw [place] at ok <;> first | exact ok | cases ok
      refine .inl ⟨_,e.addend,site_ ▸ (h.moved mem code).2,by omega,?_,stands⟩
      rw [drift_moves moves]
      omega
  | none =>
    have word : c.view.machine.word = 8 := by rw [h.reads.machine]; rfl
    unfold View.word at ok
    simp only [hit,word] at ok
    cases near : c.view.offset c.bytes site 8 with
    | none =>
      simp only [near,Option.map_none] at ok
      exact .inr (filled ok alone)
    | some p =>
      have value : c.view.machine.format.address c.bytes p = num c.bytes p 8 := by rw [h.reads.machine]; exact usual_address _ _
      simp only [near,Option.map_some,value,Bool.and_eq_true] at ok
      obtain ⟨⟨still,stands⟩,which⟩ := ok
      have small : num c.bytes p 8 < 2^64 := by rw [← num_eq]; exact View.number_small _ _ _
      refine .inl ⟨num c.bytes p 8,num c.bytes p 8,h.word near (h.still still),small,?_,stands⟩
      have zero : drift c k β = 0 := by
        by_cases two : c.view.kind = 2
        · exact drift_fixed h (by simp [two])
        · refine drift_fixed h ?_
          cases place : c.place k <;> rw [place] at which
          case absolute v => simp [Case.immobile,two,place]
          case missing => simp [Case.immobile,two,place]
          case layout m => simp only [Bool.or_eq_true,beq_iff_eq,two,false_or,Bool.and_eq_true] at which; simp [which.1]
          all_goals simp [two] at which
      rw [zero]
      omega

theorem word_number {m : Memory} {a v : Nat} (at_ : m.word a = some (.number v)) : m.number a 8 = some v := by
  unfold Memory.word at at_
  split at at_
  · split at at_ <;> cases at_
  · obtain ⟨w,here,same⟩ := Option.map_eq_some_iff.mp at_
    cases same
    exact here

theorem pointer_right (h : Alone c β) (s : Agrees x l β c base file d r 8 t kind size) {fit : CoreLink.Patch.Fit} {ch : Case.Change} {gap : Nat}
    (mine : formula r.code = some (.plain,8,.wrap))
    (ok : c.field base file d r (.whole .address 8 fit) = some ch) : ch = (r.offset,8) ∧ Right x l β c base r t kind size gap := by
  rw [field_address] at ok
  obtain ⟨raw,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  rw [ite_eq_left (show (8 == 8) = true from rfl)] at ok
  obtain ⟨yes,rfl⟩ := give_some.mp ok
  refine ⟨rfl,?_⟩
  unfold Right Means
  simp only [mine]
  rcases points_word h yes with ⟨v,m,word,small,moved,stands⟩ | ⟨zero,ten,bound,alone⟩
  · have here := (lift_number (β := β) ..).trans (word_number word)
    obtain ⟨w,word,_,same⟩ := s.seen h (less_small _ _) (.inl rfl) stands
    simp only [word]
    refine holds_wrap (number_small image_small here) here ?_
    unfold less at same
    omega
  · obtain ⟨g,n,off,place,is,_⟩ := s.indirect (s.sort_.symm.trans ten)
    obtain ⟨f,home⟩ := h.bound_home bound place
    obtain ⟨at_,stub⟩ := is f home
    obtain rfl : kind = 10 := s.sort_.symm.trans ten
    have none_ : (l.shift β).stub (β+f) = none := by
      show (if β ≤ β+f then (l.stub (β+f-β)).map (β+·) else none) = _
      rw [ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left,stub.2 (alone g n off place)]
      rfl
    simp only [spot_function,Layout.word,at_,none_,ite_true,Option.map_none,Option.getD_none]
    refine ⟨trivial,zero,?_⟩
    rw [running_word,h.bound_word bound place home]
    rfl

theorem holds_there {m : Memory} {p n raw : Nat} {v : Int} {range : Range} (small : raw < 256^n) (read : m.number p n = some raw)
    (sort : (n = 1 ∨ n = 2 ∨ n = 4) ∧ range = .signed ∨ n = 8 ∧ range = .wrap) (same : (v-Case.signed n raw) % 2^64 = 0) : m.holds p n range v := by
  rcases sort with ⟨size,rfl⟩ | ⟨rfl,rfl⟩
  · exact holds_signed small read size same
  · refine holds_wrap small read ?_
    unfold Case.signed at same
    split at same <;> omega

theorem names_there {m : Memory} {p n raw : Nat} (read : m.number p n = some raw) (size : n = 4 ∨ n = 8) (addend : Int) :
    m.names p n addend = some (less (p+Case.signed n raw) addend) := by
  unfold Memory.names
  rw [read]
  rcases size with rfl | rfl <;> simp only [Option.map_some,less,Case.signed] <;> congr 3 <;> congr 1 <;> exact Int.add_comm _ _

theorem reaches_plain (h : Alone c β) {k : Key} {a : Nat} {n : Int} (ok : c.reaches k a n = true) (real : c.place k ≠ .missing) :
    drift c k β = β ∧ c.stands k a n false = true := by
  unfold Case.reaches at ok
  rw [h.free] at ok
  simp only [Bool.false_eq_true,ite_false] at ok
  have ok : (!c.immobile k && c.stands k a n false) = true := ok
  exact ⟨drift_moves (Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩

/-- Code that goes to a place runs the function there, or the one that its resolver chooses. -/
theorem Agrees.goes (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {a : Nat} {n : Int} (lt : a < 2^64)
    (way : n = r.addend ∨ ∀ n, spot x t kind n = (t,n)) (calls : r.code ∈ [9,41,42,43] → Elf.bytes d.data (r.offset-2) = 0xff)
    (ok : c.reaches (c.link.key file r.symbol) a n = true) : absent x t = true ∨
      kind = 10 ∧ a < 2^47 ∧ (l.shift β).Jumps x (running c β).memory (β+a) (.chosen ((l.shift β).address x t)) ∨
      kind ≠ 10 ∧ (((l.shift β).address x (spot x t kind r.addend).1 : Int)+(spot x t kind r.addend).2-r.addend-(β+a)) % 2^64 = 0 := by
  by_cases gone : c.place (c.link.key file r.symbol) = .missing
  · exact .inl ((s.missing gone).1.resolve_right fun e => e.2 (calls e.1))
  obtain ⟨moves,ok⟩ := reaches_plain h ok gone
  by_cases ten : kind = 10
  · obtain ⟨g,n,off,place,is,_⟩ := s.indirect ten
    rw [stands_function h (s.sort_.trans ten) place] at ok
    obtain ⟨f,home⟩ := h.calls_home (Bool.and_eq_true_iff.mp ok).1 place
    obtain ⟨at_,_⟩ := is f home
    exact .inr (.inl ⟨ten,at_ ▸ h.leaps (Bool.and_eq_true_iff.mp ok).1 place home (s.sort_.trans ten) s.foreign⟩)
  · have := (s.plain ten a n lt way false ok).2
    rw [moves] at this
    exact .inr (.inr ⟨ten,this⟩)

theorem relative_right (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {fit : CoreLink.Patch.Fit} {range : Range} {ch : Case.Change} {gap : Nat}
    (mine : formula r.code = some (.relative,width,range)) (which : r.code ∈ [2,13,15,24])
    (sort : (width = 1 ∨ width = 2 ∨ width = 4) ∧ range = .signed ∨ width = 8 ∧ range = .wrap)
    (ok : c.field base file d r (.whole .relative width fit) = some ch) : ch = (r.offset,width) ∧ Right x l β c base r t kind size gap := by
  rw [field_relative] at ok
  obtain ⟨raw,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  have value : c.file.still (base+r.offset) width = true → ∀ w : Nat, (l.shift β).word x (spot x t kind r.addend).1 kind = .number w →
      ((w : Int)+(spot x t kind r.addend).2-r.addend-(β+less (((base+r.offset : Nat) : Int)+Case.signed width raw) r.addend)) % 2^64 = 0 →
      Right x l β c base r t kind size gap := by
    intro still w word same
    have here := h.raised read (h.still still)
    unfold Right Means
    simp only [mine,word]
    refine holds_there (number_small image_small here) here sort ?_
    unfold less at same
    omega
  split at ok
  · rename_i call
    obtain ⟨yes,rfl⟩ := give_some.mp ok
    simp only [Bool.and_eq_true] at yes
    have call : calling d r = true := by simpa only [calling,Bool.and_eq_true] using call
    refine ⟨rfl,?_⟩
    have real : c.place (c.link.key file r.symbol) ≠ .missing := fun gone => by
      have := (s.missing gone).2 which
      rw [call] at this; cases this
    have ten : kind ≠ 10 := fun ten => by
      obtain ⟨_,_,_,_,_,no⟩ := s.indirect ten
      have := no which
      rw [call] at this; cases this
    have plainly := reaches_plain h yes.2 real
    exact value yes.1 _ (by simp only [Layout.word,ten,ite_false]) (plainly.1 ▸ (s.plain ten _ _ (less_small _ _) (.inr (s.named which (by simp only [calling,Bool.and_eq_true] at call; exact call.1.1.2))) false plainly.2).2)
  · obtain ⟨yes,rfl⟩ := give_some.mp ok
    simp only [Bool.and_eq_true] at yes
    refine ⟨rfl,?_⟩
    have moves := drift_moves (β := β) yes.1.2
    have way : (if d.code then r.addend+4 else r.addend) = r.addend ∨ ∀ n, spot x t kind n = (t,n) := by
      cases code : d.code
      · exact .inl rfl
      · exact .inr (s.named which code)
    by_cases ten : kind = 10
    · have seen : (d.code || c.plan.kind (c.link.key file r.symbol) != 3) = true := by simp [s.sort_,ten]
      rw [seen] at yes
      obtain ⟨w,word,_,same⟩ := s.seen h (less_small _ _) way yes.2
      exact value yes.1.1 w word (moves ▸ same)
    · exact value yes.1.1 _ (by simp only [Layout.word,ten,ite_false]) (moves ▸ (s.plain ten _ _ (less_small _ _) way _ yes.2).2)

theorem branch_right (h : Alone c β) (s : Agrees x l β c base file d r 4 t kind size) {fit : CoreLink.Patch.Fit} {ch : Case.Change} {gap : Nat}
    (code : r.code = 4) (ok : c.field base file d r (.whole .branch 4 fit) = some ch) : ch = (r.offset,4) ∧ Right x l β c base r t kind size gap := by
  rw [field_branch] at ok
  obtain ⟨raw,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨yes,rfl⟩ := give_some.mp ok
  simp only [Bool.and_eq_true] at yes
  have here := h.raised read (h.still yes.1)
  refine ⟨rfl,?_⟩
  unfold Right Means
  rw [s.slot (by simp [code])]
  simp only [code,formula]
  have goes := s.goes h (less_small _ _) (.inr (s.slot (by simp [code]))) (by simp [code]) yes.2
  rw [s.slot (by simp [code])] at goes
  rcases goes with gone | ⟨ten,low,jumps⟩ | ⟨ten,same⟩
  · exact .inl gone
  · right
    rw [ite_eq_left ten]
    refine ⟨_,names_there here (.inl rfl) _,?_⟩
    rw [show ((β+(base+r.offset) : Nat) : Int)+Case.signed 4 raw = β+(((base+r.offset : Nat) : Int)+Case.signed 4 raw) by omega,less_moved h.small low]
    simpa using jumps
  · right
    rw [ite_eq_right ten]
    refine .inl (holds_signed (number_small image_small here) here (.inr (.inr rfl)) ?_)
    unfold less at same
    dsimp only at same
    omega

theorem table_right (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {fit : CoreLink.Patch.Fit} {range : Range} {ch : Case.Change} {gap : Nat}
    (mine : formula r.code = some (.table,width,range)) (which : r.code ∈ [26,29]) (sort : (width = 1 ∨ width = 2 ∨ width = 4) ∧ range = .signed ∨ width = 8 ∧ range = .wrap)
    (ok : c.field base file d r (.whole .tableRelative width fit) = some ch) : ch = (r.offset,width) ∧ Right x l β c base r t kind size gap := by
  rw [field_table] at ok
  obtain ⟨raw,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨yes,rfl⟩ := give_some.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at yes
  have here := h.raised read (h.still yes.1)
  refine ⟨rfl,?_⟩
  unfold Right Means
  rw [s.slot (by simp only [List.mem_cons,List.not_mem_nil,or_false] at which; rcases which with e | e <;> simp [e])]
  simp only [mine,s.table _ yes.2]
  refine holds_there (number_small image_small here) here sort ?_
  unfold less
  omega

theorem number_eight {a v : Nat} (at_ : c.number a 8 = some v) : v < 2^64 := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp at_
  exact View.number_small _ _ _

/-- A word that has the address of the symbol. -/
theorem Agrees.slotted (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {site : Nat}
    (all : ∀ n, spot x t kind n = (t,n)) (ok : c.points site (c.link.key file r.symbol) 0 = true) :
    site < 2^47 ∧ (running c β).memory.word (β+site) = some ((l.shift β).word x t kind) := by
  rcases points_word h ok with ⟨v,m,word,lt,moved,stands⟩ | ⟨_,ten,bound,alone⟩
  · refine ⟨h.low_word word,?_⟩
    obtain ⟨w,is,small,same⟩ := s.seen h (less_small _ _) (.inr all) stands
    rw [all] at is same
    rw [running_word,word,is]
    refine congrArg (some ∘ Word.number) ?_
    unfold less at same
    dsimp only at same
    omega
  · have ten := s.sort_.symm.trans ten
    subst ten
    obtain ⟨g,n,off,place,is,_⟩ := s.indirect rfl
    obtain ⟨f,home⟩ := h.bound_home bound place
    obtain ⟨at_,stub⟩ := is f home
    have word := h.bound_word bound place home
    have none_ : (l.shift β).stub (β+f) = none := by
      show (if β ≤ β+f then (l.stub (β+f-β)).map (β+·) else none) = _
      rw [ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left,stub.2 (alone g n off place)]
      rfl
    refine ⟨h.low_word word,?_⟩
    rw [running_word,word]
    simp only [Layout.word,at_,none_,ite_true,Option.map_none,Option.getD_none]
    rfl

theorem from_right (h : Alone c β) (s : Agrees x l β c base file d r 8 t kind size) {fit : CoreLink.Patch.Fit} {ch : Case.Change} {gap : Nat}
    (code : r.code = 25) (ok : c.field base file d r (.whole .fromTable 8 fit) = some ch) : ch = (r.offset,8) ∧ Right x l β c base r t kind size gap := by
  rw [field_from] at ok
  obtain ⟨raw,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨got,table,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨yes,rfl⟩ := give_some.mp ok
  simp only [Bool.and_eq_true] at yes
  have here := h.raised read (h.still yes.1)
  refine ⟨rfl,?_⟩
  obtain ⟨w,word,_,same⟩ := s.seen h (less_small _ _) (.inl rfl) yes.2.2
  rw [drift_moves yes.2.1] at same
  unfold Right Means
  simp only [code,formula,s.same (by simp [code]) _ table,word]
  refine holds_there (number_small image_small here) here (.inr ⟨rfl,rfl⟩) ?_
  unfold less at same
  omega

theorem branch_from_right (h : Alone c β) (s : Agrees x l β c base file d r 8 t kind size) {fit : CoreLink.Patch.Fit} {ch : Case.Change} {gap : Nat}
    (code : r.code = 31) (ok : c.field base file d r (.whole .branchFromTable 8 fit) = some ch) : ch = (r.offset,8) ∧ Right x l β c base r t kind size gap := by
  rw [field_branch_from] at ok
  obtain ⟨raw,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨got,table,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨yes,rfl⟩ := give_some.mp ok
  simp only [Bool.and_eq_true] at yes
  have here := h.raised read (h.still yes.1)
  refine ⟨rfl,?_⟩
  unfold Right Means
  rw [s.slot (by simp [code])]
  simp only [code,formula,s.same (by simp [code]) _ table]
  have goes := s.goes h (less_small _ _) (.inl rfl) (by simp [code]) yes.2
  rw [s.slot (by simp [code])] at goes
  rcases goes with gone | ⟨ten,low,jumps⟩ | ⟨ten,same⟩
  · exact .inl gone
  · right
    rw [ite_eq_left ten]
    refine ⟨raw,here,?_⟩
    have to : (((raw : Int)+(β+got : Nat)-r.addend) % 2^64).toNat = β+less ((got : Int)+Case.signed 8 raw) r.addend := by
      rw [← less_moved h.small low]
      unfold less Case.signed
      split <;> omega
    rw [to]
    simpa using jumps
  · right
    rw [ite_eq_right ten]
    refine .inl (holds_there (number_small image_small here) here (.inr ⟨rfl,rfl⟩) ?_)
    unfold less at same
    dsimp only at same
    omega

theorem slot_from_right (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {fit : CoreLink.Patch.Fit} {range : Range} {ch : Case.Change} {gap : Nat}
    (mine : formula r.code = some (.tableSlot,width,range)) (which : r.code ∈ [3,27,30]) (sort : width = 4 ∨ width = 8)
    (known : SystemLink.X86.rule r.code = some (.whole (.slotOffset .address) width fit)) (ordinary : Case.threadCode r.code = false)
    (ok : c.field base file d r (.whole (.slotOffset .address) width fit) = some ch) : ch = (r.offset,width) ∧ Right x l β c base r t kind size gap := by
  have whole := ok
  rw [field_slot_from] at ok
  obtain ⟨raw,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨got,table,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨yes,rfl⟩ := give_some.mp ok
  simp only [Bool.and_eq_true] at yes
  have here := h.raised read (h.still yes.1)
  refine ⟨rfl,?_⟩
  unfold Right Means
  have all := s.slot (by simp only [List.mem_cons,List.not_mem_nil,or_false] at which; rcases which with e | e | e <;> simp [e])
  rw [all]
  simp only [mine,s.same (by simp only [List.mem_cons,List.not_mem_nil,or_false] at which ⊢; omega) _ table]
  have site := slotAt_offset known ordinary read table whole
  refine ⟨raw,here,?_⟩
  obtain ⟨low,word⟩ := s.slotted h all yes.2
  have to : (((if raw < 256^width/2 then (raw : Int) else raw-256^width)+(β+got : Nat)-r.addend) % 2^64).toNat = β+less ((got : Int)+Case.signed width raw) r.addend := by
    rw [← less_moved h.small low]
    have : (if raw < 256^width/2 then (raw : Int) else raw-256^width) = Case.signed width raw := by rcases sort with rfl | rfl <;> rfl
    rw [this]
    unfold less
    congr 2
    omega
  rw [to]
  exact ⟨word,lift_quiet (s.quiet _ site)⟩

/-- The linker put other code around the field: one of the replacements that the short description has. -/
def Replaced (x : Inputs) (l : Layout) (β : Nat) (c : Case) (base : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc) (t : Target) (kind size gap : Nat)
    (ch : Case.Change) : Prop :=
  ∃ (n : Nat) (e : Short.Change), (changes gap r.code (Elf.bytes d.data) r.offset)[n]? = some e ∧ e.back ≤ r.offset ∧ e.call = false ∧
    ch = (r.offset-e.back,e.code.length) ∧ let a := base+(r.offset-e.back)
    (∀ i < e.code.length, (∀ f ∈ e.field, i < f.1 ∨ f.1+4 ≤ i) → Firm c (a+i) e.code[i]!) ∧
    ∀ f ∈ e.field, let u := spot x t kind (r.addend+f.2.2)
      Means x (running c β) (l.shift β) gap u.1 kind size f.2.1 u.2 (β+(a+f.1))

theorem number_one {m : Memory} {p v : Nat} (at_ : m.number p 1 = some v) : m p = some (.byte v) := by
  simp only [Memory.number,List.range,List.range.loop,List.foldr_cons,List.foldr_nil,Nat.add_zero] at at_
  split at at_
  · rename_i c w here zero
    cases zero; cases at_
    exact here
  · cases at_

theorem changes_load {gap code p : Nat} {old : Nat → Nat} (which : code ∈ [9,41,42,43]) (op : old (p-2) = 0x8b) (direct : (old (p-1) &&& 0xc7 == 5) = true) :
    (changes gap code old p)[0]? = some ⟨2,[0x8d,old (p-1),0,0,0,0],some (2,2,0),false⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl | rfl | rfl | rfl <;> simp [changes,op,direct]

theorem changes_call {gap code p : Nat} {old : Nat → Nat} (which : code ∈ [9,41]) (op : old (p-2) = 0xff) (next : old (p-1) = 0x15) :
    (changes gap code old p)[0]? = some ⟨2,[0x67,0xe8,0,0,0,0],some (2,4,0),false⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl | rfl <;> simp [changes,op,next]

theorem changes_jump {gap code p : Nat} {old : Nat → Nat} (which : code ∈ [9,41]) (op : old (p-2) = 0xff) (next : old (p-1) = 0x25) :
    (changes gap code old p)[0]? = some ⟨2,[0xe9,0,0,0,0,0x90],some (1,4,0),false⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl | rfl <;> simp [changes,op,next]

/-- The prefix of an instruction whose operand moved from the register to memory's place. -/
def moved (code rex : Nat) : Nat := if code = 43 then rex/8%2*8+rex/64%2*16+rex/4%2 else rex/8*8+rex/4%2

/-- What the number in an operation is: one that fits a relocation 32S, or for an operation on 32 bits either reading. -/
def operandKind (code rex : Nat) : Nat := if code != 41 && rex/8%2 == 1 then 11 else 0x100000000

theorem changes_operand {gap code p a b : Nat} {old : Nat → Nat} (which : code ∈ [41,42,43]) (direct : (old (p-1) &&& 0xc7 == 5) = true)
    (op : operandOf (old (p-2)) (old (p-1)/8%8) = some (a,b)) : ∃ n : Nat, (changes gap code old p)[n]? = some
      (if code = 41 then (⟨2,[a,b,0,0,0,0],some (2,operandKind code (old (p-3)),4),false⟩ : Short.Change) else
        ⟨3,[moved code (old (p-3)),a,b,0,0,0,0],some (3,operandKind code (old (p-3)),4),false⟩) := by
  have wide : (old (p-1) &&& 0xc7 != 5) = false := by simpa [bne] using direct
  unfold operandOf at op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  split at op
  · rename_i load
    cases op
    refine ⟨1,?_⟩
    rcases which with rfl | rfl | rfl <;> simp [changes,load,direct,moved,operandKind]
  · rename_i load
    cases op
    refine ⟨0,?_⟩
    rcases which with rfl | rfl | rfl <;> simp [changes,load,direct,moved,operandKind]
  · split at op <;> cases op
    rename_i one two low
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at low
    refine ⟨0,?_⟩
    have three : old (p-2) ≠ 0xff := by omega
    have same : 192+old (p-2)-3+old (p-1)/8%8 = 192+old (p-2)+old (p-1)/8%8-3 := by omega
    rcases which with rfl | rfl | rfl <;> simp [changes,direct,moved,operandKind] <;> split
    all_goals first
      | exact absurd (by assumption) three
      | simp [show old (p-2) ≠ 139 from one,show old (p-2) ≠ 133 from two,low,same]

/-- What `Case.runs` says about a word: a resolver fills it, or it has the address of code that jumps to the choice. -/
theorem runs_word (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {site : Nat} (ok : c.runs site (c.link.key file r.symbol) = true) :
    kind = 10 ∧ site < 2^47 ∧ ((running c β).memory.word (β+site) = some (.chosen ((l.shift β).address x t)) ∨
      ∃ a, (running c β).memory.word (β+site) = some (.number a) ∧ (l.shift β).Jumps x (running c β).memory a (.chosen ((l.shift β).address x t))) := by
  unfold Case.runs at ok
  obtain ⟨indirect,ok⟩ := Bool.and_eq_true_iff.mp ok
  have ten : c.plan.kind (c.link.key file r.symbol) = 10 := by
    unfold Case.indirect at indirect
    simpa using (Bool.and_eq_true_iff.mp indirect).1
  have sort_ := s.sort_.symm.trans ten
  obtain ⟨g,n,off,place,is,_⟩ := s.indirect sort_
  refine ⟨sort_,?_⟩
  have filled : c.bound site (c.link.key file r.symbol) = true → site < 2^47 ∧ (running c β).memory.word (β+site) = some (.chosen ((l.shift β).address x t)) := by
    intro bound
    obtain ⟨f,home⟩ := h.bound_home bound place
    have word := h.bound_word bound place home
    rw [(is f home).1,running_word,word]
    exact ⟨h.low_word word,rfl⟩
  cases hit : c.view.sites[site]? with
  | some e =>
    obtain ⟨mem,site_⟩ := c.file.read.listed hit
    rcases h.code mem with code | code
    · simp only [h.word_indirect hit code] at ok
      exact ⟨(filled ok).1,.inl (filled ok).2⟩
    · simp only [h.word_relative hit code] at ok
      obtain ⟨f,home⟩ := h.calls_home ok place
      obtain ⟨low,jumps⟩ := h.leaps ok place home ten s.foreign
      have word := (h.moved mem code).2
      rw [site_] at word
      have := h.small
      refine ⟨h.low_word word,.inr ⟨β+e.addend,?_,(is f home).1 ▸ jumps⟩⟩
      rw [running_word,word,Nat.mod_eq_of_lt (by omega)]
      rfl
  | none =>
    unfold View.word at ok
    simp only [hit] at ok
    have word : c.view.machine.word = 8 := by rw [h.reads.machine]; rfl
    rw [word] at ok
    cases near : c.view.offset c.bytes site 8 with
    | none =>
      simp only [near,Option.map_none] at ok
      exact ⟨(filled ok).1,.inl (filled ok).2⟩
    | some p =>
      have value : c.view.machine.format.address c.bytes p = num c.bytes p 8 := by rw [h.reads.machine]; exact usual_address _ _
      simp only [near,Option.map_some,value,Bool.and_eq_true] at ok
      obtain ⟨f,home⟩ := h.calls_home ok.2 place
      have word := h.word near (h.still ok.1.2)
      have jumps := (h.leaps ok.2 place home ten s.foreign).2
      have zero := h.fixed (beq_iff_eq.mp ok.1.1)
      refine ⟨h.low_word word,.inr ⟨num c.bytes p 8,?_,?_⟩⟩
      · rw [running_word,word]; rfl
      · rw [(is f home).1]
        rwa [show β+num c.bytes p 8 = num c.bytes p 8 by omega] at jumps

theorem slot_right (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {fit : CoreLink.Patch.Fit} {range : Range} {ch : Case.Change} {gap : Nat}
    (mine : formula r.code = some (.slot,width,range)) (which : r.code ∈ [9,28,41,42,43,46,49]) (sort : width = 4 ∨ width = 8)
    (whole : r.code ∈ [9,41,42,43] → width = 4 ∧ r.offset+4 ≤ d.size ∧ Still c.view base d.size)
    (known : SystemLink.X86.rule r.code = some (.whole (.slotRelative .address) width fit)) (ordinary : Case.threadCode r.code = false)
    (ok : c.field base file d r (.whole (.slotRelative .address) width fit) = some ch) :
    ch = (r.offset,width) ∧ (Right x l β c base r t kind size gap ∨ Runs x (running c β) (l.shift β) t kind (Elf.bytes d.data) r.code r.offset r.addend (β+(base+r.offset))) ∨
      Replaced x l β c base d r t kind size gap ch := by
  have all := s.slot (by simp only [List.mem_cons,List.not_mem_nil,or_false] at which; rcases which with e | e | e | e | e | e | e <;> simp [e])
  have whole_ := ok
  rw [field_slot] at ok
  replace ok := Option.bind_eq_some_iff.mp ok
  obtain ⟨raw,read,ok⟩ := ok
  dsimp only at ok
  have direct : ∀ v : Nat, v < 256 → (v % 64/8*8+5 == v) = true → (v &&& 0xc7 == 5) = true := by
    set_option maxRecDepth 4000 in decide
  have there : ∀ {i v : Nat}, Still c.view base d.size → r.offset+4 ≤ d.size → 0 < i → i ≤ r.offset → v < 256 →
      ((c.number (base+r.offset-i) 1).getD 256 == v) = true → Firm c (base+r.offset-i) v := by
    intro i v still fits some_ le small same
    cases at_ : c.number (base+r.offset-i) 1 with
    | none => rw [at_] at same; simp at same; omega
    | some w =>
      rw [at_] at same
      simp only [Option.getD_some,beq_iff_eq] at same
      subst same
      have one : ∃ p, c.near (base+r.offset-i) 1 = some p ∧ byte c.bytes p = w := by
        obtain ⟨p,near,value⟩ := Option.map_eq_some_iff.mp at_
        refine ⟨p,near,value ▸ ?_⟩
        rw [num_eq]
        simp [num,List.range,List.range.loop]
      obtain ⟨p,near,value⟩ := one
      refine ⟨p,near,fun e he => ?_,value⟩
      have := still e he
      omega
  split at ok
  · -- A load became the address itself.
    rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨⟨⟨⟨⟨⟨two,add⟩,may⟩,load⟩,op⟩,new2⟩,new1⟩ := yes
    have which : r.code ∈ [9,41,42,43] := by simpa using may
    obtain ⟨rfl,fits,still⟩ := whole which
    obtain ⟨yes,rfl⟩ := give_some.mp ok
    simp only [Bool.and_eq_true] at yes
    obtain ⟨w,word,small,same⟩ := s.seen h (less_small _ _) (.inr all) yes.2
    rw [drift_moves yes.1.2] at same
    have here := h.raised read (h.still yes.1.1)
    right
    refine ⟨0,_,changes_load which op (direct _ (byte_eq d.data _ ▸ byte_small _ _) (beq_iff_eq.mpr load)),two,rfl,rfl,fun i lt out => ?_,?_⟩
    · have out := out _ rfl
      simp only [List.length_cons,List.length_nil] at lt out
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact (show base+(r.offset-2)+0 = base+r.offset-2 by omega) ▸ there (v := 0x8d) still fits (by decide) two (by decide) (beq_iff_eq.mpr new2)
      · exact (show base+(r.offset-2)+1 = base+r.offset-1 by omega) ▸ there still fits (by decide) (by omega) (byte_eq d.data _ ▸ byte_small _ _) (beq_iff_eq.mpr new1)
    · intro f hf
      cases hf
      simp only [all] at word same ⊢
      unfold Means
      simp only [formula,word]
      rw [show base+(r.offset-2)+2 = base+r.offset by omega]
      refine holds_signed (number_small image_small here) here (.inr (.inr rfl)) ?_
      unfold less at same
      omega
  -- What a call or jump that replaces another means.
  have call : Elf.bytes d.data (r.offset-2) = 0xff → ∀ {p v n : Nat}, c.number p 4 = some v → Still c.view p 4 →
      c.reaches (c.link.key file r.symbol) n = true → less ((p : Int)+Case.signed 4 v) r.addend = n →
      Means x (running c β) (l.shift β) gap (spot x t kind (r.addend+0)).1 kind size 4 (spot x t kind (r.addend+0)).2 (β+p) := by
    intro old p v n read still reach to
    have here := h.raised read still
    have goes := s.goes h (to ▸ less_small _ _) (.inr all) (fun _ => old) reach
    simp only [all] at goes ⊢
    unfold Means
    simp only [formula]
    rcases goes with gone | ⟨ten,low,jumps⟩ | ⟨ten,same⟩
    · exact .inl gone
    · right
      rw [ite_eq_left ten]
      refine ⟨_,names_there here (.inl rfl) _,?_⟩
      rw [Int.add_zero,show ((β+p : Nat) : Int)+Case.signed 4 v = β+((p : Int)+Case.signed 4 v) by omega,less_moved h.small (to ▸ low),to]
      exact jumps
    · right
      rw [ite_eq_right ten]
      refine .inl (holds_signed (number_small image_small here) here (.inr (.inr rfl)) ?_)
      unfold less at to
      omega
  split at ok
  · rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨⟨⟨⟨⟨⟨two,add⟩,which⟩,op⟩,next⟩,new2⟩,new1⟩ := yes
    have which : r.code ∈ [9,41] := by simpa using which
    obtain ⟨rfl,fits,still⟩ := whole (by simp only [List.mem_cons,List.not_mem_nil,or_false] at which ⊢; omega)
    obtain ⟨yes,rfl⟩ := give_some.mp ok
    simp only [Bool.and_eq_true] at yes
    right
    refine ⟨0,_,changes_call which op next,two,rfl,rfl,fun i lt out => ?_,?_⟩
    · have out := out _ rfl
      simp only [List.length_cons,List.length_nil] at lt out
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact (show base+(r.offset-2)+0 = base+r.offset-2 by omega) ▸ there (v := 0x67) still fits (by decide) two (by decide) (beq_iff_eq.mpr new2)
      · exact (show base+(r.offset-2)+1 = base+r.offset-1 by omega) ▸ there (v := 0xe8) still fits (by decide) (by omega) (by decide) (beq_iff_eq.mpr new1)
    · intro f hf
      cases hf
      rw [show base+(r.offset-2)+2 = base+r.offset by omega]
      exact call op read (h.still yes.1) yes.2 rfl
  split at ok
  · rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨⟨⟨⟨⟨⟨two,add⟩,which⟩,op⟩,next⟩,new2⟩,last⟩ := yes
    have which : r.code ∈ [9,41] := by simpa using which
    obtain ⟨rfl,fits,still⟩ := whole (by simp only [List.mem_cons,List.not_mem_nil,or_false] at which ⊢; omega)
    obtain ⟨yes,rfl⟩ := give_some.mp ok
    simp only [Bool.and_eq_true] at yes
    obtain ⟨n,leads,reach⟩ := any_some yes.2
    obtain ⟨v,dist,to⟩ := Option.map_eq_some_iff.mp leads
    obtain ⟨v,number,rfl⟩ := Option.map_eq_some_iff.mp dist
    right
    refine ⟨0,_,changes_jump which op next,two,rfl,rfl,fun i lt out => ?_,?_⟩
    · have out := out _ rfl
      simp only [List.length_cons,List.length_nil] at lt out
      rcases (show i = 0 ∨ i = 5 by omega) with rfl | rfl
      · exact (show base+(r.offset-2)+0 = base+r.offset-2 by omega) ▸ there (v := 0xe9) still fits (by decide) two (by decide) (beq_iff_eq.mpr new2)
      · exact (show base+(r.offset-2)+5 = base+r.offset+3 by omega) ▸ Alone.has_firm last (fun e he => by have := still e he; simp; omega) (i := 0) (by decide)
    · intro f hf
      cases hf
      rw [show base+(r.offset-2)+1 = base+r.offset-1 by omega]
      refine call op number (fun e he => by have := still e he; omega) reach ?_
      rw [← to,add]
      unfold less
      omega
  split at ok
  · rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at yes
    obtain ⟨⟨⟨⟨⟨two,add⟩,may⟩,load⟩,other⟩,op⟩ := yes
    have which : r.code ∈ [41,42,43] := by
      have may : r.code = 9 ∨ r.code = 41 ∨ r.code = 42 ∨ r.code = 43 := by simpa using may
      simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
    obtain ⟨rfl,fits,still⟩ := whole (List.mem_cons_of_mem _ which)
    obtain ⟨n,at_⟩ := changes_operand (gap := gap) which (direct _ (byte_eq d.data _ ▸ byte_small _ _) (beq_iff_eq.mpr load)) op
    have field : c.file.still (base+r.offset) 4 = true → (c.view.kind == 2 || c.immobile (c.link.key file r.symbol)) = true →
        (c.stands (c.link.key file r.symbol) (less (Case.signed 4 raw) 0) 0 true ||
          !(r.code != 41 && Elf.bytes d.data (r.offset-3)/8%2 == 1) && c.stands (c.link.key file r.symbol) raw 0 true) = true →
        Means x (running c β) (l.shift β) gap (spot x t kind (r.addend+4)).1 kind size (operandKind r.code (Elf.bytes d.data (r.offset-3))) (spot x t kind (r.addend+4)).2 (β+(base+r.offset)) := by
      intro quiet fixed stands
      have here := h.raised read (h.still quiet)
      have low := number_small image_small here
      cases long : r.code != 41 && Elf.bytes d.data (r.offset-3)/8%2 == 1 with
      | true =>
        have stands : c.stands (c.link.key file r.symbol) (less (Case.signed 4 raw) 0) 0 true = true := by simpa [long] using stands
        obtain ⟨w,word,small,same⟩ := s.seen h (less_small _ _) (.inr all) stands
        rw [drift_fixed h fixed] at same
        rw [show operandKind r.code (Elf.bytes d.data (r.offset-3)) = 11 by unfold operandKind; rw [long]; rfl]
        simp only [all] at word same ⊢
        unfold Means
        simp only [formula,word]
        refine holds_signed low here (.inr (.inr rfl)) ?_
        unfold less at same
        omega
      | false =>
        rw [show operandKind r.code (Elf.bytes d.data (r.offset-3)) = 0x100000000 by unfold operandKind; rw [long]; rfl]
        rcases Bool.or_eq_true_iff.mp stands with stands | stands
        · obtain ⟨w,word,small,same⟩ := s.seen h (less_small _ _) (.inr all) stands
          rw [drift_fixed h fixed] at same
          simp only [all] at word same ⊢
          unfold Means
          simp only [formula,word]
          refine holds_either low here (.inr (.inr rfl)) (.inr ?_)
          unfold less at same
          omega
        · obtain ⟨w,word,small,same⟩ := s.seen h (by omega) (.inr all) (Bool.and_eq_true_iff.mp stands).2
          rw [drift_fixed h fixed] at same
          simp only [all] at word same ⊢
          unfold Means
          simp only [formula,word]
          refine holds_either low here (.inr (.inr rfl)) (.inl ?_)
          omega
    -- The two bytes of the new instruction are the ones that the check saw.
    have pair : ∀ {a b : Nat}, operandOf (Elf.bytes d.data (r.offset-2)) (Elf.bytes d.data (r.offset-1)/8%8) = some (a,b) → a < 256 ∧ b < 256 := by
      intro a b eq
      unfold operandOf at eq
      split at eq
      · cases eq; omega
      · cases eq; omega
      · split at eq <;> cases eq
        rename_i low
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at low
        omega
    have bytes := pair op
    right
    split at ok
    · rename_i one
      simp only [beq_iff_eq] at one
      obtain ⟨yes,rfl⟩ := give_some.mp ok
      simp only [Bool.and_eq_true] at yes
      have holds := field yes.1.1 (by simpa using yes.1.2) yes.2
      rw [ite_eq_left one] at at_
      refine ⟨n,_,at_,two,rfl,rfl,fun i lt out => ?_,?_⟩
      · have out := out _ rfl
        simp only [List.length_cons,List.length_nil] at lt out
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact (show base+(r.offset-2)+0 = base+r.offset-2 by omega) ▸ there still fits (by decide) two bytes.1 (beq_self_eq_true _)
        · exact (show base+(r.offset-2)+1 = base+r.offset-1 by omega) ▸ there still fits (by decide) (by omega) bytes.2 (beq_self_eq_true _)
      · intro f hf
        cases hf
        rw [show base+(r.offset-2)+2 = base+r.offset by omega]
        exact holds
    · rename_i one
      simp only [beq_iff_eq] at one
      obtain ⟨yes,rfl⟩ := give_some.mp ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
      obtain ⟨⟨yes,three⟩,front⟩ := yes
      have holds := field yes.1.1 (by simpa using yes.1.2) yes.2
      rw [ite_eq_right one] at at_
      have front : ((c.number (base+r.offset-3) 1).getD 256 == moved r.code (Elf.bytes d.data (r.offset-3))) = true := by
        rw [beq_iff_eq] at front ⊢
        rw [front]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at which
        rcases which with e | e | e <;> simp [e,moved] at one ⊢
      have small : moved r.code (Elf.bytes d.data (r.offset-3)) < 256 := by
        have : Elf.bytes d.data (r.offset-3) < 256 := byte_eq d.data _ ▸ byte_small _ _
        unfold moved
        split <;> omega
      refine ⟨n,_,at_,three,rfl,rfl,fun i lt out => ?_,?_⟩
      · have out := out _ rfl
        simp only [List.length_cons,List.length_nil] at lt out
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · exact (show base+(r.offset-3)+0 = base+r.offset-3 by omega) ▸ there still fits (by decide) three small front
        · exact (show base+(r.offset-3)+1 = base+r.offset-2 by omega) ▸ there still fits (by decide) two bytes.1 (beq_self_eq_true _)
        · exact (show base+(r.offset-3)+2 = base+r.offset-1 by omega) ▸ there still fits (by decide) (by omega) bytes.2 (beq_self_eq_true _)
      · intro f hf
        cases hf
        rw [show base+(r.offset-3)+3 = base+r.offset by omega]
        exact holds
  · left
    obtain ⟨yes,rfl⟩ := give_some.mp ok
    simp only [Bool.and_eq_true] at yes
    have here := h.raised read (h.still yes.1)
    have site := slotAt_relative known ordinary read whole_
    refine ⟨rfl,?_⟩
    rcases Bool.or_eq_true_iff.mp yes.2 with points | call
    · left
      unfold Right Means
      rw [all]
      simp only [mine]
      obtain ⟨low,word⟩ := s.slotted h all points
      refine ⟨_,names_there here sort _,?_⟩
      rw [show ((β+(base+r.offset) : Nat) : Int)+Case.signed width raw = β+(((base+r.offset : Nat) : Int)+Case.signed width raw) by omega,less_moved h.small low]
      exact ⟨word,lift_quiet (s.quiet _ site)⟩
    · right
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true] at call
      obtain ⟨⟨⟨⟨two,add⟩,op⟩,next⟩,runs_⟩ := call
      obtain ⟨ten,low,word⟩ := runs_word h s runs_
      refine ⟨ten,two,op,next,add,width,range,mine,_,names_there here sort _,?_⟩
      rw [show ((β+(base+r.offset) : Nat) : Int)+Case.signed width raw = β+(((base+r.offset : Nat) : Int)+Case.signed width raw) by omega,less_moved h.small low]
      exact ⟨lift_quiet (s.quiet _ site),word⟩

theorem size_right (h : Alone c β) (s : Agrees x l β c base file d r width t kind size) {fit : CoreLink.Patch.Fit} {ch : Case.Change} {gap : Nat}
    (code : r.code = 32 ∧ width = 4 ∨ r.code = 33 ∧ width = 8)
    (ok : c.field base file d r (.whole .size width fit) = some ch) : ch = (r.offset,width) ∧ Right x l β c base r t kind size gap := by
  rw [field_size] at ok
  obtain ⟨raw,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨same,low,high⟩ := s.extent (by rcases code with e | e <;> simp [e.1])
  dsimp only at ok
  split at ok
  · obtain ⟨yes,_⟩ := give_some.mp ok
    simp [h.free] at yes
  · obtain ⟨yes,rfl⟩ := give_some.mp ok
    rw [← same] at yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    have here := h.raised read (h.still yes.1)
    refine ⟨rfl,?_⟩
    unfold Right Means
    rw [s.slot (by rcases code with e | e <;> simp [e.1])]
    rcases code with ⟨code,rfl⟩ | ⟨code,rfl⟩ <;> simp only [code,formula]
    · exact holds_unsigned (number_small image_small here) here (.inr (.inr rfl)) (by omega)
    · exact holds_wrap (number_small image_small here) here (by omega)

/-- **A field outside of thread-local storage.** If the detailed description accepts it, the short one does: the field is right as it is, or
the code around it is one of the replacements. -/
theorem field_right (h : Alone c β) {rule : SystemLink.Rule} (known : SystemLink.X86.rule r.code = some rule)
    (s : Agrees x l β c base file d r rule.width t kind size) {ch : Case.Change} {gap : Nat}
    (whole : r.code ∈ [9,41,42,43] → r.offset+4 ≤ d.size ∧ Still c.view base d.size)
    (ordinary : Case.threadCode r.code = false) (ok : c.field base file d r rule = some ch) :
    (∃ f range, formula r.code = some (f,rule.width,range) ∧ ch = (r.offset,rule.width) ∧ (Right x l β c base r t kind size gap ∨ Runs x (running c β) (l.shift β) t kind (Elf.bytes d.data) r.code r.offset r.addend (β+(base+r.offset)))) ∨
      Replaced x l β c base d r t kind size gap ch := by
  have plain : ∀ {f : Formula} {range : Range}, formula r.code = some (f,rule.width,range) → ch = (r.offset,rule.width) ∧ Right x l β c base r t kind size gap →
      (∃ f range, formula r.code = some (f,rule.width,range) ∧ ch = (r.offset,rule.width) ∧ (Right x l β c base r t kind size gap ∨ Runs x (running c β) (l.shift β) t kind (Elf.bytes d.data) r.code r.offset r.addend (β+(base+r.offset)))) ∨
        Replaced x l β c base d r t kind size gap ch := fun e ⟨a,b⟩ => .inl ⟨_,_,e,a,.inl b⟩
  have slots : ∀ {f : Formula} {range : Range}, formula r.code = some (f,rule.width,range) →
      (ch = (r.offset,rule.width) ∧ (Right x l β c base r t kind size gap ∨ Runs x (running c β) (l.shift β) t kind (Elf.bytes d.data) r.code r.offset r.addend (β+(base+r.offset))) ∨ Replaced x l β c base d r t kind size gap ch) →
      (∃ f range, formula r.code = some (f,rule.width,range) ∧ ch = (r.offset,rule.width) ∧ (Right x l β c base r t kind size gap ∨ Runs x (running c β) (l.shift β) t kind (Elf.bytes d.data) r.code r.offset r.addend (β+(base+r.offset)))) ∨
        Replaced x l β c base d r t kind size gap ch := fun e o => o.elim (fun ⟨a,b⟩ => .inl ⟨_,_,e,a,b⟩) .inr
  unfold SystemLink.X86.rule at known
  split at known <;> cases known
  all_goals (rename_i code)
  all_goals first
    | (rw [code] at ordinary; cases ordinary; done)
    | skip
  · exact plain (range := .wrap) (by rw [code]; rfl) (pointer_right h s (by rw [code]; rfl) ok)
  · exact plain (range := .signed) (by rw [code]; rfl) (relative_right h s (by rw [code]; rfl) (by simp [code]) (.inl ⟨by decide,rfl⟩) ok)
  · exact plain (range := .signed) (by rw [code]; rfl) (slot_from_right h s (by rw [code]; rfl) (by simp [code]) (by decide) (by rw [code]; rfl) ordinary ok)
  · exact plain (range := .signed) (by rw [code]; rfl) (branch_right h s code ok)
  · exact slots (range := .signed) (by rw [code]; rfl) (slot_right h s (range := .signed) (by rw [code]; rfl) (by simp [code]) (by decide) (fun which => ⟨by first | rfl | simp [code] at which,whole which⟩) (by rw [code]; rfl) ordinary ok)
  · exact slots (range := .signed) (by rw [code]; rfl) (slot_right h s (range := .signed) (by rw [code]; rfl) (by simp [code]) (by decide) (fun which => ⟨by first | rfl | simp [code] at which,whole which⟩) (by rw [code]; rfl) ordinary ok)
  · exact slots (range := .signed) (by rw [code]; rfl) (slot_right h s (range := .signed) (by rw [code]; rfl) (by simp [code]) (by decide) (fun which => ⟨by first | rfl | simp [code] at which,whole which⟩) (by rw [code]; rfl) ordinary ok)
  · exact slots (range := .signed) (by rw [code]; rfl) (slot_right h s (range := .signed) (by rw [code]; rfl) (by simp [code]) (by decide) (fun which => ⟨by first | rfl | simp [code] at which,whole which⟩) (by rw [code]; rfl) ordinary ok)
  · exact slots (range := .signed) (by rw [code]; rfl) (slot_right h s (range := .signed) (by rw [code]; rfl) (by simp [code]) (by decide) (fun which => ⟨by first | rfl | simp [code] at which,whole which⟩) (by rw [code]; rfl) ordinary ok)
  · exact slots (range := .signed) (by rw [code]; rfl) (slot_right h s (range := .signed) (by rw [code]; rfl) (by simp [code]) (by decide) (fun which => ⟨by first | rfl | simp [code] at which,whole which⟩) (by rw [code]; rfl) ordinary ok)
  · exact plain (range := .unsigned) (by rw [code]; rfl) (address_right h s (by rw [code]; rfl) (by decide) (by simp) ok)
  · exact plain (range := .signed) (by rw [code]; rfl) (address_right h s (by rw [code]; rfl) (by decide) (by simp) ok)
  · exact plain (range := .either) (by rw [code]; rfl) (address_right h s (by rw [code]; rfl) (by decide) (by simp) ok)
  · exact plain (range := .signed) (by rw [code]; rfl) (relative_right h s (by rw [code]; rfl) (by simp [code]) (.inl ⟨by decide,rfl⟩) ok)
  · exact plain (range := .either) (by rw [code]; rfl) (address_right h s (by rw [code]; rfl) (by decide) (by simp) ok)
  · exact plain (range := .signed) (by rw [code]; rfl) (relative_right h s (by rw [code]; rfl) (by simp [code]) (.inl ⟨by decide,rfl⟩) ok)
  · cases h_ : c.number (base+r.offset) 4 <;> simp [Case.field,SystemLink.Rule.whole,h_] at ok
  · exact plain (range := .wrap) (by rw [code]; rfl) (relative_right h s (by rw [code]; rfl) (by simp [code]) (.inr ⟨rfl,rfl⟩) ok)
  · exact plain (range := .wrap) (by rw [code]; rfl) (from_right h s code ok)
  · exact plain (range := .signed) (by rw [code]; rfl) (table_right h s (by rw [code]; rfl) (by simp [code]) (.inl ⟨by decide,rfl⟩) ok)
  · exact plain (range := .wrap) (by rw [code]; rfl) (slot_from_right h s (by rw [code]; rfl) (by simp [code]) (by decide) (by rw [code]; rfl) ordinary ok)
  · exact plain (range := .wrap) (by rw [code]; rfl) (slot_from_right h s (by rw [code]; rfl) (by simp [code]) (by decide) (by rw [code]; rfl) ordinary ok)
  · exact slots (range := .wrap) (by rw [code]; rfl) (slot_right h s (range := .wrap) (by rw [code]; rfl) (by simp [code]) (by decide) (fun which => ⟨by first | rfl | simp [code] at which,whole which⟩) (by rw [code]; rfl) ordinary ok)
  · exact plain (range := .wrap) (by rw [code]; rfl) (table_right h s (by rw [code]; rfl) (by simp [code]) (.inr ⟨rfl,rfl⟩) ok)
  · exact plain (range := .wrap) (by rw [code]; rfl) (branch_from_right h s code ok)
  · exact plain (range := .unsigned) (by rw [code]; rfl) (size_right h s (.inl ⟨code,rfl⟩) ok)
  · exact plain (range := .wrap) (by rw [code]; rfl) (size_right h s (.inr ⟨code,rfl⟩) ok)
  · cases h_ : c.number (base+r.offset) 4 <;> simp [Case.field,SystemLink.Rule.whole,h_] at ok
  · cases h_ : c.number (base+r.offset) 4 <;> simp [Case.field,SystemLink.Rule.whole,h_] at ok

end Short
