import SystemLinkMemoryProofs
import SystemLinkThread
import SystemLinkScanProofs
import DynTlsElf

/-! Thread-local variables of a running program. A finished file has GOT entries for them, and the
loader fills these in from the modules that it has loaded. For a file of any linker, this says which
byte of which block the code reaches in each thread, after any calls have bound functions. -/
namespace SystemLink.Thread
open Relr Relr.Elf Relr.Store Relr.Dynamic
open Relr.Dynamic.Runtime (Call)
open Relr.Dynamic.Tls (Module Block Binding lookup dtpoff gd ie runDesc)

/-- The address that the code computes from the entry at `p` in the thread `tp`. -/
def Way.find (w : Way) (m : File) (p : Nat) (blocks : List Block) (tp resolver : Nat) : Option Nat :=
  match w with
  | .general => gd blocks tp (peek 8 m p) (peek 8 m (p+8))
  | .initial => some (ie tp (peek 8 m p))
  | .descriptor => runDesc resolver tp (peek 8 m p,peek 8 m (p+8))

/-- What the loader knows of thread-local storage when it fills in the words of one file. -/
structure Modules where
  /-- This file. -/
  own : Module
  /-- The modules with public variables, in search order. -/
  scope : List Module
  /-- The code of descriptors, which returns their argument. -/
  resolver : Nat
  /-- The file is the program itself, so its module number and its place are known in advance. -/
  program : Bool

variable {v : View} {b : ByteArray} {l : View.Loader} {t : Modules}

/-- The loader answers by the ABI. Module zero of a request is the file itself, and a name is
looked up in the scope. -/
structure Modules.Answers (t : Modules) (v : View) (b : ByteArray) (l : View.Loader) : Prop where
  small : t.own.id < 2^64 ∧ t.resolver < 2^64
  number : l.module 0 = t.own.id ∧ (t.program = true → t.own.id = 1)
  place : (l.thread 0+t.own.delta) % 2^64 = 0
  named : ∀ row s w, row ≠ 0 → v.symbol b row = some s → lookup t.scope s.name = some w →
    l.module row = w.id ∧ l.block row = w.value ∧ (l.thread row+w.delta) % 2^64 = w.value % 2^64 ∧ w.id < 2^64
  descriptor : ∀ row addend, l.descriptor row addend = (t.resolver,l.thread row+addend)

/-- The module and the offset in its block where this variable is. -/
def Home (v : View) (b : ByteArray) (t : Modules) : Variable → Module → Nat → Prop
  | .named row a, m, off => ∃ s d, v.symbol b row = some s ∧ m ∈ t.scope ∧ d ∈ m.defs ∧ d.name = s.name ∧
      (d.value+a) % 2^64 = off ∧ lookup t.scope s.name = some ⟨s.name,m.id,m.delta,d.value⟩
  | .own n, m, off => m = t.own ∧ off = n

/-- Each name that some module defines has a home, the first that the search finds. -/
theorem home_found {row a : Nat} {s : View.Symbol} (sym : v.symbol b row = some s)
    (found : (lookup t.scope s.name).isSome = true) : ∃ m off, Home v b t (.named row a) m off := by
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨name,_,m,hm,d,hd,same,id,delta,value⟩ := Tls.selected hw
  refine ⟨m,_,s,d,sym,hm,hd,same,rfl,?_⟩
  rw [hw,id,delta,value,← name]

/-! ## Words in memory -/

/-- No two relocations have the same place. -/
theorem _root_.SystemLink.View.Read.unique (r : v.Read b) {d e : Entry} (hd : d ∈ v.entries) (he : e ∈ v.entries) (site : d.site = e.site)
    (some_ : v.written b d ≠ 0) (some' : v.written b e ≠ 0) : d = e := by
  have h : (v.entries.map fun e => (e.site,v.written b e)).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 :=
    (List.pairwise_append.mp r.apart).1
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
  have at_ := List.pairwise_iff_getElem.mp (List.pairwise_map.mp h)
  rcases Nat.lt_trichotomy i j with lt | same | lt
  · have := at_ i j hi hj lt; simp only at this; omega
  · subst same; rfl
  · have := at_ j i hj hi lt; simp only at this; omega

/-- A word that is not the address of a function has its value from the start. -/
theorem ready_other (usual : v.Usual) (r : v.Read b) {a : Nat} {w : View.Word} (means : v.word b a = some w)
    (other : ∀ row n, w ≠ .found row n) (history : List Call) : View.Ready v l history a := by
  intro e mem site jump
  exfalso
  cases hit : v.sites[a]? with
  | none =>
    have := r.sites
    have listed : ∀ (es : List Entry) (m : Std.HashMap Nat Entry), (e ∈ es ∨ (m[a]?).isSome = true) →
        ((es.foldl (fun m e => m.insert e.site e) m)[a]?).isSome = true := by
      intro es
      induction es with
      | nil => intro m h; simpa using h
      | cons d es ih =>
        intro m h
        rw [List.foldl_cons]
        apply ih
        simp only [Std.HashMap.getElem?_insert]
        rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · right; simp [site]
          · exact .inl h
        · right; split <;> simp [h]
    have := listed v.entries {} (.inl mem)
    rw [← r.sites,hit] at this
    cases this
  | some d =>
    obtain ⟨hd,same⟩ := r.listed hit
    have written : ∀ {r}, v.machine.request d.code = some r → r ≠ .copy → v.written b d ≠ 0 := by
      intro r h no
      unfold View.written
      rw [h]
      cases r <;> simp_all [Machine.written,Machine.slot,View.written_eight usual]
    simp only [View.word,hit] at means
    have copy : v.machine.request d.code ≠ some .copy := by intro h; simp [h] at means
    cases q : v.machine.request d.code with
    | none => simp [q] at means
    | some x =>
      have := r.unique hd mem (same.trans site.symm) (written q (by rintro rfl; exact copy q))
        (by unfold View.written; rw [jump]; simp [Machine.written,View.written_eight usual])
      subst this
      simp only [jump,View.whole_usual usual,Bool.false_eq_true,ite_false,Option.some.injEq] at means
      exact other _ _ means.symm

/-- What a word holds that is not the address of a function. -/
theorem word_value (usual : v.Usual) (r : v.Read b) {a : Nat} {w : View.Word} (means : v.word b a = some w)
    (other : ∀ row n, w ≠ .found row n)
    (alone : v.sites[a]? = none → ∀ s ∈ v.writes b, s.1+s.2 ≤ a ∨ a+8 ≤ s.1) (history : List Call) :
    peek 8 (v.memory b l history) (l.bias+a) = w.eval l.toChoice :=
  View.word_loaded usual r means history (ready_other usual r means other history) alone

/-- The two words of a descriptor. -/
theorem descriptor_value (usual : v.Usual) (r : v.Read b) {a : Nat} {e : Entry} (hit : v.sites[a]? = some e)
    (kind : v.machine.request e.code = some .descriptor) (history : List Call) :
    peek 8 (v.memory b l history) (l.bias+a) = (l.descriptor e.row e.addend).1 % 2^64 ∧
      peek 8 (v.memory b l history) (l.bias+a+8) = (l.descriptor e.row e.addend).2 % 2^64 := by
  obtain ⟨mem,rfl⟩ := r.listed hit
  have size : v.written b e = 16 := by
    unfold View.written; rw [kind]; simp [Machine.written,Machine.slot,View.written_eight usual]
  have value := View.entry_loaded (l := l) usual r.apart mem (by rw [size]; decide) history
  rw [size] at value
  simp only [Runtime.content,View.cell,View.action,kind] at value
  have pair : read (v.memory b l history) (l.bias+e.site) (8+8) =
      read (v.memory b l history) (l.bias+e.site) 8 ++ read (v.memory b l history) (l.bias+e.site+8) 8 := by
    simp only [Store.read,List.range_add,List.map_append,List.map_map]
    exact congrArg _ (List.map_congr_left fun i _ => by simp [Nat.add_assoc])
  obtain ⟨one,two⟩ := List.append_inj (pair.symm.trans value) (by simp)
  exact ⟨View.peek_word one,View.peek_word two⟩

/-! ## The variable of each thread -/

/-- Writes to thread-local storage reach this byte only from the same thread and module. -/
def Isolated (blocks : List Block) (home : Block) (p : Nat) : Prop :=
  ∀ (m : File) (writes : List Tls.Change), (∀ c ∈ writes, Tls.admitted blocks c) →
    queue m (writes.map Tls.Change.write) p =
      queue m ((writes.filter fun c => c.owner.key == home.key).map Tls.Change.write) p

theorem isolated_at {blocks : List Block} {home : Block} (valid : Tls.layout blocks) (live : home ∈ blocks) {off : Nat}
    (lt : off < home.init.length) : Isolated blocks home (home.base+off) := by
  intro m writes ok
  have eq := congrArg (fun bs : List Nat => bs[off]?) (Tls.isolation valid live m writes ok)
  rw [List.getElem?_eq_getElem (by simpa),List.getElem?_eq_getElem (by simpa),read_at,read_at] at eq
  exact Option.some.inj eq

/-- The code computes the address of this variable in every thread that has the module, whatever
has been bound. -/
theorem entry_finds (usual : v.Usual) (r : v.Read b) (answers : t.Answers v b l) {w : Way} {p : Nat} {x : Variable}
    (asks : Asks v b t.program t.own.delta w p x) (quiet : Quiet v b p ∧ (w = .general → Quiet v b (p+8))) {m : Module} {off : Nat} (home : Home v b t x m off) {blocks : List Block} {tp : Nat}
    (valid : Tls.layout blocks) (live : m.block tp ∈ blocks) (inside : off < (m.block tp).init.length) (history : List Call) :
    w.find (v.memory b l history) (l.bias+p) blocks tp t.resolver = some ((m.block tp).base+off) := by
  have fit : off < 2^64 ∧ m.id < 2^64 ∧ m.delta ≤ tp ∧ tp < 2^64 ∧ (m.block tp).init.length ≤ m.delta := by
    have valid := valid
    simp only [Tls.layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
    obtain ⟨_,_,_,_,_⟩ := (valid.2 _ live).1
    simp only [Module.block] at *
    omega
  have small := answers.small.2
  have reach := Tls.addresses valid live t.resolver off 0 (by simpa [dtpoff,Nat.mod_eq_of_lt fit.1] using inside)
  simp only [dtpoff,Nat.add_zero,Nat.mod_eq_of_lt fit.1,Tls.dtpmod,Module.block,Nat.mod_eq_of_lt fit.2.1] at reach
  obtain ⟨general,initial,argument⟩ := reach
  have offset : ∀ n, (n+m.delta) % 2^64 = off % 2^64 → n % 2^64 = Tls.tpoff (m.block tp) off 0 := by
    intro n h
    simp only [Tls.tpoff,Module.block]
    omega
  cases x with
  | named row a =>
    obtain ⟨nonzero,asks⟩ := asks
    obtain ⟨s,d,sym,_,_,_,sum,found⟩ := home
    obtain ⟨hm,hb,ht,_⟩ := answers.named row s _ nonzero sym found
    simp only at hm hb ht
    cases w with
    | general =>
      obtain ⟨one,two⟩ := asks
      simp only [Way.find,Nat.add_assoc]
      rw [word_value usual r one (by simp) quiet.1,word_value usual r two (by simp) (quiet.2 rfl)]
      simp only [View.Word.eval,hm,hb,sum,Nat.mod_eq_of_lt fit.2.1]
      exact general
    | initial =>
      simp only [Way.find]
      rw [word_value usual r asks (by simp) quiet.1]
      simp only [View.Word.eval]
      rw [offset _ (by omega)]
      exact congrArg some initial
    | descriptor =>
      obtain ⟨e,hit,kind,rfl,add⟩ := asks
      simp only [Way.find]
      rw [(descriptor_value usual r hit kind history).1,(descriptor_value usual r hit kind history).2,answers.descriptor,add]
      simp only [Nat.mod_eq_of_lt small]
      rw [offset (l.thread e.row+a) (by omega)]
      exact argument
  | own n =>
    obtain ⟨rfl,rfl⟩ := home
    cases w with
    | general =>
      obtain ⟨one,two⟩ := asks
      have first : peek 8 (v.memory b l history) (l.bias+p) = t.own.id := by
        cases h : v.word b p with
        | none => simp [h,Self] at one
        | some y =>
          rw [h] at one
          unfold Self at one
          split at one
          · rename_i e; cases e
            rw [word_value usual r h (by simp) quiet.1,View.Word.eval,answers.number.1,Nat.mod_eq_of_lt fit.2.1]
          · rename_i e; cases e
            rw [word_value usual r h (by simp) quiet.1,View.Word.eval,answers.number.2 one]
          · exact one.elim
      simp only [Way.find,Nat.add_assoc]
      rw [first,word_value usual r two (by simp) (quiet.2 rfl),View.Word.eval,Nat.mod_eq_of_lt fit.1]
      exact general
    | initial =>
      simp only [Way.find]
      have value : peek 8 (v.memory b l history) (l.bias+p) = Tls.tpoff (t.own.block tp) off 0 := by
        rcases asks with one | ⟨_,n,one,eq⟩
        · rw [word_value usual r one (by simp) quiet.1]
          simp only [View.Word.eval]
          apply offset
          have := answers.place
          omega
        · have one : v.word b p = some (.fixed n) := by split at one <;> simp_all
          rw [word_value usual r one (by simp) quiet.1]
          exact offset _ eq
      rw [value]
      exact congrArg some initial
    | descriptor =>
      obtain ⟨e,hit,kind,row,rfl⟩ := asks
      simp only [Way.find]
      rw [(descriptor_value usual r hit kind history).1,(descriptor_value usual r hit kind history).2,answers.descriptor,row]
      simp only [Nat.mod_eq_of_lt small]
      rw [offset (l.thread 0+e.addend) (by have := answers.place; omega)]
      exact argument

/-- What a variable holds when a thread starts: the byte of the initial image of its module, or zero
after it. -/
theorem starts {m : Module} {off : Nat} {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks) (live : m.block tp ∈ blocks)
    (inside : off < m.segment.memsz) (f : File) :
    Tls.initialMemory f blocks ((m.block tp).base+off) =
      if off < m.segment.filesz then bytes m.file (m.segment.offset+off) else 0 := by
  have value := Tls.template_exact m.file m.segment off inside
  change (m.block tp).init[off]? = _ at value
  rw [← Tls.initialized valid live f] at value
  obtain ⟨_,byte⟩ := List.getElem?_eq_some_iff.mp value
  rw [read_at] at byte
  exact byte

/-- The three results together: the address, that no other thread or module shares it, and the
first value. -/
structure Reaches (blocks : List Block) (tp : Nat) (m : Module) (off : Nat) (address : Option Nat) : Prop where
  address : address = some ((m.block tp).base+off)
  alone : Isolated blocks (m.block tp) ((m.block tp).base+off)
  value : ∀ f : File, Tls.initialMemory f blocks ((m.block tp).base+off) =
    if off < m.segment.filesz then bytes m.file (m.segment.offset+off) else 0

theorem block_size {m : Module} (sizes : m.segment.filesz ≤ m.segment.memsz) (tp : Nat) :
    (m.block tp).init.length = m.segment.memsz := Tls.template_size sizes

theorem entry_reaches (usual : v.Usual) (r : v.Read b) (answers : t.Answers v b l) {w : Way} {p : Nat} {x : Variable}
    (asks : Asks v b t.program t.own.delta w p x) (quiet : Quiet v b p ∧ (w = .general → Quiet v b (p+8))) {m : Module} {off : Nat} (home : Home v b t x m off) (sizes : m.segment.filesz ≤ m.segment.memsz)
    (inside : off < m.segment.memsz) {blocks : List Block} {tp : Nat}
    (valid : Tls.layout blocks) (live : m.block tp ∈ blocks) (history : List Call) :
    Reaches blocks tp m off (w.find (v.memory b l history) (l.bias+p) blocks tp t.resolver) := by
  have lt : off < (m.block tp).init.length := by rwa [block_size sizes]
  exact ⟨entry_finds usual r answers asks quiet home valid live lt history,isolated_at valid live lt,starts valid live inside⟩

end SystemLink.Thread
