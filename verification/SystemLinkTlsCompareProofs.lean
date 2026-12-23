import SystemLinkCompareThread
import SystemLinkTlsForms

/-! Two files of one command use the same thread-local variables. For a file of another linker, each
access that the comparison has found reaches its variable in every thread, whatever has been bound. That is
the variable of the name that the inputs give, or the same byte of the same input section. -/
namespace SystemLink.Compare
open Relr Relr.Elf Relr.Store Relr.Dynamic
open Relr.Dynamic.Runtime (Call)
open Relr.Dynamic.Tls (Module Block Binding lookup)
open Thread (Way Variable Asks Quiet Modules Home Reaches reach Installed returned)
open LinkReference.TlsLower (Form Regs gdForm ldForm subForm ieForm descForm loadTP loadEffect)

variable {x : Image} {b : ByteArray} {v : View} {l : View.Loader} {t : Modules}

/-! ## Bytes of the file in memory -/

theorem Still.sub {a n p m : Nat} (h : Still v b a n) (low : a ≤ p) (high : p+m ≤ a+n) : Still v b p m := by
  intro w hw
  have := h w hw
  omega

theorem code_loaded (usual : v.Usual) (r : v.Read b) {a : Nat} {code : List Nat} (h : CodeAt v b a code)
    (still : code.length ≠ 0 → Still v b a code.length) (history : List Relr.Dynamic.Runtime.Call) :
    Store.read (v.memory b l history) (l.bias+a) code.length = code := by
  obtain ⟨p,at_,same⟩ := h
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [read_at,View.memory_loads usual r.layout history a _ p i at_ hj fun w hw => by have := still (by omega) w hw; omega,
    same i (List.mem_range.mpr hj)]
  simp [List.getD_eq_getElem?_getD,hj]

theorem number_loaded (usual : v.Usual) (r : v.Read b) {a n d : Nat} (h : numberAt v b a n = some d)
    (still : n ≠ 0 → Still v b a n) (history : List Relr.Dynamic.Runtime.Call) : peek n (v.memory b l history) (l.bias+a) = d := by
  obtain ⟨p,at_,rfl⟩ := Option.map_eq_some_iff.mp h
  unfold peek number
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  exact View.memory_loads usual r.layout history a n p i at_ hi fun w hw => by have := still (by omega) w hw; omega

theorem leads_loaded (usual : v.Usual) (r : v.Read b) {a site : Nat} (h : leads v b a = some site) (still : Still v b a 4)
    (history : List Relr.Dynamic.Runtime.Call) : reach (v.memory b l history) (l.bias+a) = (l.bias+site) % 2^64 := by
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
  unfold reach widen
  rw [number_loaded usual r hd (fun _ => still) history]
  simp only
  split <;> omega

theorem written_loaded (usual : v.Usual) (r : v.Read b) {a : Nat} {f : Form} (h : Written v b a f) (still : Still v b a f.code.length)
    (history : List Relr.Dynamic.Runtime.Call) : Installed (v.memory b l history) (l.bias+a) f := by
  obtain ⟨p,at_,same⟩ := h
  intro i lt out
  rw [View.memory_loads usual r.layout history a _ p i at_ lt fun w hw => by have := still w hw; omega]
  rcases same i (List.mem_range.mpr lt) with ⟨n,hn,_,_⟩ | eq
  · have := out n hn; omega
  · rw [eq]; simp [List.getD_eq_getElem?_getD,lt]

/-! ## The variable of each access -/

variable {contents : Array (Contents x v b)} {part : Contents x v b} {from_ : Origin}

/-- The modules of a running program fit this file. A program's own block is where its headers put it. -/
structure Fits (x : Image) (v : View) (t : Modules) : Prop where
  program : t.program = (setting x v).program
  gap : t.program = true → t.own.delta = (setting x v).gap

theorem Fits.asks (fits : Fits x v t) {w : Way} {p : Nat} {y : Variable}
    (h : Asks v b (setting x v).program (setting x v).gap w p y) : Asks v b t.program t.own.delta w p y := by
  rw [fits.program]
  cases e : (setting x v).program with
  | true => rw [e] at h; rw [fits.gap (fits.program.trans e)]; exact h
  | false =>
    rw [e] at h
    cases y <;> cases w <;> simpa [Asks] using h

/-- The address that the access computes in a thread. `base` is what the calls in the same section have
given, for a field with an offset alone. -/
def Found.result (u : Found x v b contents (setting x v) part from_) (m : File) (bias : Nat) (blocks : List Block) (tp resolver : Nat)
    (base : Option Nat) : Option Nat :=
  let a := bias+(part.base+u.reloc.offset)
  match u.shape with
  | .entry w _ => w.find m (reach m a) blocks tp resolver
  | .load _ => Way.initial.find m (reach m a) blocks tp resolver
  | .sum f _ => Way.initial.find m (reach m (a-f.back+12)) blocks tp resolver
  | .stored f n | .anchor f n => some ((tp+widen (peek 4 m (a-f.back+n))) % 2^64)
  | .start _ g => some ((tp+(2^64-g)) % 2^64)
  | .offset width => base.map fun p => (p+if width = 4 then widen (peek 4 m a) else peek width m a) % 2^64

/-- Where the calls of a section say that offsets count from. -/
def Origin.place (o : Origin) (t : Modules) (tp : Nat) : Nat :=
  match o with
  | .block => (t.own.block tp).base
  | .pointer => tp

private theorem below {m : Module} {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks) (live : m.block tp ∈ blocks) :
    m.delta ≤ tp ∧ tp < 2^64 ∧ (m.block tp).init.length ≤ m.delta := by
  simp only [Tls.layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  obtain ⟨_,_,_,_,_⟩ := (valid.2 _ live).1
  simp only [Module.block] at *
  omega

/-- The entries of an access lie in the lower half of memory, like every file of a user's program. -/
def Found.Low (u : Found x v b contents (setting x v) part from_) : Prop :=
  ∀ site, (∃ w, u.shape = .entry w site) ∨ u.shape = .load site ∨ (∃ f, u.shape = .sum f site) → site < 2^63

private theorem entry_step (usual : v.Usual) (r : v.Read b) (answers : t.Answers v b l) (fits : Fits x v t) {y : Variable}
    {m : Module} {off : Nat} (home : Home v b t y m off) {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks)
    (live : m.block tp ∈ blocks) (inside : off < (m.block tp).init.length) (history : List Relr.Dynamic.Runtime.Call)
    (low : l.bias ≤ 2^63) {a site : Nat} {w : Way} (to : leads v b a = some site) (still : Still v b a 4) (near : site < 2^63)
    (asks : Asks v b (setting x v).program (setting x v).gap w site y) (quiet : Quiet v b site ∧ (w = .general → Quiet v b (site+8))) :
    w.find (v.memory b l history) (reach (v.memory b l history) (l.bias+a)) blocks tp t.resolver = some ((m.block tp).base+off) := by
  rw [leads_loaded usual r to still history,Nat.mod_eq_of_lt (by omega)]
  exact Thread.entry_finds usual r answers (fits.asks asks) quiet home valid live inside history

/-- The access has the place that other offsets of its section count from, and no variable. -/
def Found.Anchors (u : Found x v b contents (setting x v) part from_) : Prop := u.reloc.code = 20 ∨ u.shape.anchors = true

/-- Every access that the comparison has found computes the address of its variable. -/
theorem found_finds (usual : v.Usual) (r : v.Read b) (answers : t.Answers v b l) (fits : Fits x v t)
    (u : Found x v b contents (setting x v) part from_) (still : Still v b part.base (origin x part.atom).size)
    (variable_ : ¬u.Anchors) {m : Module} {off : Nat} (home : Home v b t u.target m off) {blocks : List Block} {tp : Nat}
    (valid : Tls.layout blocks) (live : m.block tp ∈ blocks) (inside : off < (m.block tp).init.length)
    (history : List Relr.Dynamic.Runtime.Call) (low : l.bias ≤ 2^63) (near : u.Low) :
    u.result (v.memory b l history) l.bias blocks tp t.resolver (some (from_.place t tp)) = some ((m.block tp).base+off) := by
  obtain ⟨reloc,listed,shape,y,finds,settled,room,index,names,anchored,called⟩ := u
  dsimp only [Found.Low,Found.Anchors] at *
  have bounds := below valid live
  have place : (m.block tp).base = tp-m.delta := rfl
  cases shape with
  | entry w site =>
    obtain ⟨_,_,_,to,asks⟩ := finds
    dsimp only [Shape.span] at room
    exact entry_step (a := part.base+reloc.offset) usual r answers fits home valid live inside history low to (still.sub (by omega) (by omega))
      (near site (.inl ⟨w,rfl⟩)) asks settled
  | load site =>
    obtain ⟨_,_,_,to,asks⟩ := finds
    dsimp only [Shape.span] at room
    exact entry_step (a := part.base+reloc.offset) usual r answers fits home valid live inside history low to (still.sub (by omega) (by omega))
      (near site (.inr (.inl rfl))) asks ⟨settled,by simp⟩
  | sum f site =>
    obtain ⟨_,_,long,_,_,to,asks⟩ := finds
    dsimp only [Shape.span] at room
    have := entry_step usual r answers fits home valid live inside history low to (still.sub (by omega) (by omega))
      (near site (.inr (.inr ⟨f,rfl⟩))) asks ⟨settled,by simp⟩
    dsimp only [Found.result]
    rw [show l.bias+(part.base+reloc.offset)-f.back+12 = l.bias+(part.base+reloc.offset-f.back+12) by omega]
    exact this
  | stored f n =>
    obtain ⟨_,_,long,program,_,_,d,hd,rfl⟩ := finds
    obtain ⟨rfl,rfl⟩ := home
    dsimp only [Shape.span] at room
    have gap := fits.gap (fits.program.trans program)
    dsimp only [Found.result]
    rw [show l.bias+(part.base+reloc.offset)-f.back+n = l.bias+(part.base+reloc.offset-f.back+n) by omega,
      number_loaded usual r hd (fun _ => still.sub (by omega) (by omega)) history]
    congr 1
    omega
  | start f g => exact absurd (.inl finds.1) variable_
  | anchor f n => exact absurd (.inr rfl) variable_
  | offset width =>
    obtain ⟨kind,program,_,d,hd,rfl⟩ := finds
    obtain ⟨rfl,rfl⟩ := home
    dsimp only [Shape.span] at room
    have num := number_loaded (l := l) usual r hd (fun _ => still.sub (by omega) (by omega)) history
    dsimp only [Found.result]
    simp only [Option.map_some]
    have wide : width = 4 ∨ width = 8 := by omega
    have same : (if width = 4 then widen (peek 4 (v.memory b l history) (l.bias+(part.base+reloc.offset)))
        else peek width (v.memory b l history) (l.bias+(part.base+reloc.offset))) = if width = 4 then widen d else d := by
      split
      · rename_i four; subst four; rw [num]
      · rw [num]
    rw [same]
    congr 1
    cases from_ with
    | block => simp only [Origin.place,reduceCtorEq,ite_false] at inside ⊢; omega
    | pointer =>
      have gap := fits.gap (fits.program.trans (program rfl))
      simp only [Origin.place,ite_true] at inside ⊢
      omega

/-- A local-dynamic call of the section gives the place that its offsets count from. So does the offset of
`_TLS_MODULE_BASE_`, if the linker has stored zero for it. -/
theorem found_block (usual : v.Usual) (r : v.Read b) (answers : t.Answers v b l) (fits : Fits x v t)
    (u : Found x v b contents (setting x v) part from_) (still : Still v b part.base (origin x part.atom).size)
    (block : u.Anchors) {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks) (live : t.own.block tp ∈ blocks)
    (some_ : 0 < (t.own.block tp).init.length) (history : List Relr.Dynamic.Runtime.Call) (low : l.bias ≤ 2^63) (near : u.Low) :
    u.result (v.memory b l history) l.bias blocks tp t.resolver none = some (from_.place t tp) := by
  obtain ⟨reloc,listed,shape,y,finds,settled,room,index,names,anchored,called⟩ := u
  dsimp only [Found.Low,Found.Anchors] at *
  have bounds := below valid live
  have place : (t.own.block tp).base = tp-t.own.delta := rfl
  cases shape with
  | anchor f n =>
    obtain ⟨_,program,rfl,_,long,_,_,zero,_⟩ := finds
    dsimp only [Shape.span] at room
    dsimp only [Found.result]
    rw [show l.bias+(part.base+reloc.offset)-f.back+n = l.bias+(part.base+reloc.offset-f.back+n) by omega,
      number_loaded usual r zero (fun _ => still.sub (by omega) (by omega)) history]
    exact congrArg some (Nat.mod_eq_of_lt bounds.2.1)
  | entry w site =>
    have block := block.resolve_right (by simp [Shape.anchors])
    rw [ite_eq_left block] at names
    subst names
    obtain ⟨_,from_block,_,to,asks⟩ := finds
    dsimp only [Shape.span] at room
    have at_ : from_.place t tp = (t.own.block tp).base+0 := by rw [from_block block]; rfl
    rw [at_]
    exact entry_step (a := part.base+reloc.offset) usual r answers fits (y := .own 0) (m := t.own) (off := 0) ⟨rfl,rfl⟩ valid live some_ history low to (still.sub (by omega) (by omega))
      (near site (.inl ⟨w,rfl⟩)) asks settled
  | load site => have := finds.1; have := block.resolve_right (by simp [Shape.anchors]); omega
  | sum f site => have := finds.1; have := block.resolve_right (by simp [Shape.anchors]); omega
  | stored f n => exact absurd (block.resolve_right (by simp [Shape.anchors])) finds.1
  | start f g =>
    obtain ⟨_,program,_,_,_,_,rfl⟩ := finds
    have gap := fits.gap (fits.program.trans program)
    dsimp only [Found.result]
    congr 1
    cases from_ with
    | block => simp only [Origin.place,reduceCtorEq,ite_false]; omega
    | pointer => simp only [Origin.place,ite_true]; omega
  | offset width => have := finds.1; have := block.resolve_right (by simp [Shape.anchors]); omega

/-! ## The code -/

/-- Where an access did not change, its instruction is that of the input in memory. -/
theorem found_kept (usual : v.Usual) (r : v.Read b) (u : Found x v b contents (setting x v) part from_)
    (still : Still v b part.base (origin x part.atom).size) {w : Way} {site : Nat} (kept : u.shape = .entry w site)
    (history : List Relr.Dynamic.Runtime.Call) :
    Store.read (v.memory b l history) (l.bias+(part.base+u.reloc.offset-3)) 3 = before (origin x part.atom) u.reloc 3 := by
  have finds := u.finds
  have room := u.room
  rw [kept] at finds room
  dsimp only [Shape.span] at room
  have three : (before (origin x part.atom) u.reloc 3).length = 3 := by
    unfold before
    rw [ite_eq_left (by omega)]
    simp
  have := code_loaded (l := l) usual r finds.2.2.1 (fun _ => still.sub (by omega) (by rw [three]; omega)) history
  rwa [three] at this

/-- Where a call became a sum, the code reads the thread pointer and adds the word of the entry. The rest of the
old call has become the padding of the known form. -/
theorem found_sum (usual : v.Usual) (r : v.Read b) (u : Found x v b contents (setting x v) part from_)
    (still : Still v b part.base (origin x part.atom).size) {f : Form} {site : Nat} (sum : u.shape = .sum f site)
    (history : List Relr.Dynamic.Runtime.Call) :
    u.reloc.code = 19 ∧ Replaces (origin x part.atom) u.reloc f ∧
      Store.read (v.memory b l history) (l.bias+(part.base+u.reloc.offset-f.back)) 12 = loadTP ++ [0x48,0x03,0x05] ∧
      Store.read (v.memory b l history) (l.bias+(part.base+u.reloc.offset-f.back+16)) (f.code.length-16) = f.code.drop 16 := by
  have finds := u.finds
  have room := u.room
  rw [sum] at finds room
  dsimp only [Shape.span] at room
  obtain ⟨code,form,long,head,tail,_⟩ := finds
  refine ⟨code,form,?_,?_⟩
  · exact code_loaded (l := l) usual r head (fun _ => still.sub (by omega)
      (by simp only [loadTP,List.length_append,List.length_cons,List.length_nil]; omega)) history
  · have := code_loaded (l := l) usual r tail (fun _ => still.sub (by omega) (by rw [List.length_drop]; omega)) history
    rwa [List.length_drop] at this

/-- The same for a descriptor whose address became a load of its offset: only the operation differs. -/
theorem found_load (usual : v.Usual) (r : v.Read b) (u : Found x v b contents (setting x v) part from_)
    (still : Still v b part.base (origin x part.atom).size) {site : Nat} (load : u.shape = .load site)
    (history : List Relr.Dynamic.Runtime.Call) :
    u.reloc.code = 34 ∧ Store.read (v.memory b l history) (l.bias+(part.base+u.reloc.offset-3)) 3 =
      (before (origin x part.atom) u.reloc 3).set 1 0x8b := by
  have finds := u.finds
  have room := u.room
  rw [load] at finds room
  dsimp only [Shape.span] at room
  have three : ((before (origin x part.atom) u.reloc 3).set 1 0x8b).length = 3 := by
    unfold before
    rw [ite_eq_left (by omega)]
    simp
  have := code_loaded (l := l) usual r finds.2.2.1 (fun _ => still.sub (by omega) (by rw [three]; omega)) history
  rw [three] at this
  exact ⟨finds.1,this⟩

/-- A replacement with a number of its own is in memory. The theorems of `SystemLinkTlsForms` run it. -/
theorem found_stored (usual : v.Usual) (r : v.Read b) (u : Found x v b contents (setting x v) part from_)
    (still : Still v b part.base (origin x part.atom).size) {f : Form}
    (stored : (∃ n, u.shape = .stored f n) ∨ (∃ g, u.shape = .start f g) ∨ ∃ n, u.shape = .anchor f n)
    (history : List Relr.Dynamic.Runtime.Call) :
    Installed (v.memory b l history) (l.bias+(part.base+u.reloc.offset-f.back)) f := by
  have finds := u.finds
  have room := u.room
  rcases stored with ⟨n,h⟩ | ⟨g,h⟩ | ⟨n,h⟩ <;> rw [h] at finds room <;> dsimp only [Shape.span] at room
  · exact written_loaded usual r finds.2.2.2.2.2.1 (still.sub (by omega) (by omega)) history
  · exact written_loaded usual r finds.2.2.2.1 (still.sub (by omega) (by omega)) history
  · exact written_loaded usual r finds.2.2.2.2.2.2.1 (still.sub (by omega) (by omega)) history

/-- So running the replacement of a general-dynamic call returns the address of the variable, with all other
registers unchanged. -/
theorem general_returns (usual : v.Usual) (r : v.Read b) (answers : t.Answers v b l) (fits : Fits x v t)
    (u : Found x v b contents (setting x v) part from_) (still : Still v b part.base (origin x part.atom).size)
    (code : u.reloc.code = 19) {f : Form} {n : Nat} (stored : u.shape = .stored f n) {m : Module} {off : Nat}
    (home : Home v b t u.target m off) {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks) (live : m.block tp ∈ blocks)
    (inside : off < (m.block tp).init.length) (history : List Relr.Dynamic.Runtime.Call) (low : l.bias ≤ 2^63) (near : u.Low) (s : Regs) :
    LinkReference.TlsLower.run tp 3 s (Store.read (v.memory b l history) (l.bias+(part.base+u.reloc.offset-f.back)) f.code.length) =
      some (returned s ((m.block tp).base+off)) := by
  have finds := u.finds
  have room := u.room
  have value := found_finds usual r answers fits u still (by simp [Found.Anchors,code,stored,Shape.anchors]) home valid live inside history low near
  rw [stored] at finds room
  dsimp only [Shape.span] at room
  obtain ⟨_,form,_,_,imm,_⟩ := finds
  unfold Replaces at form
  simp only [code] at form
  obtain ⟨⟨g,c⟩,found,rfl⟩ := Option.map_eq_some_iff.mp form
  dsimp only at *
  have shape : g.imm = some 12 ∧ ∃ p q, gdForm p q = some (g,c) := by
    rcases Option.or_eq_some_iff.mp found with h | ⟨_,h⟩ <;> refine ⟨?_,_,_,h⟩ <;>
      (unfold gdForm at h; dsimp only at h; repeat' split at h
       all_goals first | contradiction | (cases h; rfl))
  obtain ⟨twelve,p,q,known⟩ := shape
  rw [twelve] at imm
  cases imm
  rw [Thread.general_runs known (found_stored usual r u still (.inl ⟨12,stored⟩) history)]
  unfold Found.result at value
  rw [stored] at value
  dsimp only at value
  rw [show l.bias+(part.base+u.reloc.offset)-g.back+12 = l.bias+(part.base+u.reloc.offset-g.back)+12 by omega] at value
  have value := Option.some.inj value
  exact congrArg some (funext fun i => by unfold returned LinkReference.TlsLower.set Thread.widen; unfold widen at value; split <;> omega)

/-- The call after an access goes to the function that the loader has found for `__tls_get_addr`, once that is bound. -/
theorem called_lands (usual : v.Usual) (r : v.Read b) {key : Key} {a : Nat} (c : Called x v b key a) (still : Still v b a 4)
    (history : List Relr.Dynamic.Runtime.Call) (ready : View.Ready v l history c.call.site) (low : l.bias ≤ 2^63)
    (near : c.call.site < 2^63 ∧ ∀ stub jump site, c.call = .direct stub jump site → stub < 2^63) :
    match c.call with
    | .direct .. => Goes (v.memory b l history) (reach (v.memory b l history) (l.bias+a)) (l.find c.row % 2^64)
    | .indirect _ => peek 8 (v.memory b l history) (reach (v.memory b l history) (l.bias+a)) = l.find c.row % 2^64 := by
  have word : peek 8 (v.memory b l history) (l.bias+c.call.site) = l.find c.row % 2^64 := by
    rw [View.word_loaded usual r c.word history ready ?_]
    · simp [View.Word.eval]
    · intro none_
      have := c.word
      simp only [View.word,none_,Option.map_eq_some_iff,reduceCtorEq,and_false,exists_false] at this
  have goes := c.goes
  have quiet := c.still
  generalize c.call = call at *
  cases call with
  | indirect site =>
    simp only [Call.site] at word near
    rw [leads_loaded usual r goes.2 still history,Nat.mod_eq_of_lt (by omega)]
    exact word
  | direct stub jump site =>
    simp only [Call.site] at word near
    obtain ⟨_,to,start,jumps,last⟩ := goes
    have quiet := quiet stub jump site rfl
    have near' := near.2 stub jump site rfl
    simp only
    rw [leads_loaded usual r to still history,Nat.mod_eq_of_lt (by omega)]
    have order : stub ≤ jump := by rcases start with h | ⟨h,_⟩ <;> omega
    have two := code_loaded (l := l) usual r jumps (fun _ => quiet.sub order (by simp; omega)) history
    have hop : Goes (v.memory b l history) (l.bias+jump) (l.find c.row % 2^64) := by
      have at_ : ∀ i (lt : i < 2), v.memory b l history (l.bias+jump+i) = [0xff,0x25][i] := by
        intro i lt
        have := congrArg (·[i]?) two
        simpa [Store.read,lt] using this
      refine .through (at_ 0 (by decide)) (at_ 1 (by decide)) ?_
      have target := leads_loaded (l := l) usual r last (quiet.sub (by omega) (by omega)) history
      have : jumpTarget (l.bias+jump+1) (value (Store.read (v.memory b l history) (l.bias+jump+2) 4)) = l.bias+site := by
        unfold reach at target
        unfold jumpTarget
        change _ = _ at target
        simp only [peek] at target
        rw [show l.bias+(jump+2) = l.bias+jump+2 by omega] at target
        rw [Nat.mod_eq_of_lt (show l.bias+site < 2^64 by omega)] at target
        rw [← target]
        congr 1
      rw [this]
      change Goes _ (peek 8 (v.memory b l history) (l.bias+site)) _
      rw [word]
      exact .stay _
    rcases start with rfl | ⟨rfl,guard⟩
    · exact hop
    · refine .land (fun i hi => ?_) (by rwa [Nat.add_assoc])
      have four := code_loaded (l := l) usual r guard (fun _ => quiet.sub (by omega) (by simp; omega)) history
      have := congrArg (·[i]?) four
      have lt := List.mem_range.mp hi
      simp only [Store.read,List.length_cons,List.length_nil,List.getElem?_map] at this
      rw [List.getElem?_range (by simpa using lt)] at this
      simp only [Option.map_some] at this
      rw [List.getD_eq_getElem?_getD,← this]
      rfl

/-! ## The initial image -/

/-- A compared section has its input bytes in the image that each thread starts with, except near
relocations, and zeros where the input has none. Every linker can have it at another offset. -/
theorem part_starts {start : Nat} (r : v.Read b) (sizes : t.own.segment.filesz ≤ t.own.segment.memsz) (im : Thread.Imaged b v t start) (s : Contents x v b)
    (tls : (origin x s.atom).tls = true) {q : Nat} (lt : q < (origin x s.atom).size) (away : touched s.loose q = false) :
    start ≤ s.base ∧ s.base-start+q < t.own.segment.memsz ∧
      t.initial (s.base-start+q) = if (origin x s.atom).zero then 0 else bytes (origin x s.atom).data q := by
  obtain ⟨align,ht⟩ := im.template
  obtain ⟨tm,htm,_,inside⟩ := s.thread tls (by omega)
  rw [ht] at htm
  cases htm
  cases zero : (origin x s.atom).zero with
  | true =>
    simp only [zero,ite_true] at inside
    refine ⟨by omega,by omega,?_⟩
    rw [Thread.Modules.initial,ite_eq_right (by omega)]
    rfl
  | false =>
    simp only [zero,Bool.false_eq_true,ite_false] at inside
    have copied := s.copied
    simp only [show (origin x s.atom).size ≠ 0 by omega,zero,ite_false,Bool.false_eq_true] at copied
    obtain ⟨_,p,at_,same⟩ := copied
    have offset := im.mapped.resolve_left (by omega)
    have part := Mapping.mapRange_subrange r.layout offset (s.base-start) (origin x s.atom).size (by omega) (by omega)
    rw [show start+(s.base-start) = s.base by omega] at part
    have eq : p = t.own.segment.offset+(s.base-start) := Option.some.inj (at_.symm.trans part)
    have byte := List.all_eq_true.mp same q (List.mem_range.mpr lt)
    rw [away,Bool.or_false,beq_iff_eq] at byte
    refine ⟨by omega,by omega,?_⟩
    rw [Thread.Modules.initial,ite_eq_left (by omega),im.file,← Nat.add_assoc,← eq,byte]
    rfl

/-! ## Two files -/

/-- Both variables are the same one of the inputs: the loader looks for one name and version, or they are one place
in one input section. -/
inductive Same {a c : ByteArray} {v w : View} (left : Array (Contents x v a)) (right : Array (Contents x w c)) : Variable → Variable → Prop where
  | named {m n e : Nat} {p q : View.Symbol} (one : v.symbol a m = some p) (two : w.symbol c n = some q) (name : p.name = q.name)
      (version : p.version = q.version) : Same left right (.named m e) (.named n e)
  | own {m n : Nat} {p : Contents x v a} {q : Contents x w c} {i j : Nat × Nat × Nat × Nat} {d : Int} (one : p ∈ left) (two : q ∈ right)
      (file : (x.plan.atoms[p.atom]!).file = (x.plan.atoms[q.atom]!).file)
      (section_ : (x.plan.atoms[p.atom]!).data.index = (x.plan.atoms[q.atom]!).data.index)
      (first : v.template = some i) (second : w.template = some j)
      (here : (m : Int) = ((p.base : Int)-i.1+d) % 2^64) (there : (n : Int) = ((q.base : Int)-j.1+d) % 2^64) :
      Same left right (.own m) (.own n)
  /-- An offset from the start of the block. -/
  | start {n : Nat} : Same left right (.own n) (.own n)

variable {a c : ByteArray} {w : View} {left : Array (Contents x v a)} {right : Array (Contents x w c)}
  {one : Contents x v a} {two : Contents x w c} {o p : Origin}

/-- Two files that both compare equal to one plan use the same variable for each access of the inputs, whatever
code and entries each linker has chosen. They have to agree on whether to leave the search to the loader. A
missing optional variable is not one. -/
theorem same_variable (u : Found x v a left (setting x v) one o) (z : Found x w c right (setting x w) two p) (atom : one.atom = two.atom)
    (reloc : u.reloc = z.reloc) (there : x.plan.place (x.plan.link.key (x.plan.atoms[one.atom]!).file u.reloc.symbol) ≠ .missing)
    (search : u.target.byName = z.target.byName) : Same left right u.target z.target := by
  have first := u.names
  have second := z.names
  rw [← reloc,← atom] at second
  by_cases block : u.reloc.code = 20
  · rw [ite_eq_left block] at first second
    rw [first,second]
    exact .start
  rw [ite_eq_right block] at first second
  generalize u.target = y at *
  generalize z.target = y' at *
  cases y <;> cases y' <;> simp only [Variable.byName,reduceCtorEq] at search
  · obtain ⟨e,s,hs,name,version⟩ := first
    obtain ⟨e',s',hs',name',version'⟩ := second
    have same := Int.ofNat.inj (e.trans e'.symm)
    subst same
    exact .named hs hs' (name.trans name'.symm) (version.trans version'.symm)
  · unfold Names at first second
    simp only at first second
    cases h : x.plan.place (x.plan.link.key (x.plan.atoms[one.atom]!).file u.reloc.symbol) with
    | inside f n off =>
      simp only [h] at first second
      obtain ⟨s,hs,file,index,i,hi,eq⟩ := first
      obtain ⟨s',hs',file',index',j,hj,eq'⟩ := second
      exact .own (d := off+addendOf u.reloc) (Array.mem_of_getElem? hs) (Array.mem_of_getElem? hs') (file.trans file'.symm)
        (index.trans index'.symm) hi hj (by rw [eq]; congr 1; omega) (by rw [eq']; congr 1; omega)
    | layout m =>
      simp only [h] at first second
      have same := Int.ofNat.inj (first.2.trans second.2.symm)
      subst same
      exact .start
    | missing => exact absurd h there
    | _ => simp only [h] at first

/-- One loaded definition for one name and version, as when both programs have the same libraries. -/
def Alike (a c : ByteArray) (v w : View) (t t' : Modules) : Prop :=
  ∀ m n e off off' p q k k', v.symbol a m = some p → w.symbol c n = some q → p.name = q.name → p.version = q.version →
    Home v a t (.named m e) k off → Home w c t' (.named n e) k' off' → off = off' ∧ k.file = k'.file ∧ k.segment = k'.segment

/-- In each thread of either program, the access computes the address of its variable, which no other thread or
module shares. A variable of a library is the same byte of the same library, and starts with the same value. The two
programs can have other load addresses, module numbers, code, entries and orders of first calls. -/
theorem equivalent (usual : v.Usual) (usual' : w.Usual) (read : v.Read a) (read' : w.Read c) {l l' : View.Loader} {t t' : Modules}
    (answers : t.Answers v a l) (answers' : t'.Answers w c l') (fits : Fits x v t) (fits' : Fits x w t')
    (u : Found x v a left (setting x v) one o) (z : Found x w c right (setting x w) two p) (atom : one.atom = two.atom)
    (reloc : u.reloc = z.reloc) (variable_ : ¬u.Anchors) (variable' : ¬z.Anchors)
    (there : x.plan.place (x.plan.link.key (x.plan.atoms[one.atom]!).file u.reloc.symbol) ≠ .missing)
    (search : u.target.byName = z.target.byName)
    (still : Still v a one.base (origin x one.atom).size) (still' : Still w c two.base (origin x two.atom).size)
    {m m' : Module} {off off' : Nat} (home : Home v a t u.target m off) (home' : Home w c t' z.target m' off')
    (sizes : m.segment.filesz ≤ m.segment.memsz) (sizes' : m'.segment.filesz ≤ m'.segment.memsz)
    (inside : off < m.segment.memsz) (inside' : off' < m'.segment.memsz) (before_ after_ : List Relr.Dynamic.Runtime.Call)
    (low : l.bias ≤ 2^63) (low' : l'.bias ≤ 2^63) (near : u.Low) (near' : z.Low)
    {blocks blocks' : List Block} {tp tp' : Nat} (valid : Tls.layout blocks) (valid' : Tls.layout blocks')
    (live : m.block tp ∈ blocks) (live' : m'.block tp' ∈ blocks') :
    Same left right u.target z.target ∧
      Reaches blocks tp m off (u.result (v.memory a l before_) l.bias blocks tp t.resolver (some (o.place t tp))) ∧
      Reaches blocks' tp' m' off' (z.result (w.memory c l' after_) l'.bias blocks' tp' t'.resolver (some (p.place t' tp'))) ∧
      (u.target.byName = true → Alike a c v w t t' → off = off' ∧
        ∀ f g : File, Tls.initialMemory f blocks ((m.block tp).base+off) = Tls.initialMemory g blocks' ((m'.block tp').base+off')) := by
  have same := same_variable u z atom reloc there search
  have size : off < (m.block tp).init.length := by rwa [Thread.block_size sizes]
  have size' : off' < (m'.block tp').init.length := by rwa [Thread.block_size sizes']
  have starts := Thread.starts valid live inside
  have starts' := Thread.starts valid' live' inside'
  refine ⟨same,⟨found_finds usual read answers fits u still variable_ home valid live size before_ low near,
      Thread.isolated_at valid live size,starts⟩,
    ⟨found_finds usual' read' answers' fits' z still' variable' home' valid' live' size' after_ low' near',
      Thread.isolated_at valid' live' size',starts'⟩,?_⟩
  intro named alike
  generalize u.target = y at *
  generalize z.target = y' at *
  cases same with
  | named hs hs' name version =>
    obtain ⟨rfl,file,segment⟩ := alike _ _ _ _ _ _ _ _ _ hs hs' name version home home'
    refine ⟨rfl,fun f g => ?_⟩
    rw [starts,starts',file,segment]
  | own => cases named
  | start => cases named

/-- A variable of the inputs starts with the same value in both programs: its bytes in the input section, or zero. -/
theorem same_start {t t' : Modules} {start start' : Nat} (read : v.Read a) (read' : w.Read c) (im : Thread.Imaged a v t start)
    (im' : Thread.Imaged c w t' start') (sizes : t.own.segment.filesz ≤ t.own.segment.memsz)
    (sizes' : t'.own.segment.filesz ≤ t'.own.segment.memsz) {s : Contents x v a} {s' : Contents x w c} (atom : s.atom = s'.atom)
    (tls : (origin x s.atom).tls = true) {q : Nat} (lt : q < (origin x s.atom).size) (away : touched s.loose q = false)
    (away' : touched s'.loose q = false) :
    t.initial (s.base-start+q) = t'.initial (s'.base-start'+q) := by
  rw [(part_starts read sizes im s tls lt away).2.2,
    (part_starts read' sizes' im' s' (by rw [← atom]; exact tls) (by rw [← atom]; exact lt) away').2.2,atom]

end SystemLink.Compare
