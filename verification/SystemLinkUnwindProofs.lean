import SystemLinkUnwindCheck
import LinkReferenceDynamicSourceProofs

/-! What an unwinder finds in memory in a file that compares equal to a plan, at any load address
and after any sequence of first calls. It starts from the code address where a call has stopped.
Two files of one plan give it the same rules and the same exception tables, wherever they put the
records, the code and the types. -/
namespace SystemLink.Unwinding
open Relr.Elf LinkReference.Frames
open Relr.Store (File read)
open Relr.Dynamic.PltX86 (rip)
open Relr.Dynamic.Runtime (Call)
open LinkReference.Dynamic.RuntimeCompare.Unwind (inspectSite control maskControl array field)

variable {x : Image} {m : Atoms x} {b : ByteArray} {s : Sight m b} {l : View.Loader} {history : List Call}
  {address : Key → Nat} {code : Nat} {w : Where}

/-! ## The search table -/

/-- The header of the table gives the number of rows. -/
theorem Indexed.loadedHeader {a : Nat} (h : Indexed s a) :
    peek 4 (s.mem l history) a = 0x3b031b01 ∧ peek 4 (s.mem l history) (a+8) = s.table.size := by
  obtain ⟨_,_,_,p,off,quiet,_,format,count,_⟩ := h
  have still : s.Still a (12+8*s.table.size) p := ⟨off,quiet⟩
  exact ⟨(still.word (i := 0) (by omega)).trans format,(still.word (i := 8) (by omega)).trans count⟩

/-- Each row in memory leads to the function and to its record. -/
theorem Indexed.loadedRow {a i : Nat} (h : Indexed s a) (lt : i < s.table.size) :
    rip (l.bias+a) (peek 4 (s.mem l history) (a+(12+8*i))) = l.bias+(s.table[i]!).1 ∧
      rip (l.bias+a) (peek 4 (s.mem l history) (a+(16+8*i))) = l.bias+(s.table[i]!).2 := by
  obtain ⟨_,_,_,p,off,quiet,_,_,_,rows⟩ := h
  have still : s.Still a (12+8*s.table.size) p := ⟨off,quiet⟩
  obtain ⟨⟨near,code⟩,near',record⟩ := rows i (List.mem_range.mpr lt)
  rw [still.word (by omega),still.word (by omega),code,record]
  exact ⟨Relr.Dynamic.PltX86.displacement near _,Relr.Dynamic.PltX86.displacement near' _⟩

/-! ## One frame -/

section Frame
variable {c : Contribution} {r : Recipe c}

/-- The instructions of the record at `at_`, whose size comes from its first word. -/
def loadedOps (mem : File) (at_ first : Nat) : Option (List Cfa.Op) :=
  Cfa.decode (read mem (at_+first) (4+peek 4 mem at_-first))

/-- How to find the caller from `off` bytes into the function of the record at `at_`. -/
def loadedRule (mem : File) (at_ first off : Nat) : Option Cfa.Row :=
  (loadedOps mem at_ first).bind fun ops => Cfa.lookup ops (peek 4 mem (at_+12)) off

/-- The size of the record and the way back to its header. -/
theorem FrameAt.common (h : FrameAt s r code w) :
    let mem := s.mem l history
    peek 4 mem w.at_ = w.len ∧ w.cie+peek 4 mem (w.at_+4) = w.at_+4 ∧ peek 4 mem w.cie = w.clen ∧ peek 4 mem (w.cie+4) = 0 := by
  have big := r.bounds
  have one := h.first
  have two := h.rules
  have at_ := fun {i} (fit : i+4 ≤ 4+w.len) => h.record.word (l := l) (history := history) (i := i) fit
  have top := fun {i} (fit : i+4 ≤ 4+w.clen) => h.header.word (l := l) (history := history) (i := i) fit
  refine ⟨(at_ (i := 0) (by omega)).trans h.size,?_,(top (i := 0) (by omega)).trans h.width.1,?_⟩
  · rw [at_ (i := 4) (by omega)]
    exact h.back
  · rw [top (i := 4) (by omega)]
    exact h.width.2

/-- The record names the function and its size, and its instructions are those of the input. -/
theorem FrameAt.loadedProgram (h : FrameAt s r code w) :
    let mem := s.mem l history
    rip (l.bias+(w.at_+8)) (peek 4 mem (w.at_+8)) = l.bias+code ∧ peek 4 mem (w.at_+12) = r.span ∧
      loadedOps mem w.at_ r.first = some r.ops ∧ (Cfa.interpret r.ops r.span).isSome = true := by
  have big := r.bounds
  have one := h.first
  refine ⟨h.names.loaded,(h.record.word (i := 12) (by omega)).trans h.span,?_,r.runs⟩
  unfold loadedOps
  rw [h.common.1,h.record.part (by omega)]
  exact h.program

/-- The header has the first instructions of the input. -/
theorem FrameAt.loadedInitial (h : FrameAt s r code w) :
    loadedOps (s.mem l history) w.cie r.rules = some r.opening := by
  have two := h.rules
  unfold loadedOps
  rw [h.common.2.2.1,h.header.part (by omega)]
  exact h.opening

/-- Every compiler starts a function in this way. The interpreter then has the state from which it
runs the instructions of the record. -/
theorem FrameAt.initialized (h : FrameAt s r code w) (usual : r.opening = [.define 7 8,.save 16 (.slot (-8))]) :
    (loadedOps (s.mem l history) w.cie r.rules).bind (fun ops => ops.foldlM Cfa.step {row := ⟨0,0,none,[]⟩}) =
      some ({} : Cfa.State) := by
  rw [h.loadedInitial,usual]
  rfl

/-- The other bytes of the record are those of the input, apart from the pointers. -/
theorem FrameAt.loadedHead (h : FrameAt s r code w) {j : Nat} (low : 16 ≤ j) (high : j < r.first)
    (out : ∀ f ∈ r.lsda, j < f ∨ f+4 ≤ j) : s.mem l history (w.at_+j) = bytes c.data (r.start+j) := by
  have one := h.first
  rw [h.record.byte (by omega)]
  rcases h.head j (by simp only [List.mem_range'_1]; omega) with ⟨f,hf,inside⟩ | same
  · have := out f hf
    omega
  · exact same

theorem FrameAt.loadedStart (h : FrameAt s r code w) {j : Nat} (low : 8 ≤ j) (high : j < r.rules)
    (out : ∀ f ∈ r.routine, j < f ∨ f+4 ≤ j) : s.mem l history (w.cie+j) = bytes c.data (r.cie+j) := by
  have two := h.rules
  rw [h.header.byte (by omega)]
  rcases h.start j (by simp only [List.mem_range'_1]; omega) with ⟨f,hf,inside⟩ | same
  · have := out f hf
    omega
  · exact same

/-- An unwinder that stops anywhere in the function finds this record. -/
theorem FrameAt.lookup (h : FrameAt s r code w) {off : Nat} (inside : off < r.span) :
    Unwind.lookup s.table (code+off) = (code,w.at_) := by
  rw [← h.hit.2]
  exact Unwind.lookup_spec s.sorted h.hit.1 (by rw [h.hit.2]) (by omega) fun row mem => by
    rcases h.alone row mem with h | h
    · exact .inl h
    · exact .inr (by omega)

/-- The record gives a rule at each instruction, and it is the rule of the input. -/
theorem FrameAt.ruleAt (h : FrameAt s r code w) {off : Nat} (inside : off < r.span) :
    ∃ row, loadedRule (s.mem l history) w.at_ r.first off = some row ∧ Cfa.lookup r.ops r.span off = some row := by
  obtain ⟨_,span,ops,_⟩ := h.loadedProgram (l := l) (history := history)
  obtain ⟨state,run⟩ := Option.isSome_iff_exists.mp r.runs
  obtain ⟨row,_,selected,_⟩ := Cfa.selected run inside
  refine ⟨row.2,?_,selected⟩
  unfold loadedRule
  rw [ops,span]
  exact selected

end Frame

/-! ## Handlers -/

/-- The call site that covers an instruction, counted from the start of the function. -/
abbrev callSite := LinkReference.Dynamic.RuntimeCompare.Unwind.select

/-- The word that an indirect field leads to. -/
def indirect (mem : File) (bias field : Nat) : Nat := peek 8 mem (rip (bias+field) (peek 4 mem field)-bias)

/-- The header leads to the run-time address of the personality routine, whether it is in this
file or the loader finds it in a library. -/
theorem RoutineAt.loaded {i : Nat} {r : Recipe x.plan.atoms[i]!.data} {o : Routine m i r} (h : RoutineAt s o w)
    (ok : s.Meets l address) : indirect (s.mem l history) l.bias (w.cie+o.field) = address o.key % 2^64 := by
  obtain ⟨slot,_,leads,points⟩ := h
  have := points.loaded (history := history) ok
  rw [indirect,leads.loaded,Nat.add_sub_cancel_left]
  omega

section Table
variable {at_ : InputPlace} {span : Nat} {k : Known m at_ span} {a : Nat}

/-- The exception table in memory decodes as in the input. Everything but the distances to types
has the bytes of the input. -/
theorem KnownAt.loadedTable (h : KnownAt s k a) :
    let mem := s.mem l history
    k.source.loaded a mem = k.source.data ∧ (k.source.decode (k.source.loaded a mem)).toOption = some k.table ∧
    (∀ off, inspectSite k.source a mem off = callSite k.table off) ∧
    ∀ i < control k.table, i < k.payload.length → mem (a+i) = bytes x.plan.atoms[at_.1]!.data.data (at_.2+i) := by
  obtain ⟨⟨p,off,quiet,same⟩,_⟩ := h
  have still : s.Still a k.payload.length p := ⟨off,quiet⟩
  have bytes_ : read (s.mem l history) a k.payload.length = read (bytes b) p k.payload.length :=
    still.part (i := 0) (Nat.le_of_eq (Nat.zero_add _))
  have data : k.source.loaded a (s.mem l history) = k.source.data := by
    change k.source.mask (read (s.mem l history) a k.payload.length) = _
    rw [bytes_,same]
  have decoded : (k.source.decode (k.source.loaded a (s.mem l history))).toOption = some k.table := by
    rw [data]
    exact k.valid.1
  refine ⟨data,decoded,fun off => by simp only [inspectSite,decoded,Option.bind_some],?_⟩
  intro i lt inside
  have eq := congrArg (fun d => d[i]?) data
  change (k.source.mask (read (s.mem l history) a k.payload.length))[i]? = (k.source.mask k.payload)[i]? at eq
  rw [maskControl (a := k.source) k.valid _ lt,maskControl (a := k.source) k.valid _ lt,← k.copied.2] at eq
  simpa [Relr.Store.read,inside] using eq

/-- Each type of the table leads to the run-time address of its class descriptor. -/
theorem KnownAt.loadedType (h : KnownAt s k a) (ok : s.Meets l address) {t : Nat × InputPlace × Key} (mem : t ∈ k.types) :
    indirect (s.mem l history) l.bias (a+(k.payload.length-4*t.1)) = address t.2.2 % 2^64 := by
  obtain ⟨slot,_,leads,points⟩ := h.2 t mem
  have := points.loaded (history := history) ok
  rw [indirect,leads.loaded,Nat.add_sub_cancel_left]
  omega

end Table

/-- What an unwinder needs of one exception table, at address `a` of the file. -/
structure Installed (s : Sight m b) (l : View.Loader) (history : List Call) (address : Key → Nat) {i : Nat} {r : Recipe x.plan.atoms[i]!.data}
    (o : Routine m i r) (h : Handler m i r) (w : Where) (a : Nat) (k : Known m h.table r.span) : Prop where
  /-- The record leads to the table. -/
  table : rip (l.bias+(w.at_+h.field)) (peek 4 (s.mem l history) (w.at_+h.field)) = l.bias+a
  routine : indirect (s.mem l history) l.bias (w.cie+o.field) = address o.key % 2^64
  data : k.source.loaded a (s.mem l history) = k.source.data
  decoded : (k.source.decode (k.source.loaded a (s.mem l history))).toOption = some k.table
  site : ∀ off, inspectSite k.source a (s.mem l history) off = callSite k.table off
  type : ∀ t ∈ k.types, indirect (s.mem l history) l.bias (a+(k.payload.length-4*t.1)) = address t.2.2 % 2^64

/-- A frame with an exception table leads to its routine, call sites, actions and types. -/
theorem Described.At.loadedHandler {d : Described m} (h : d.At s code w) (ok : s.Meets l address)
    {o : Routine m d.atom d.recipe} (owner : o ∈ d.routine) {e : Handler m d.atom d.recipe} (some_ : e ∈ d.handler)
    {k : Known m e.table d.recipe.span} (known : k ∈ e.known.toOption) :
    ∃ a, s.place e.table = some a ∧ Installed s l history address o e w a k := by
  obtain ⟨a,place,leads,tables⟩ := h.handler e some_
  have t := tables k known
  have loaded := t.loadedTable (l := l) (history := history)
  exact ⟨a,place,leads.loaded,(h.routine o owner).loaded ok,loaded.1,loaded.2.1,loaded.2.2.1,fun y mem => t.loadedType ok mem⟩

/-! ## Two files of one plan -/

variable {one two : ByteArray} {f g : Option Compare.Folding} {ds : List (Described m)}
  {p : Compare.Agreement x one f} {q : Compare.Agreement x two g}

/-- The function of an input is at `code`, and its bytes are there. Folding can give
two functions one address. -/
theorem Unwound.body {a : Compare.Agreement x b f} (u : Unwound m ds a) {d : Described m} (h : d.At u.sight code w) :
    ∃ c ∈ a.report.contents, c.atom = d.code.1 ∧ c.base+d.code.2 = code ∧
      ∀ (l : View.Loader) history j, (Compare.origin x c.atom).zero = false → j < (Compare.origin x c.atom).size →
        Compare.touched c.loose j = false → u.sight.mem l history (c.base+j) = bytes (Compare.origin x c.atom).data j := by
  obtain ⟨base,at_,eq⟩ := Option.map_eq_some_iff.mp h.place
  obtain ⟨c,mem,atom,same⟩ := u.placed _ _ at_
  refine ⟨c,mem,atom,by rw [same]; exact eq,fun l history j solid lt away => ?_⟩
  have loads := View.memory_loads (b := b) (l := l) u.sight.usual u.sight.read.layout history
  rw [u.view] at loads
  unfold Sight.mem
  rw [← Nat.add_assoc,u.view]
  exact Compare.loaded_byte c loads solid lt away

/-- A personality routine that is linked into the file needs no search by the loader. The word has
its address, which is in executable memory. -/
theorem Unwound.staticRoutine {a : Compare.Agreement x b f} (u : Unwound m ds a) {i : Nat} {r : Recipe x.plan.atoms[i]!.data}
    {o : Routine m i r} (h : RoutineAt u.sight o w) (ok : u.sight.Meets l address) (own : x.plan.dynamic o.key = false)
    {t : InputPlace} (at_ : m.find o.key = some t) (inside : t.2 < (Compare.origin x t.1).size)
    (code_ : (Compare.origin x t.1).code = true) (solid : (Compare.origin x t.1).zero = false) (found : (u.sight.base t.1).isSome) :
    ∃ base, u.sight.base t.1 = some base ∧
      indirect (u.sight.mem l history) l.bias (w.cie+o.field) = (l.bias+(base+t.2)) % 2^64 ∧
      ∃ g ∈ a.view.access, g.1.kind = 1 ∧ g.2.1 &&& 1 = 1 ∧ g.1.vaddr ≤ base+t.2 ∧ base+t.2 < g.1.vaddr+g.1.memsz := by
  obtain ⟨base,hb⟩ := Option.isSome_iff_exists.mp found
  have value := h.loaded (history := history) ok
  rw [ok.own _ (base+t.2) own (by simp [Sight.home,at_,Sight.place,hb])] at value
  refine ⟨base,hb,value,?_⟩
  obtain ⟨c,_,atom,eq⟩ := u.placed _ _ hb
  have copied := c.copied
  have some_ : (Compare.origin x t.1).size ≠ 0 := by omega
  simp only [some_,atom,solid,ite_false,Bool.false_eq_true] at copied
  obtain ⟨allowed,_⟩ := copied
  obtain ⟨⟨g,flags,align⟩,mem,yes⟩ := List.any_eq_true.mp allowed
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  refine ⟨_,mem,yes.1.1.1,?_,by simp only; omega,by simp only; omega⟩
  have needs := yes.1.1.2
  unfold Compare.Contribution.needs at needs
  simp only [code_,ite_true] at needs
  have bit := congrArg (Nat.testBit · 0) needs
  simp only [Nat.testBit_and,Nat.testBit_or] at bit
  simp at bit
  rw [Nat.and_one_is_mod]
  omega

/-- Each frame of the inputs whose function is in both files has a record in both, with the
same meaning. -/
theorem matched (u : Unwound m ds p) (v : Unwound m ds q) {d : Described m} (live : d ∈ ds) {c e : Nat}
    (left : u.sight.place d.code = some c) (right : v.sight.place d.code = some e) :
    ∃ w z, d.At u.sight c w ∧ d.At v.sight e z := by
  obtain ⟨w,hw⟩ := u.covers d live c left
  obtain ⟨z,hz⟩ := v.covers d live e right
  exact ⟨w,z,hw,hz⟩

/-- A function that the comparison has found is one with a frame, if an input has a
frame for it. -/
theorem covered {a : Compare.Agreement x b f} (u : Unwound m ds a) {d : Described m} (live : d ∈ ds)
    (found : (u.sight.base d.code.1).isSome) : ∃ code w, d.At u.sight code w := by
  obtain ⟨base,at_⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨w,h⟩ := u.covers d live (base+d.code.2) (by simp [Sight.place,at_])
  exact ⟨_,w,h⟩

/-- Stop both programs at the same instruction of a function. Each unwinder finds its record,
and both find the same rule for the caller's registers. -/
theorem rulesAt {t : Sight m two} {s : Sight m one} {d : Described m} {c e : Nat} {w z : Where}
    (left : d.At s c w) (right : d.At t e z) {off : Nat} (inside : off < d.recipe.span)
    (k l : View.Loader) (before after : List Call) :
    Unwind.lookup s.table (c+off) = (c,w.at_) ∧ Unwind.lookup t.table (e+off) = (e,z.at_) ∧
    ∃ row, loadedRule (s.mem k before) w.at_ d.recipe.first off = some row ∧ loadedRule (t.mem l after) z.at_ d.recipe.first off = some row := by
  obtain ⟨row,one,same⟩ := left.frame.ruleAt (l := k) (history := before) inside
  obtain ⟨row',two,same'⟩ := right.frame.ruleAt (l := l) (history := after) inside
  rw [same] at same'
  cases same'
  exact ⟨left.frame.lookup inside,right.frame.lookup inside,row,one,two⟩

/-- A frame of the table that belongs to no compared function has the bytes and the
instructions of some input, unless the linker made the code. It is for no address of a compared
function. -/
theorem retainedHelper {a : Compare.Agreement x b f} (u : Unwound m ds a) {row : Unwind.Row} (mem : row ∈ u.sight.table)
    (extra : ¬∃ d ∈ ds, u.sight.place d.code = some row.1) (user : ¬Generated u.sight row.1) :
    ∃ (h : Helper x) (w : Where), HelperAt u.sight h row.1 w ∧
      (∀ (l : View.Loader) history j, j < h.recipe.span → near h.body (h.off+j) = false →
        u.sight.mem l history (row.1+j) = bytes h.body.data (h.off+j)) ∧
      (∀ off < h.recipe.span, Unwind.lookup u.sight.table (row.1+off) = (row.1,w.at_)) ∧
      (∀ (l : View.Loader) history off, off < h.recipe.span →
        loadedRule (u.sight.mem l history) w.at_ h.recipe.first off = Cfa.lookup h.recipe.ops h.recipe.span off) ∧
      ∀ d ∈ ds, ∀ code z, d.At u.sight code z → ∀ off < h.recipe.span, ¬(code ≤ row.1+off ∧ row.1+off < code+d.recipe.span) := by
  obtain ⟨h,w,at_⟩ := ((u.rows row (Array.mem_toList_iff.mpr mem)).resolve_left extra).resolve_right user
  obtain ⟨frame,_,p,off,quiet,same⟩ := at_
  refine ⟨h,w,⟨frame,‹_›,p,off,quiet,same⟩,?_,fun off lt => frame.lookup lt,?_,?_⟩
  · intro l history j lt away
    rw [Sight.Still.byte ⟨off,quiet⟩ lt]
    exact (same j (List.mem_range.mpr lt)).resolve_left (by simp [away])
  · intro l history off lt
    obtain ⟨_,one,two⟩ := frame.ruleAt (l := l) (history := history) lt
    rw [one,two]
  · intro d live code z found off lt inside
    have one := frame.lookup lt
    have two := found.frame.lookup (off := row.1+off-code) (by omega)
    rw [show code+(row.1+off-code) = row.1+off by omega,one] at two
    have : row.1 = code := congrArg Prod.fst two
    exact extra ⟨d,live,by rw [found.place,this]⟩

/-! ## Handlers in two files -/

section Pair
variable {s : Sight m one} {t : Sight m two} {d : Described m} {c e : Nat} {w z : Where} {k l : View.Loader}
  {here there : Key → Nat} {o : Routine m d.atom d.recipe} {h : Handler m d.atom d.recipe} {n : Known m h.table d.recipe.span}

/-- Both frames lead to the same routine, call sites, actions and types, each by the address that
its own loader has for them. -/
theorem compared (left : d.At s c w) (right : d.At t e z) (ok : s.Meets k here) (ok' : t.Meets l there)
    (before after : List Call) (owner : o ∈ d.routine) (some_ : h ∈ d.handler) (known : n ∈ h.known.toOption) :
    ∃ a a', Installed s k before here o h w a n ∧ Installed t l after there o h z a' n := by
  obtain ⟨a,_,one⟩ := left.loadedHandler (history := before) ok owner some_ known
  obtain ⟨a',_,two⟩ := right.loadedHandler (history := after) ok' owner some_ known
  exact ⟨a,a',one,two⟩

/-- At the same instruction, both have the same rule for the caller and the same call site. -/
theorem atPC (left : d.At s c w) (right : d.At t e z) (some_ : h ∈ d.handler) (known : n ∈ h.known.toOption)
    {off : Nat} (inside : off < d.recipe.span) (k l : View.Loader) (before after : List Call) :
    ∃ row a a', s.place h.table = some a ∧ t.place h.table = some a' ∧
      loadedRule (s.mem k before) w.at_ d.recipe.first off = some row ∧ loadedRule (t.mem l after) z.at_ d.recipe.first off = some row ∧
      inspectSite n.source a (s.mem k before) off = callSite n.table off ∧
      inspectSite n.source a' (t.mem l after) off = callSite n.table off := by
  obtain ⟨_,_,row,one,two⟩ := rulesAt left right inside k l before after
  obtain ⟨a,place,_,tables⟩ := left.handler h some_
  obtain ⟨a',place',_,tables'⟩ := right.handler h some_
  exact ⟨row,a,a',place,place',one,two,(tables n known).loadedTable.2.2.1 off,(tables' n known).loadedTable.2.2.1 off⟩

end Pair

end SystemLink.Unwinding
