import PeLinkRuntimeMemory
import PeLinkRuntimeSearch

/-! The load configuration: the stack cookie, the exception handlers that
i386 allows, and the tables of control flow guard. -/
namespace PeLink
open CoreLink

/-- Positions of the fields that a linker or the loader fills in. -/
structure Config.Layout where
  dependent : Nat
  cookie : Nat
  handlers : Nat
  /-- Pointers to slots that hold a function. -/
  slots : List Nat
  functions : Nat
  flags : Nat
  imports : Nat
  jumps : Nat
  continuations : Nat
  /-- Position of the second set of functions in an image for two machines. -/
  hybrid : Nat
  /-- Offset and section of the relocations for other processors. -/
  dynamic : Nat
  /-- All other pointers. -/
  others : List Nat

def Config.layout (w : Nat) : Config.Layout :=
  if w = 4 then
    { dependent := 54, cookie := 60, handlers := 64, slots := [72,76,172,176,180,188], functions := 80, flags := 88
      imports := 104, jumps := 112, continuations := 164, hybrid := 124, dynamic := 136
      others := [32,56,120,128,132,144,156,160,184] }
  else
    { dependent := 78, cookie := 88, handlers := 96, slots := [112,120,280,288,296,312], functions := 128, flags := 144
      imports := 160, jumps := 176, continuations := 264, hybrid := 200, dynamic := 224
      others := [40,80,192,208,216,232,248,256,304] }

structure Config where
  size : Nat
  /-- LOAD_LIBRARY_SEARCH_* for the DLLs that the image imports. -/
  dependent : Nat
  cookie : Option Nat
  /-- The slots of the guard's checks. -/
  slots : List Nat
  /-- IMAGE_GUARD_*. -/
  flags : Nat
  /-- The only exception handlers of an i386 image, if it lists them. -/
  handlers : Array Nat
  /-- Functions that can be called through a pointer. -/
  functions : Array Nat
  /-- Import slots whose value the program takes as a pointer. -/
  imports : Array Nat
  /-- Where `longjmp` can go. -/
  jumps : Array Nat
  /-- Where an exception handler can continue. -/
  continuations : Array Nat
  deriving Repr, Inhabited, DecidableEq

section
variable (m : Memory) (a size : Nat)

/-- Fields beyond the stated size do not exist and count as zero. -/
private def word (p n : Nat) : Result Nat := if p+n ≤ size then m.number (a+p) n else .ok 0

private def optional (p : Nat) : Result (Option Nat) := if p+m.width ≤ size then m.pointer (a+p) else .ok none

/-- A table of addresses, given by a pointer and a count. -/
private def table (p stride : Nat) : Result (Array Nat) := do
  let count ← word m a size (p+m.width) m.width
  match ← optional m a size p with
  | none =>
    require (count == 0) s!"load configuration counts {count} rows in a missing table"
    return #[]
  | some start =>
    require (count == 0 || m.mapped start (stride*count)) "unmapped table in the load configuration"
    return (← (List.range count).mapM fun i => m.number (start+stride*i) 4).toArray
end

/-- The load configuration at `a`. -/
def Memory.configAt (m : Memory) (a : Nat) : Result Config := do
  let size ← m.number a 4
  require (m.mapped a size) "unmapped load configuration"
  let l := Config.layout m.width
  require ((← optional m a size l.hybrid) == none) "images for two machines are unsupported"
  require ((← word m a size l.dynamic 4) == 0 && (← word m a size (l.dynamic+4) 2) == 0)
    "dynamic value relocations are unsupported"
  let _ ← l.others.mapM fun p => optional m a size p
  let slots ← l.slots.mapM fun p => optional m a size p
  let flags ← word m a size l.flags 4
  -- Rows can carry extra bytes, which say more about the target.
  let stride := 4+flags/2^28
  return {
    size, flags, slots := slots.filterMap id
    dependent := ← word m a size l.dependent 2
    cookie := ← optional m a size l.cookie
    handlers := ← table m a size l.handlers 4
    functions := ← table m a size l.functions stride
    imports := ← table m a size l.imports stride
    jumps := ← table m a size l.jumps stride
    continuations := ← table m a size l.continuations stride }

private theorem mapM_get {f : Nat → Result α} : ∀ {xs : List Nat} {ys : List α}, xs.mapM f = .ok ys → ys.length = xs.length ∧ ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → f x = .ok y
  | [],ys,h => by rw [List.mapM_nil] at h; cases h; simp
  | x :: xs,ys,h => by
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    obtain ⟨ys',hys,h⟩ := bind_ok.mp h
    cases h
    obtain ⟨len,all⟩ := mapM_get hys
    refine ⟨by simp [len],fun i a b ha hb => ?_⟩
    cases i with
    | zero => simp at ha hb; subst ha; subst hb; exact hy
    | succ i => exact all i a b (by simpa using ha) (by simpa using hb)

/-- The handlers of an i386 image are the words that the fields at 64 and 68 lead to. -/
theorem Memory.configAt_handlers {m : Memory} {a start count size : Nat} {c : Config} (h : m.configAt a = .ok c) (narrow : m.width = 4)
    (sized : m.number a 4 = .ok size) (room : 72 ≤ size) (first : m.pointer (a+64) = .ok (some start)) (many : m.number (a+68) 4 = .ok count) :
    c.handlers.size = count ∧ ∀ (i : Nat) v, c.handlers[i]? = some v → m.number (start+4*i) 4 = .ok v := by
  unfold Memory.configAt at h
  rw [sized] at h
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases e
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨hs,ht,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  cases h
  have place : (Config.layout m.width).handlers = 64 := by rw [narrow]; rfl
  unfold table word optional at ht
  rw [place,narrow,ite_eq_left (by omega),ite_eq_left (by omega),many,first] at ht
  obtain ⟨_,e,ht⟩ := bind_ok.mp ht
  cases e
  obtain ⟨_,e,ht⟩ := bind_ok.mp ht
  cases e
  obtain ⟨_,_,ht⟩ := bind_ok.mp ht
  obtain ⟨ys,hy,ht⟩ := bind_ok.mp ht
  cases ht
  obtain ⟨ylen,all⟩ := mapM_get hy
  rw [List.length_range] at ylen
  refine ⟨by simpa using ylen,fun i v hv => ?_⟩
  have hv : ys[i]? = some v := by simpa using hv
  exact all i i v (List.getElem?_range (by have := (List.getElem?_eq_some_iff.mp hv).1; omega)) hv

/-- What the load configuration at `a` means. -/
structure ConfigFacts (m : Memory) (a : Nat) (c : Config) : Prop where
  read : m.configAt a = .ok c
  /-- The loader can store a random number in the cookie. -/
  cookie : ∀ p ∈ c.cookie, m.writable p m.width = true ∧ p % m.width = 0
  /-- Each slot holds a function or a null pointer. -/
  slots : ∀ p ∈ c.slots, p % m.width = 0 ∧ ∃ f, m.pointer p = .ok f ∧ ∀ q ∈ f, m.runs q 1 = true
  machine : m.machine ≠ .i386 → c.handlers = #[]
  sorted : ∀ t ∈ [c.handlers,c.functions,c.imports,c.jumps,c.continuations], adjacent (· < ·) t = true
  code : ∀ t ∈ [c.handlers,c.functions,c.jumps,c.continuations], ∀ f ∈ t, m.runs f 1 = true
  imports : ∀ p ∈ c.imports, m.mapped p m.width = true
  /-- The flags tell the system to use each table that has rows. -/
  used : (c.functions.size ≠ 0 → c.flags.testBit 10 = true) ∧ (c.jumps.size ≠ 0 → c.flags.testBit 16 = true) ∧
    (c.continuations.size ≠ 0 → c.flags.testBit 22 = true)

def Memory.checkConfigAt (m : Memory) (a : Nat) : Result Config := do
  let c ← m.configAt a
  audit [
    (c.cookie.all fun p => m.writable p m.width && p % m.width == 0,"invalid address of the stack cookie"),
    (m.machine == .i386 || c.handlers == #[],"only i386 lists its exception handlers"),
    ([c.handlers,c.functions,c.imports,c.jumps,c.continuations].all fun t => adjacent (· < ·) t,
      "unordered table in the load configuration"),
    ([c.handlers,c.functions,c.jumps,c.continuations].all fun t => t.all fun f => m.runs f 1,
      "target in the load configuration is not code"),
    (c.imports.all fun p => m.mapped p m.width,"unmapped import slot in the load configuration"),
    ((c.functions.size == 0 || c.flags.testBit 10) && (c.jumps.size == 0 || c.flags.testBit 16) &&
      (c.continuations.size == 0 || c.flags.testBit 22),"guard flags disable a table")]
  each c.slots fun p => do
    let f ← m.pointer p
    require (p % m.width == 0 && f.all fun q => m.runs q 1) s!"invalid guard function slot at {p}"
  return c

theorem Memory.checkConfigAt_sound {m : Memory} {a : Nat} {c : Config} (h : m.checkConfigAt a = .ok c) :
    ConfigFacts m a c := by
  obtain ⟨_,read,h⟩ := bind_ok.mp h
  obtain ⟨_,all,h⟩ := bind_ok.mp h
  obtain ⟨_,slots,h⟩ := bind_ok.mp h
  cases h
  have all := audit_ok all
  have slots := each_ok slots
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,
    List.forall_mem_cons] at all
  obtain ⟨cookie,machine,sorted,code,imports,used,_⟩ := all
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at machine used
  refine ⟨read,?_,?_,fun n => machine.resolve_left n,List.all_eq_true.mp sorted,
    fun t mem f hf => Array.all_eq_true'.mp (List.all_eq_true.mp code t mem) f hf,Array.all_eq_true'.mp imports,
    fun n => used.1.1.resolve_left n,fun n => used.1.2.resolve_left n,fun n => used.2.resolve_left n⟩
  · intro p e
    simp only [Option.mem_def] at e
    simpa [e] using cookie
  · intro p mem
    obtain ⟨f,hf,ok⟩ := bind_ok.mp (slots p mem)
    simp only [require_ok,Bool.and_eq_true,beq_iff_eq] at ok
    refine ⟨ok.1,f,hf,fun q e => ?_⟩
    simp only [Option.mem_def] at e
    simpa [e] using ok.2

def Memory.checkConfig (m : Memory) : Result (Option Config) :=
  match m.directory 10 with
  | none => .ok none
  | some (a,n) => do
    let c ← m.checkConfigAt a
    -- Old versions of Windows wanted 64 bytes on i386, whatever the size.
    require (n == c.size || m.machine == .i386 && n == 64) "invalid size of the load configuration"
    return some c

/-- Searching a table finds exactly the addresses that it lists. This is
how Windows accepts an exception handler or a guarded target. -/
theorem ConfigFacts.accepts {m : Memory} {a : Nat} {c : Config} (h : ConfigFacts m a c) (f : Nat) :
    (listed c.handlers f = true ↔ f ∈ c.handlers) ∧ (listed c.functions f = true ↔ f ∈ c.functions) ∧
    (listed c.jumps f = true ↔ f ∈ c.jumps) ∧ (listed c.continuations f = true ↔ f ∈ c.continuations) :=
  ⟨listed_exact (h.sorted _ (by simp)),listed_exact (h.sorted _ (by simp)),listed_exact (h.sorted _ (by simp)),
    listed_exact (h.sorted _ (by simp))⟩

end PeLink
