import WasmLinkRecordsProofs

/-! A program of one file, for the examples of theorems about whole links. Function `f` drops the address of the second word of `x` and calls
itself. The first word of `x` holds that address too. There is also a string. The program has `x` at 1024 and the string at 1032, and an empty
function of the linker's own after `f`. -/
namespace WasmLink.Small
open CoreLink WasmLink.Meaning

/-- Without the numbers, which take all of their bytes. -/
def body : ByteArray := ⟨#[0, 65, 128, 128, 128, 128, 0, 26, 16, 128, 128, 128, 128, 0, 11]⟩
def variable_ : ByteArray := ⟨#[0, 0, 0, 0, 42, 0, 0, 0]⟩
def string : ByteArray := ⟨#[104, 105, 0]⟩

/-- R_WASM_MEMORY_ADDR_SLEB, R_WASM_FUNCTION_INDEX_LEB and R_WASM_MEMORY_ADDR_I32. -/
def pushes : Fixup := ⟨2, 4, .symbol 1, 4⟩
def calls : Fixup := ⟨9, 0, .symbol 0, 0⟩
def points : Fixup := ⟨0, 5, .symbol 1, 4⟩

def object : ObjectFile where
  path := "a.o"
  module := {
    types := #[⟨[], []⟩]
    functions := #[⟨0, body⟩]
    data := #[⟨.active 0 (Tables.expression [.i32 0]), variable_⟩, ⟨.active 0 (Tables.expression [.i32 8]), string⟩] }
  symbols := #[⟨"f", .func, .index 0, none, 2⟩, ⟨"x", .data, .data 0 0 8, none, 2⟩, ⟨".L.str", .data, .data 1 0 3, none, 2⟩]
  segments := #[⟨".data.x", 2, 0⟩, ⟨".rodata.str", 0, 1⟩]
  code := #[#[pushes, calls]]
  data := #[#[points], #[]]
  custom := #[]
  comdats := []
  inits := []
  features := []

def link : Link := { options := {}, files := #[object], listed := [0], direct := [0], groups := {}, chosen := {} }

/-- With the numbers filled in: 1028 and 0. -/
def body' : ByteArray := ⟨#[0, 65, 132, 136, 128, 128, 0, 26, 16, 128, 128, 128, 128, 0, 11]⟩

/-- The variable and the string. -/
def data' : ByteArray := ⟨#[4, 4, 0, 0, 42, 0, 0, 0, 104, 105, 0]⟩

def out : Module where
  types := #[⟨[], []⟩]
  functions := #[⟨0, body'⟩, ⟨0, ⟨#[0, 11]⟩⟩]
  memories := #[⟨2, none, false, false, none⟩]
  data := #[⟨.active 0 (Tables.expression [.i32 1024]), data'⟩]

def image : Image where
  place := (((({} : Std.HashMap Thing Nat).insert (.func 0 0) 0).insert (.data 0 0 0) 1024).insert (.data 0 1 0) 1032)
  live := [0]

/-- The fields of what the program keeps. -/
def fields (f : Nat) (fx : Fixup) : Prop := f = 0 ∧ fx ∈ [pushes, calls, points]

theorem at_ (t : Thing) : image.at t = if .data 0 1 0 = t then some 1032 else if .data 0 0 0 = t then some 1024 else if .func 0 0 = t then some 0 else none := by
  unfold Image.at image
  simp [Std.HashMap.getElem?_insert]

theorem claim_pushes {im} : link.claim im 0 none pushes = .ok (.thing (.data 0 0 0) 4) := by with_unfolding_all rfl
theorem claim_calls {im} : link.claim im 0 none calls = .ok (.thing (.func 0 0) 0) := by with_unfolding_all rfl
theorem claim_points {im} : link.claim im 0 (some 1024) points = .ok (.thing (.data 0 0 0) 4) := by with_unfolding_all rfl
theorem address_function {near} : link.address 0 0 near = .ok (.thing (.slot (.func 0 0)) 0) := by cases near <;> with_unfolding_all rfl
theorem address_variable {near} : link.address 0 1 near = .ok (.thing (.data 0 0 0) 0) := by cases near <;> with_unfolding_all rfl
theorem callee : link.callee 0 0 = .ok (.thing (.func 0 0) 0) := by with_unfolding_all rfl
theorem segment : link.segment? 0 0 = some (⟨".data.x", 2, 0⟩, variable_, [points]) := by with_unfolding_all rfl
theorem segment_string : link.segment? 0 1 = some (⟨".rodata.str", 0, 1⟩, string, []) := by with_unfolding_all rfl
theorem start : startEffects? out = some {} := by with_unfolding_all rfl
theorem size : memorySize out = 131072 := by with_unfolding_all rfl

/-- What Bald's tables have to say about this link. File 0 is one of Bald's objects, whose symbols resolve to themselves. -/
structure Tables (r : Records) : Prop where
  fixed : r.pic = false
  alone : r.shared = false
  noThreads : r.tlsBase = 0
  noTable : r.tableBase = 0
  own : ∀ i < 2, r.resolve (r.object 0, i) = (r.object 0, i)
  function : (r.call (r.object 0, 0)).or (r.value (r.object 0, 0)) = some 0
  variable_ : r.value (r.object 0, 1) = some 1024
  plain : (r.symbol (r.object 0, 1)).threadLocal = false ∧ (r.symbol (r.object 0, 1)).missing = false
  inside : ∀ i < 2, r.dynamic (r.object 0, i) = false
  first : r.address (r.object 0) 0 = some 1024
  second : r.address (r.object 0) 1 = some 1032

theorem fits {r : Records} (t : Tables r) : r.Fits link out image fields := by
  have kinds : ∀ {fx}, fx ∈ [pushes, calls, points] → fx = pushes ∨ fx = calls ∨ fx = points := by simp
  -- Which symbols and roles the fields have.
  have uses : ∀ {f i role}, Records.Uses fields f i role → f = 0 ∧ (i = 0 ∧ role = .func ∨ i = 1 ∧ role = .address) := by
    rintro f i role ⟨fx, format, ⟨rfl, mem⟩, target, field⟩
    refine ⟨rfl, ?_⟩
    rcases kinds mem with rfl | rfl | rfl
    · cases target; exact .inr ⟨rfl, by cases field; rfl⟩
    · cases target; exact .inl ⟨rfl, by cases field; rfl⟩
    · cases target; exact .inr ⟨rfl, by cases field; rfl⟩
  have names : ∀ {f i}, Records.Names fields f i → f = 0 ∧ (i = 0 ∨ i = 1) := by
    rintro f i ⟨fx, ⟨rfl, mem⟩, target⟩
    refine ⟨rfl, ?_⟩
    rcases kinds mem with rfl | rfl | rfl <;> cases target <;> simp
  have addressed : ∀ {f i near}, ¬Records.Addressed fields f i near := by
    intro f i near h
    rcases (uses h).2 with ⟨_, e⟩ | ⟨_, e⟩ <;> (cases near <;> cases e)
  have low : ∀ {i}, i = 0 ∨ i = 1 → i < 2 := by omega
  have row : ∀ {i}, i = 0 ∨ i = 1 → r.at_ 0 i = (r.object 0, i) := fun h => t.own _ (low h)
  constructor
  case movable => exact t.fixed
  case shared => exact t.alone
  case threads => intro h; rw [t.alone] at h; cases h
  case tlsBase => exact t.noThreads
  case tableBase => exact t.noTable
  case types =>
    rintro f fx n u o ⟨-, mem⟩ target
    rcases kinds mem with rfl | rfl | rfl <;> cases target
  case calls =>
    intro f i c n h callee_ number
    obtain ⟨rfl, ⟨rfl, -⟩ | ⟨-, e⟩⟩ := uses h
    · rw [row (.inl rfl), t.function] at number
      cases number
      cases callee.symm.trans callee_
      exact ⟨by decide, by rw [Records.Reaches, at_]; rfl⟩
    · cases e
  case globals => intro f i c n h; rcases (uses h).2 with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  case tables => intro f i t offset s n h; rcases (uses h).2 with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  case tags => intro f i t n h; rcases (uses h).2 with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  case slots => intro f i near t offset n h; exact absurd h addressed
  case numbered => intro f i near x s h; exact absurd h addressed
  case noSlot => intro f i near n s h; exact absurd h addressed
  case trapSlots => intro f i near type n h; exact absurd h addressed
  case addresses =>
    intro f i near thing offset n s h symbol kind address _ number
    obtain ⟨rfl, rfl | rfl⟩ := names h
    · cases symbol; cases kind
    · rw [row (.inr rfl)] at number ⊢
      cases address_variable.symm.trans address
      cases t.variable_.symm.trans number
      refine ⟨fun m at__ => ?_, t.plain.1.trans (by with_unfolding_all rfl), t.plain.2⟩
      rw [at_] at at__
      exact Option.some.inj at__
  case numbers =>
    intro f i near a n h address
    obtain ⟨rfl, rfl | rfl⟩ := names h
    · cases address_function.symm.trans address
    · cases address_variable.symm.trans address
  case absent =>
    intro f i near n s fx format role h target _ symbol kind address
    obtain ⟨rfl, rfl | rfl⟩ := names ⟨fx, h, target⟩
    · cases address_function.symm.trans address
    · cases address_variable.symm.trans address
  case own =>
    intro f i near x h _ _ _ _
    obtain ⟨rfl, is⟩ := names h
    rw [row is]
    exact t.inside i (low is)
  case places =>
    intro f s n h
    rw [at_] at h
    split at h
    · next e => cases e; cases h; exact t.second
    · split at h
      · next e => cases e; cases h; exact t.first
      · split at h
        · next e => cases e
        · cases h
  case stores =>
    intro f s n info bytes fixups fx c h segment_ mem claim stored
    rw [at_] at h
    split at h
    · next e => cases e; cases segment_string.symm.trans segment_; cases mem
    · split at h
      · next e =>
        cases e; cases h; cases segment.symm.trans segment_
        cases List.mem_singleton.mp mem
        cases claim_points.symm.trans claim
        cases stored
      · split at h
        · next e => cases e
        · cases h

end WasmLink.Small
