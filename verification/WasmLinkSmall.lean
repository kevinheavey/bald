import WasmLinkAllowed
import WasmLinkShort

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

/-- No condition on them looks at the module, since the program calls and names nothing else. -/
theorem fits {r : Records} (t : Tables r) {out : Module} : r.Fits link out image fields := by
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
  case outside =>
    intro f i thing offset n s h _ _ address loader
    obtain ⟨rfl, rfl | rfl⟩ := names h
    · cases address_function.symm.trans address; cases loader
    · cases address_variable.symm.trans address; cases loader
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

/-! ## What the earlier stages say of it -/

/-- What is kept is what has a number. -/
def kept : Kept := ⟨fun t => (image.at t).isSome = true, [0]⟩

/-- The things with a number. -/
theorem at_cases {t n} (h : image.at t = some n) : t = .data 0 1 0 ∧ n = 1032 ∨ t = .data 0 0 0 ∧ n = 1024 ∨ t = .func 0 0 ∧ n = 0 := by
  rw [at_] at h
  split at h
  · next e => cases h; exact .inl ⟨e.symm, rfl⟩
  · split at h
    · next e => cases h; exact .inr (.inl ⟨e.symm, rfl⟩)
    · split at h
      · next e => cases h; exact .inr (.inr ⟨e.symm, rfl⟩)
      · cases h

theorem fields_code : link.fields? (.func 0 0) = some (0, [pushes, calls]) := by with_unfolding_all rfl
theorem fields_data : link.fields? (.data 0 0 0) = some (0, [points]) := by with_unfolding_all rfl
theorem fields_string : link.fields? (.data 0 1 0) = some (0, []) := by with_unfolding_all rfl

/-- Its fields are those of `fields`. -/
theorem uses : link.Uses image = fields := by
  funext f fx
  refine propext ⟨?_, ?_⟩
  · rintro ⟨t, n, fixups, at__, is, mem⟩
    rcases at_cases at__ with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · cases fields_string.symm.trans is; cases mem
    · cases fields_data.symm.trans is; cases List.mem_singleton.mp mem; exact ⟨rfl, by simp⟩
    · cases fields_code.symm.trans is
      refine ⟨rfl, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with rfl | rfl <;> simp
  · rintro ⟨rfl, mem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨_, 0, _, by rw [at_]; rfl, fields_code, by simp⟩
    · exact ⟨_, 0, _, by rw [at_]; rfl, fields_code, by simp⟩
    · exact ⟨_, 1024, _, by rw [at_]; rfl, fields_data, by simp⟩

theorem formed : WellFormed object := by
  have good : (match audit object with | .ok _ => true | .error _ => false) = true := by decide +kernel
  exact audit_ok (by split at good <;> first | assumption | cases good)

theorem fillable : Fillable object where
  formed := formed
  code := by
    intro x hx fx mem
    obtain rfl := List.mem_singleton.mp (show x ∈ [(⟨0, body⟩, #[pushes, calls])] from hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, _, _, 0, rfl, rfl, by decide +kernel, by intro format role known h; cases known; rcases h with h | h <;> cases h⟩
    · exact ⟨_, _, _, 0, rfl, rfl, by decide +kernel, by intro format role known h; cases known; rcases h with h | h <;> cases h⟩
  data := by
    intro x hx fx mem
    simp only [show object.module.data.toList.zip object.data.toList = [(⟨.active 0 (Tables.expression [.i32 0]), variable_⟩, #[points]),
      (⟨.active 0 (Tables.expression [.i32 8]), string⟩, #[])] from rfl, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases List.mem_singleton.mp mem
      exact ⟨_, _, _, 0, rfl, rfl, by decide +kernel, by intro format role known h; cases known; rcases h with h | h <;> cases h⟩
    · cases mem

theorem leads {t n f fixups fx} (at__ : image.at t = some n) (is : link.fields? t = some (f, fixups)) (mem : fx ∈ fixups) :
    ∃ c, link.claim image f (t.here n) fx = .ok c ∧ ∀ u, c.thing? = some u → (image.at u).isSome = true := by
  rcases at_cases at__ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases fields_string.symm.trans is; cases mem
  · cases fields_data.symm.trans is
    cases List.mem_singleton.mp mem
    exact ⟨_, claim_points, by rintro u ⟨⟩; rw [at_]; rfl⟩
  · cases fields_code.symm.trans is
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, claim_pushes, by rintro u ⟨⟩; rw [at_]; rfl⟩
    · exact ⟨_, claim_calls, by rintro u ⟨⟩; rw [at_]; rfl⟩

theorem span_variable : link.span? (.data 0 0 0) 1024 = some ⟨some (.data 0 0 0), 1024, 8, false⟩ := by with_unfolding_all rfl
theorem span_string : link.span? (.data 0 1 0) 1032 = some ⟨some (.data 0 1 0), 1032, 3, true⟩ := by with_unfolding_all rfl
theorem span_function : link.span? (.func 0 0) 0 = none := by with_unfolding_all rfl

theorem unchosen (name : String) : link.chosen[name]? = none ∧ link.chosen.contains name = false ∧ link.supplied.contains name = false := by simp [link]

theorem required : link.required = ["memory", "_start"] := by
  have rows : link.rows = [(0, 0), (0, 1), (0, 2)] := by with_unfolding_all rfl
  have names : link.options.memoryNames = ["memory"] ∧ link.options.entry = some "_start" ∧ link.options.exportAll = false ∧
      link.options.exports = [] ∧ link.options.exportsIfDefined = [] := by with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold Link.required
  rw [rows, names.1, names.2.1, names.2.2.1, names.2.2.2.1, names.2.2.2.2]
  simp [Link.lent, unchosen, (show link.asked "_start" = ["_start"] by unfold Link.asked; rw [(unchosen _).1]; rfl)]
  exact ⟨by split <;> rfl, by split <;> rfl, by split <;> rfl⟩

theorem unexported : link.exported "_start" = [] := by
  unfold Link.exported
  rw [(unchosen _).1, (unchosen _).2.1]
  with_unfolding_all rfl

theorem keeps : Keeps link kept where
  direct := fun _ h => h
  live := by
    intro t f ht hf
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ht
    rcases at_cases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hf <;> exact .head _
  fields := by
    intro t f fixups fx ht is mem _
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨c, hc, all⟩ := leads hn is mem
    exact ⟨_, _, c, hc, all⟩
  inner := by
    rintro t (h | h) <;> obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h <;> rcases at_cases hn with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
  exports := by
    intro name mem
    rw [required] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr (.inr (.inl unexported))

theorem numbers : Numbers link kept image where
  all := fun _ => .rfl
  live := rfl
  distinct := by
    intro t u n s ht hu st su
    rcases at_cases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases st
  apart := by
    intro t u a b x y ht hu ne hx hy
    rcases at_cases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases at_cases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
      | exact absurd rfl ne
      | (cases span_function.symm.trans hx; done)
      | (cases span_function.symm.trans hy; done)
      | (cases span_string.symm.trans hx; cases span_variable.symm.trans hy; exact .inr (.inl (by decide)))
      | (cases span_variable.symm.trans hx; cases span_string.symm.trans hy; exact .inl (by decide))
  stack := by
    intro t a x s _ _ hs; cases hs
  table := fun _ _ _ _ => rfl
  aligned := by
    intro f s n info bytes fixups at__ hs
    rcases at_cases at__ with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> cases e
    · cases segment_string.symm.trans hs; rfl
    · cases segment.symm.trans hs; rfl
  address := by
    intro _ t n at__ which
    rcases at_cases at__ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · decide
    · decide
    · cases which
  marks := by
    intro name n at__
    rcases at_cases at__ with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> cases e

theorem agree : link.beyond = none := by with_unfolding_all rfl

theorem chosen : Chosen link where
  offered := fun name r h => by rw [(unchosen name).1] at h; cases h
  best := by
    intro name r s h hs
    -- Its symbols are all local.
    have loc : Symbol.isLocal s = true := by
      match r with
      | (0, 0) => cases hs; rfl
      | (0, 1) => cases hs; rfl
      | (0, 2) => cases hs; rfl
      | (0, _+3) => cases (show link.symbol? (0, _) = none by with_unfolding_all rfl).symm.trans hs
      | (_+1, _) => cases (show link.symbol? (_, _) = none by with_unfolding_all rfl).symm.trans hs
    simp [Link.offers, hs, loc] at h

theorem expressible : Expressible object where
  types := by intro n h; match n, h with | 0, _ => rfl
  functions := by intro f h; cases Array.mem_singleton.mp h; decide
  imports := by intro i h; cases h; rename_i h; cases h

theorem referent_function : link.referent 0 0 = .ok (.thing (.func 0 0) 0) := by with_unfolding_all rfl
theorem referent_variable : link.referent 0 1 = .ok (.thing (.data 0 0 0) 0) := by with_unfolding_all rfl
theorem referent_string : link.referent 0 2 = .ok (.thing (.data 0 1 0) 0) := by with_unfolding_all rfl

/-- What the fields refer to: the function, called from code, or the address of the variable. -/
theorem refers {f i role here s} (h : link.Refers image f i role here s) :
    f = 0 ∧ (i = 0 ∧ role = .func ∧ s.kind = .func ∨ i = 1 ∧ role = .address ∧ s.kind = .data) := by
  obtain ⟨t, n, fixups, fx, format, at__, is, mem, target, known, -, hs, -⟩ := h
  have : fields f fx := by rw [← uses]; exact ⟨t, n, fixups, at__, is, mem⟩
  obtain ⟨rfl, mem⟩ := this
  refine ⟨rfl, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> cases target <;> cases known <;> cases hs
  · exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl⟩

/-- **Each of its fields has a claim.** -/
theorem claimed {r : Records} (h : Tables r) : ∀ t n f fixups fx, image.at t = some n → link.fields? t = some (f, fixups) → fx ∈ fixups → r.Fills f (t.here n) fx →
    ∃ c, link.claim image f (t.here n) fx = .ok c := by
  refine Link.claimed (out := out) (uses ▸ fits h) (fun o h => by cases Array.mem_singleton.mp h; exact ⟨fillable, expressible⟩) agree chosen ?_ ?_
  · intro f i name offset means
    obtain ⟨o, file, rest⟩ := bind_ok means
    obtain ⟨s, sym, _⟩ := bind_ok rest
    have file := must_ok file
    have sym := must_ok sym
    match f with
    | 0 =>
      cases file
      match i with
      | 0 => cases referent_function.symm.trans means
      | 1 => cases referent_variable.symm.trans means
      | 2 => cases referent_string.symm.trans means
      | _+3 => cases (show object.symbols[_]? = none by with_unfolding_all rfl).symm.trans sym
    | _+1 => cases (show link.files[_]? = none by with_unfolding_all rfl).symm.trans file
  · intro f i role here s h
    obtain ⟨rfl, ⟨rfl, rfl, k⟩ | ⟨rfl, rfl, k⟩⟩ := refers h
    · exact {
        means := ⟨_, referent_function⟩, there := by rw [referent_function]; nofun, tagged := by rw [k]; nofun
        stored := nofun, entry := nofun, own := nofun, thread := nofun, place := nofun }
    · exact {
        means := ⟨_, referent_variable⟩, there := by rw [referent_variable]; nofun, tagged := by rw [k]; nofun
        stored := fun _ _ => ⟨rfl, fun t offset h => by cases address_variable.symm.trans h; rfl⟩
        entry := nofun, own := nofun, thread := nofun, place := nofun }

theorem filling {r : Records} (h : Tables r) : Filling link kept image r where
  files := by intro o mem; cases Array.mem_singleton.mp mem; exact fillable
  keeps := keeps
  numbers := numbers
  bounded := fun _ _ _ _ _ _ movable => by cases movable
  claimed := claimed h

theorem roomy : Roomy link image out where
  movable := by with_unfolding_all rfl
  room := by
    intro f s p n info bytes fixups at__ hs
    rw [size]
    rcases at_cases at__ with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> cases e
    · cases segment_string.symm.trans hs; decide +kernel
    · cases segment.symm.trans hs; decide +kernel
  align := fun _ _ _ _ _ _ _ _ _ movable => absurd movable (by decide +kernel)

/-- Its segments. -/
theorem segment_cases {f s x} (h : link.segment? f s = some x) : f = 0 ∧ (s = 0 ∧ x = (⟨".data.x", 2, 0⟩, variable_, [points]) ∨
    s = 1 ∧ x = (⟨".rodata.str", 0, 1⟩, string, [])) := by
  match f, s with
  | 0, 0 => cases segment.symm.trans h; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | 0, 1 => cases segment_string.symm.trans h; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | 0, _+2 => cases (show link.segment? 0 _ = none by with_unfolding_all rfl).symm.trans h
  | _+1, _ => cases (show link.segment? _ _ = none by with_unfolding_all rfl).symm.trans h

/-- Its function. -/
theorem function_cases {f i file g} (hf : link.files[f]? = some file) (hg : defined? file.module isFunc file.module.functions i = some g) :
    f = 0 ∧ file = object ∧ i = 0 ∧ g = ⟨0, body⟩ := by
  match f, i with
  | 0, 0 => cases hf; cases hg; exact ⟨rfl, rfl, rfl, rfl⟩
  | 0, _+1 => cases hf; cases (show defined? object.module isFunc object.module.functions _ = none by with_unfolding_all rfl).symm.trans hg
  | _+1, _ => cases (show link.files[_]? = none by with_unfolding_all rfl).symm.trans hf

theorem numbered {f s p n} (h : image.at (.data f s p) = some n) : ∃ y, link.segment? f s = some y ∧ (Segment.strings y.1 = false → p = 0) := by
  rcases at_cases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
  · exact ⟨_, segment_string, fun _ => rfl⟩
  · exact ⟨_, segment, fun _ => rfl⟩

/-! ## With short numbers -/

/-- The function with `--compress-relocations`. -/
def brief : ByteArray := ⟨#[0, 65, 132, 8, 26, 16, 0, 11]⟩

def tight : Module := { out with functions := #[⟨0, brief⟩, ⟨0, ⟨#[0, 11]⟩⟩] }

theorem brief_address : Rule.short ⟨.address, sleb32, .pointer, [.data], true⟩ 1028 = ⟨#[132, 8]⟩ := by
  refine (congrArg putSigned (by decide)).trans (?_ : putSigned 1028 = _)
  rw [putSigned, ite_eq_right (by decide), show (1028 : Int)/128 = 8 from by decide, putSigned, ite_eq_left (by decide)]
  rfl

theorem brief_callee : Rule.short ⟨.index, uleb32, .exact, [.func], false⟩ 0 = ⟨#[0]⟩ := by
  refine (congrArg putUnsigned (by decide)).trans (?_ : putUnsigned 0 = _)
  rw [putUnsigned, ite_eq_left (by decide)]
  rfl

theorem brief_written : fillFrom true body (fun fx => .ok (if fx.offset = 2 then 1028 else 0)) [pushes, calls] 0 .empty = .ok brief := by
  have one : Rule.encode ⟨.address, sleb32, .pointer, [.data], true⟩ true 1028 = ⟨#[132, 8]⟩ := by rw [Rule.encode, ite_eq_left (by decide), brief_address]
  have two : Rule.encode ⟨.index, uleb32, .exact, [.func], false⟩ true 0 = ⟨#[0]⟩ := by rw [Rule.encode, ite_eq_left (by decide), brief_callee]
  have first : ∀ out, fillFrom true body (fun fx => .ok (if fx.offset = 2 then 1028 else 0)) [pushes, calls] 0 out =
      fillFrom true body (fun fx => .ok (if fx.offset = 2 then 1028 else 0)) [calls] 7 (out ++ body.extract 0 2 ++ ⟨#[132, 8]⟩) := by
    intro out; rw [← one]; rfl
  have second : ∀ out, fillFrom true body (fun fx => .ok (if fx.offset = 2 then 1028 else 0)) [calls] 7 out =
      .ok (out ++ body.extract 7 9 ++ ⟨#[0]⟩ ++ body.extract 14 body.size) := by
    intro out; rw [← two]; rfl
  rw [first, second]
  exact congrArg Except.ok (by decide +kernel)

theorem numbers_found {r : Records} (h : Tables r) : r.field (r.object 0) none pushes = some 1028 ∧ r.field (r.object 0) none calls = some 0 := by
  constructor
  · have value := h.variable_
    have plain := h.plain
    have inside := h.inside 1 (by decide)
    unfold Records.field
    simp only [show field? pushes.kind = some (⟨.sleb, 32⟩, .address) from rfl, Option.bind_some, show pushes.target = .symbol 1 from rfl, h.own 1 (by decide)]
    simp [Records.addressField, Records.loaded, value, plain.1, plain.2, inside, Records.base, Records.inRange, show pushes.addend = 4 from rfl]
  · unfold Records.field
    simp only [show field? calls.kind = some (⟨.uleb, 32⟩, .func) from rfl, Option.bind_some, show calls.target = .symbol 0 from rfl, h.own 0 (by decide), h.function]
    rfl

/-- **The short body is what the claim asks for.** -/
theorem brief_contents {r : Records} (h : Tables r) : link.Contents tight image true 0 0 body.toList [pushes, calls] brief.toList := by
  have at0 : image.at (.func 0 0) = some 0 := by rw [at_]; rfl
  have fill := filling h
  have each := fill.field at0 fields_code
  refine Records.Fits.contents_short (fits h) (fillable.body (i := 0) (g := ⟨0, body⟩) (fixups := #[pushes, calls]) (by with_unfolding_all rfl) (by with_unfolding_all rfl)).1
    brief_written ?_ (fun fx mem => (each fx mem).2) (fillable.body (i := 0) (g := ⟨0, body⟩) (fixups := #[pushes, calls]) (by with_unfolding_all rfl) (by with_unfolding_all rfl)).2
    fun fx mem => uses ▸ (each fx mem).1
  intro fx mem v hv
  cases hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  obtain ⟨one, two⟩ := numbers_found h
  rcases mem with rfl | rfl
  · exact ⟨one, nofun⟩
  · exact ⟨two, nofun⟩

#print axioms brief_contents
#print axioms claimed
#print axioms filling
#print axioms roomy
end WasmLink.Small
