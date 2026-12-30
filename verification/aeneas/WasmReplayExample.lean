import WasmSmallFiles
import ParseRun

/-! The replay's order for the small link, from an input that is written out. The object of `main` has the number 0, the one with `g` the number 1, and the member's object 2. -/
open Aeneas Aeneas.Std Result ParseRun
open WasmLink.Meaning (Loading)
open WasmSmallLink (caller' callee' inline' files small)
open WasmSmallOrder (inputs pool work shelved selected right)
namespace WasmReplayExample

/-- A model of the maps and of what a trace needs. -/
inductive Small
instance : bald_wasm_load_order.Foreign Small := ⟨Unit,fun _ _ => Unit,Unit,Unit,Unit⟩

/-- Nothing is asked for a trace, and no name has two signatures, so little of this runs. -/
instance : bald_wasm_load_order.Calls Small where
  function0 _ _ h := ok h
  function1 _ _ := ok ⟨[]⟩
  function2 _ := ok ()
  function3 _ _ _ _ _ _ _ _ := fail .panic
  function4 _ _ _ _ _ _ := fail .panic
  function5 _ _ _ _ _ _ _ _ := fail .panic
  function6 _ := ok (none,())
  function7 _ _ := fail .panic
  function8 _ := ok ⟨[]⟩
  function9 s := ok s.keys.isEmpty
  function10 _ := ok 7#u64
  function11 h _ := ok h
  function12 _ := ok ()
  function13 _ _ _ := ok none
  function14 := ok ()
  function15 v _ _ _ _ := ok v
  function16 _ := ok false
  function17 f v := f v
  function18 := ok 0#u32
  function19 := ok ()
  function20 v _ _ _ := ok (none,v)
  function21 v _ := ok v
  function22 _ := fail .panic
  function23 _ _ := ok none
  function24 f _ := ok (none,f)

def vec {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α := .from l h
def slice {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : Slice α := .from l h

/-- The names are `f`, `main` and `g`. Only the member offers one, `f`. -/
def spell : Nat → String
  | 0 => "f"
  | 1 => "main"
  | 2 => "g"
  | _ => ""
def provider (id : Nat) : Option Nat := if id = 0 then some 0 else none
def asked : Dyn (fun d => core.ops.function.Fn d Std.Usize (Option Std.Usize)) :=
  ⟨Unit,⟨⟨⟨fun _ _ => ok none⟩,fun _ _ => ok (none,())⟩,fun _ id => ok (if id.val = 0 then some 0#usize else none)⟩,()⟩

def input : bald_wasm_load_order.bald_wasm_load_order_types.Input where
  trace := false
  eager := 2#usize
  positions := slice [0#usize]
  definitions := slice [slice [0#usize]]
  provider := asked
  members := slice [some 2#usize]
  symbols := ⟨vec [⟨1#u32,0#u32,true,false,false⟩,⟨0#u32,1#u32,false,false,false⟩,⟨2#u32,0#u32,true,true,true⟩,⟨0#u32,0#u32,true,false,false⟩],
    vec [(0#u32,2#u32),(2#u32,3#u32),(3#u32,4#u32)]⟩
  bitcode := ⟨.new _,.new _⟩
  bitcode_positions := slice []
  bitcode_members := slice []
  selected_for := slice []
  roots := slice []
  complete := true
  generated := slice []
  active := slice [true,true,true]
  names := 3#usize
  libraries := slice []
  variants := slice []
  met := slice []
  met_names := ⟨[]⟩
  groups := none

/-- What these numbers stand for. -/
def setting : WasmReplay.Setting where
  w := WasmReplay.world input provider
  names := 3
  spell := spell
  file := files
  member := fun _ => callee'
  place := id

theorem native : WasmReplay.Native input where
  members := by simp [input,slice]
  small := by simp [input,slice]; decide
  symbols := by simp [input]
  files := by simp [input,slice]
  libraries := by simp [input,slice]
  generated := by simp [input,slice]
  live := by
    intro o lt
    have lt : o < 2 := lt
    match o, lt with
    | 0, _ => simp [input,slice]
    | 1, _ => simp [input,slice]
  trace := rfl
  variants := by simp [input,slice]
  met := by intro b h; exact (same h).symm
  groups := rfl

theorem provides : WasmReplay.Provides input provider := by
  intro id r h
  cases same h
  unfold provider
  by_cases e : id.val = 0 <;> simp [e]

theorem new_empty : WasmReplay.NewIsEmpty Small := by
  intro m b new_ empty
  cases same new_
  exact (same empty).symm

/-- The rows of each file, and the names of the member. -/
theorem rows_ : setting.w.rows 0 = [⟨1,true,false,false⟩,⟨0,false,false,false⟩] ∧ setting.w.rows 1 = [⟨2,true,true,true⟩] ∧ setting.w.rows 2 = [⟨0,true,false,false⟩] := by
  refine ⟨?_,?_,?_⟩ <;> simp [setting,WasmReplay.world,WasmReplay.rows,WasmReplay.sym,input,vec,List.slice]

theorem member_ (m : Nat) : setting.w.member m = if m = 0 then some 2 else none := by
  match m with
  | 0 => simp [setting,WasmReplay.world,input,slice]
  | _+1 => simp [setting,WasmReplay.world,input,slice]

theorem definitions_ (m : Nat) : setting.w.definitions m = if m = 0 then [0] else [] := by
  match m with
  | 0 => simp [setting,WasmReplay.world,input,slice]
  | _+1 => simp [setting,WasmReplay.world,input,slice]

theorem objects_ : setting.w.objects = 3 := by simp [setting,WasmReplay.world,input,slice]

theorem good : setting.Good where
  distinct := by
    intro a b la lb h
    have la : a < 3 := la
    have lb : b < 3 := lb
    have h : spell a = spell b := h
    have : ∀ a < 3, ∀ b < 3, spell a = spell b → a = b := by decide +kernel
    exact this a la b lb h
  rows := by
    intro f lt
    rw [objects_] at lt
    have shows_ : ∀ {o x s}, spell x.id = s.name → x.definition = WasmReplay.isDefinition s → x.weak = WasmLink.Meaning.Symbol.weak s →
        x.grouped = !(WasmReplay.groupsOf o s).isEmpty → WasmReplay.Shows setting.spell o x s := by
      intro o x s a b c d
      refine ⟨a,b,c,?_⟩
      rw [d]; cases WasmReplay.groupsOf o s <;> simp
    match f, lt with
    | 0, _ => rw [rows_.1]; exact .cons (shows_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (.cons (shows_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) .nil)
    | 1, _ => rw [rows_.2.1]; exact .cons (shows_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) .nil
    | 2, _ => rw [rows_.2.2]; exact .cons (shows_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) .nil
  ids := by
    intro f lt x m
    rw [objects_] at lt
    show x.id < 3
    match f, lt with
    | 0, _ => rw [rows_.1] at m; simp at m; rcases m with rfl | rfl <;> decide
    | 1, _ => rw [rows_.2.1] at m; simp at m; subst m; decide
    | 2, _ => rw [rows_.2.2] at m; simp at m; subst m; decide
  once f _ := WasmSmallLink.once f
  agree e f le lf ne := WasmSmallLink.agree e f (by rwa [objects_] at le) (by rwa [objects_] at lf) ne
  eager := by rw [objects_]; show 2 ≤ 3; decide
  member := by
    intro m f h
    rw [member_] at h
    split at h
    · cases h; exact ⟨rfl,by show 2 ≤ 2; decide,by rw [objects_]; decide⟩
    · cases h
  apart := fun _ _ h => h
  single := by
    intro m m' f h h'
    rw [member_] at h h'
    split at h <;> split at h' <;> simp_all
  definitions := by
    intro m lt
    have lt : m < 1 := by simpa [setting,WasmReplay.world,input,slice] using lt
    obtain rfl : m = 0 := by omega
    rw [definitions_]; decide +kernel
  defined := by
    intro m id h
    rw [definitions_] at h
    split at h
    · simp at h; subst h; rename_i e; subst e
      exact ⟨by show 0 < 3; decide,by simp [setting,WasmReplay.world,input,slice]⟩
    · cases h
  provider := by
    intro id m
    show provider id = some m ↔ _
    simp only [definitions_]
    unfold provider
    split <;> rename_i e
    · subst e
      constructor
      · intro h; cases h; exact ⟨by simp,fun m' lt => absurd lt (Nat.not_lt_zero _)⟩
      · rintro ⟨h,_⟩; split at h
        · rename_i z; rw [z]
        · cases h
    · constructor
      · intro h; cases h
      · rintro ⟨h,_⟩; split at h <;> simp_all

/-- **Bald's replay finds the order of the Lean linker, each object once, and for `f` the definition of the member.** -/
theorem ordered {o} (run : (do let o ← bald_wasm_load_order.load_order.order input; if o.unselected.val = [] then ok o else fail .panic) = ok o) :
    (∃ begun ended others : List Nat, o.parse.val.map (·.val) = begun ++ others ∧ o.list.val.map (·.val) = ended ++ others ∧ [caller',callee',inline'] = begun.map files) ∧
    (o.parse.val.map (·.val)).Perm (List.range 3) ∧
    ∃ parsed listed first f, setting.Found small parsed listed first ∧ parsed[1]? = some f ∧ setting.Wins parsed listed first small.groups 0 f 0 := by
  obtain ⟨o,ran,run⟩ := bind_ok.mp run
  rcases tested run with ⟨all,run⟩ | ⟨_,run⟩
  swap
  · exact absurd run (by simp)
  cases same run
  obtain ⟨s,pool',walk,files_,groups,chosen⟩ := selected
  have lists : setting.Lists inputs 0 0 0 [.member,.object,.object] := .archive (n := 1) (.kept rfl .nil) (.object rfl (.object rfl .nil))
  have placed : setting.w.Placed [.member,.object,.object] 0 0 0 := by simp [WasmReplay.World.Placed,setting,WasmReplay.world,input,slice]
  have roots : setting.w.roots = List.filterMap (·.1) ([] : List (Option Nat × String)) := by simp [setting,WasmReplay.world,input,slice]
  have walk : Loading.walk.run {multiple := false} pool _ = .ok (s,pool') := walk
  obtain ⟨begun,ended,others,a,b,c,_⟩ := WasmReplay.order_right ran native provides new_empty all (g := setting) rfl rfl good lists placed (by simp) roots shelved (by simpa [work] using walk)
  have each := (WasmReplay.order_layout ran native provides new_empty all (g := setting) rfl rfl good lists placed (by simp) roots shelved (by simpa [work] using walk)).1
  obtain ⟨parsed,listed,_,_,_,found,_⟩ := WasmReplay.definitions_right ran native provides new_empty all (g := setting) rfl rfl good lists placed (by simp) roots shelved
    (by simpa [work] using walk) files_.symm groups (fun z => (chosen z).symm) right
  obtain ⟨f,at_,wins⟩ := found.wins 0 1 0 (by show 0 < 3; decide) (by show small.chosen["f"]? = _; rw [WasmSmallLink.chosen_]; simp)
  exact ⟨⟨begun,ended,others,a,b,by rw [files_] at c; exact c⟩,by simpa [input,slice] using each,parsed,listed,_,f,found,at_,wins⟩

-- There is such a run. The member begins after `main` and ends before it.
#guard (match (bald_wasm_load_order.load_order.order input).match with | .ok o => o.unselected.val == [] && o.parse.val.map (·.val) == [0,2,1] && o.list.val.map (·.val) == [2,0,1] | _ => false)
#print axioms ordered
end WasmReplayExample
