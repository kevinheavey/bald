import WasmCustomGather
import WasmCustomCases

/-! Two files whose sections `notes` are joined, for which the assumptions of `customs_exact` hold together. The first has two more sections, and the second has another
`notes`, whose COMDAT group the first file keeps. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_customs WasmCustomNames WasmCustomParts WasmCustomCases
open WasmLink.Meaning (Link Join)
namespace WasmCustomExample
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The link as the Lean linker has it -/

def file (customs : Array WasmLink.Custom) (comdats : List WasmLink.Comdat) : WasmLink.ObjectFile :=
  {(default : WasmLink.ObjectFile) with module := {customs := customs}, custom := customs.map fun _ => #[], comdats := comdats}

def first : WasmLink.ObjectFile := file #[⟨"producers",⟨#[0]⟩⟩,⟨"notes",⟨#[1,2,3]⟩⟩,⟨".debug_info",⟨#[9]⟩⟩] [⟨"g",[]⟩]
def second : WasmLink.ObjectFile := file #[⟨"notes",⟨#[6]⟩⟩,⟨"notes",⟨#[4,5]⟩⟩] [⟨"g",[.custom 0]⟩]

def link : Link where
  options := default
  files := #[first,second]
  listed := [0,1]
  direct := [0,1]
  groups := ({} : Std.HashMap String Nat).insert "g" 0
  chosen := {}

theorem keeps_ : link.keeps 0 (.custom 1) = true ∧ link.keeps 0 (.custom 2) = true ∧ link.keeps 1 (.custom 0) = false ∧ link.keeps 1 (.custom 1) = true := by
  simp [link,first,second,file,WasmLink.Meaning.Link.keeps]

theorem rows_ : link.contributions .debug = [(0,1,"notes",3),(1,1,"notes",2)] := by
  obtain ⟨a,b,c,d⟩ := keeps_
  simp [WasmLink.Meaning.Link.contributions,show link.listed = [0,1] from rfl,show link.files[0]? = some first from rfl,show link.files[1]? = some second from rfl,
    first,second,file,List.zipIdx_cons,a,b,c,d,show WasmLink.Meaning.consumed "producers" = true by decide +kernel,show WasmLink.Meaning.consumed "notes" = false by decide +kernel,
    show "notes".startsWith ".debug_" = false by decide +kernel,show ".debug_info".startsWith ".debug_" = true by decide +kernel]
  exact ⟨rfl,rfl⟩

theorem joins_ : (⟨"notes",#[⟨0,1,0⟩,⟨1,1,3⟩]⟩ : Join) ∈ link.joins .debug := by
  unfold WasmLink.Meaning.Link.joins
  rw [rows_]
  simp [WasmLink.Meaning.gatherJoin,WasmLink.Meaning.Joining.add,WasmLink.Meaning.partStart]

/-! ## The same for Bald -/

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : alloc.vec.Vec α := ⟨.from l h⟩
theorem vec_val {α : Type} (l : List α) (h) : (vec l h).val = l := Slice.from_val _ _

theorem few : "notes".toByteArray.size ≤ U32.max := Nat.le_trans (m := 20) (by decide +kernel) (by scalar_tac)
abbrev label : Str := toStr "notes" few
theorem named_notes : Named "notes" label := by
  unfold Named
  rw [literal_utf8]; decide +kernel

def one : Buffer := vec [1#u8,2#u8,3#u8]
def two : Buffer := vec [4#u8,5#u8]
theorem len1 : one.len = 3#usize := UScalar.eq_of_val_eq (by show (vec [1#u8,2#u8,3#u8] _).val.length = 3; rw [vec_val]; rfl)
theorem len2 : two.len = 2#usize := UScalar.eq_of_val_eq (by show (vec [4#u8,5#u8] _).val.length = 2; rw [vec_val]; rfl)
def rows : List Placed := [(0,1,label,one),(1,1,label,two)]

/-- One step of a loop, and its last. -/
theorem go {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (h : body x = ok (cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop.eq_def,h]; simpa using rest
theorem fin {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {r : β} (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop.eq_def,h]; simp

theorem pushes {α : Type} (v : alloc.vec.Vec α) (x : α) (room : v.val.length < 100) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

theorem list_yields {T : Type} : ∀ l : List T, (items T).Yields l l
  | [] => .nil (t := []) rfl
  | _ :: l => .cons (t := l) rfl (list_yields l)

theorem place_ {size size' : Std.U32} {len : Std.Usize} (sum : size'.val = size.val+len.val) :
    parts.place label size len = ok (some size,size') := by
  obtain ⟨s,t,run,is⟩ := place_exact named_notes size len
  rw [run]
  have start : WasmLink.Meaning.partStart "notes" size.val = size.val := by simp [WasmLink.Meaning.partStart]
  rw [start] at is
  cases s with
  | none => simp only at is; have := size'.hBounds; simp at this; omega
  | some s =>
    obtain ⟨a,b⟩ := is
    have : s = size := UScalar.eq_of_val_eq a
    subst this
    have : t = size' := UScalar.eq_of_val_eq (by omega)
    rw [this]

theorem places_run : ∃ starts, parts.places (items _) [(label,3#usize),(label,2#usize)] = ok (some starts) ∧ starts.val = [0#u32,3#u32] := by
  obtain ⟨a,pa,ia⟩ := pushes (alloc.vec.Vec.new _) 0#u32 (by simp)
  obtain ⟨b,pb,ib⟩ := pushes a 3#u32 (by simp [ia])
  refine ⟨b,?_,by simp [ia,ib]⟩
  have place1 : parts.place label 0#u32 3#usize = ok (some 0#u32,3#u32) := place_ rfl
  have place2 : parts.place label 3#u32 2#usize = ok (some 3#u32,5#u32) := place_ rfl
  obtain ⟨o,put⟩ := insert_ok (V := Std.U32) [] label 3#u32
  obtain ⟨o',put'⟩ := insert_ok (V := Std.U32) [(label,3#u32)] label 5#u32
  unfold parts.places parts.places_loop
  simp only [hashbrown_1.map.HashMapKVRandomStateGlobal.new,bind_ok]
  refine go (y := ([(label,2#usize)],[(label,3#u32)],a)) ?_ (go (y := ([],[(label,5#u32),(label,3#u32)],b)) ?_ (fin ?_))
  · simp [parts.places_loop.body,items,get_ok,look,place1,pa,put]
  · simp [parts.places_loop.body,items,get_ok,look,place2,pb,put']
  · simp [parts.places_loop.body,items]

/-- Changing the only section. -/
theorem change {v : alloc.vec.Vec Section} {c : Section} (is : v.val = [c]) : ∃ back, alloc.vec.Vec.index_mut_usize v 0#usize = ok (c,back) ∧
    ∀ x, (back x).val = [x] := by
  have lt : (0#usize : Std.Usize).val < v.val.length := by rw [is]; exact Nat.zero_lt_one
  obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v 0#usize lt)
  have : v.val[(0#usize : Std.Usize).val]'lt = c := by simp [is]
  exact ⟨_,this ▸ run,fun x => by simp [is]⟩

theorem gather_run : ∃ v, parts.gather (items _) [(label,0#u32,some one),(label,3#u32,some two)] = ok v := by
  have start : Whole (empty label) := rfl
  obtain ⟨t,first,content,whole,name_,count⟩ := join_exact (empty label) start 0#u32 one (by decide +kernel) (by
    show 0 + (vec [1#u8,2#u8,3#u8]).val.length ≤ _; rw [vec_val]; scalar_tac) (by simp [empty]; scalar_tac)
  have size : (contents t).length = 3 := by
    rw [content]
    show (contents (empty _) ++ _ ++ shown (vec [1#u8,2#u8,3#u8]).val).length = 3
    rw [vec_val]; rfl
  obtain ⟨u,second,_⟩ := join_exact t whole 3#u32 two (by rw [size]; rfl) (by
    show 3 + (vec [4#u8,5#u8]).val.length ≤ _; rw [vec_val]; scalar_tac) (by simp [empty] at count; scalar_tac)
  obtain ⟨a,pa,ia⟩ := pushes (alloc.vec.Vec.new Section) (empty label) (by simp)
  obtain ⟨back,at_,is⟩ := change (by simpa using ia)
  obtain ⟨back',at',is'⟩ := change (is t)
  obtain ⟨o,put⟩ := insert_ok (V := Std.Usize) [] label 0#usize
  refine ⟨back' u,?_⟩
  unfold parts.gather parts.gather_loop
  simp only [hashbrown_1.map.HashMapKVRandomStateGlobal.new,bind_ok]
  refine go (y := ([(label,3#u32,some two)],back t,[(label,0#usize)])) ?_ (go (y := ([],back' u,[(label,0#usize)])) ?_ (fin ?_))
  · have len : alloc.vec.Vec.len (alloc.vec.Vec.new Section) = 0#usize := rfl
    have named : bald_wasm_binary.binary.Custom.named label = ok (empty label) := rfl
    simp only [parts.gather_loop.body,items,List.head?_cons,List.tail_cons,bind_ok,uncurry,get_ok,look,List.find?_nil,Option.map_none,len,put,named,pa,
      alloc.vec.Vec.index_mut_slice_index,at_,first]
  · simp only [parts.gather_loop.body,items,List.head?_cons,List.tail_cons,bind_ok,uncurry,get_ok,look,List.find?_cons,decide_true,Option.map_some,
      alloc.vec.Vec.index_mut_slice_index,at',second]
  · simp [parts.gather_loop.body,items]

/-- **The joined section has the contents of both files' notes**, where the Lean linker looks for them. -/
theorem joined : ∃ starts v, parts.places (items _) [(label,3#usize),(label,2#usize)] = ok (some starts) ∧
    parts.gather (items _) [(label,0#u32,some one),(label,3#u32,some two)] = ok v ∧
    ∃ s ∈ v.val, s.«name» = label ∧ ∀ x ∈ #[(⟨0,1,0⟩ : WasmLink.Meaning.Part),⟨1,1,3⟩], ∃ r ∈ rows, r.2.2.1 = label ∧ x.file = r.1 ∧ x.custom = r.2.1 ∧
      ((contents s).drop x.start).take r.2.2.2.val.length = shown r.2.2.2.val := by
  obtain ⟨starts,placed,at_⟩ := places_run
  obtain ⟨v,ran⟩ := gather_run
  refine ⟨starts,v,placed,ran,customs_exact joins_ named_notes (rows := rows) ?_ (it₁ := items _) ?_ placed (it₂ := items _) (list_yields _) ?_ ran (by simp [rows]; scalar_tac)⟩
  · rw [rows_]
    have l1 : one.val.length = 3 := congrArg UScalar.val len1
    have l2 : two.val.length = 2 := congrArg UScalar.val len2
    simp [rows,l1,l2,WasmLink.Meaning.rowsOf]
  · simpa [rows,len1,len2] using list_yields (T := Str × Std.Usize) [(label,3#usize),(label,2#usize)]
  · rw [at_]; simp [rows,partsOf]

#print axioms joined
end WasmCustomExample
