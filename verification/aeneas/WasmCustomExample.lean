import WasmCustomCases
import WasmCustomRows
import WasmLinkWritten

/-! A link whose custom sections Bald joins, for which the assumptions of these proofs hold together. Two files have notes. The second file has more in a group
that the first one keeps, and debug information is stripped. The object between them has the linker's own definitions. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_customs bald_wasm_binary.binary
open WasmCustomNames WasmCustomParts WasmCustomRows WasmCustomCases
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

def custom (n : String) (bytes : List Std.U8) (discarded : Bool) (h : bytes.length ≤ Std.Usize.max := by simp; scalar_tac) : bald_wasm_object.object.Custom :=
  ⟨n,0#usize,{ chunk with bytes := (vec bytes h).slice, discarded }⟩

def one : bald_wasm_object.object.Object := { object with custom := vec [custom "notes" [1#u8,2#u8,3#u8] false,custom ".debug_info" [9#u8] false] }
def two : bald_wasm_object.object.Object := { object with custom := vec [custom "notes" [6#u8] true,custom "notes" [4#u8,5#u8] false] }
def objects : alloc.vec.Vec bald_wasm_object.object.Object := vec [one,object,two]
def active : alloc.vec.Vec Bool := vec [true,true,true]

theorem objects_ : objects.val = [one,object,two] := vec_val _ _
theorem active_ : active.val = [true,true,true] := vec_val _ _

/-- What the options keep. -/
def kept (label : Str) : Bool :=
  let n := CoreLink.spell label.utf8
  !(n == ".llvmbc" || n == ".llvmcmd" || (WasmLink.Strip.debug != .nothing && n.startsWith ".debug_"))
def keep : core.ops.function.Fn Unit Str Bool := ⟨⟨⟨fun _ s => ok (kept s)⟩,fun _ s => ok (kept s,())⟩,fun _ s => ok (kept s)⟩

theorem keeps_right : Keeps .debug kept := by rintro n label rfl; rfl

def fileOf (oi : Nat) : Option Nat := if oi = 0 then some 0 else if oi = 2 then some 1 else none

theorem deref_ (n : String) (h : n.toByteArray.size ≤ U32.max) : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref n = ok (toStr n h) := by
  have small : n.utf8ByteSize ≤ Usize.max := Nat.le_trans h (by scalar_tac)
  simp [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,small]
  refine congrArg ok (Slice.ext _ _ ?_)
  unfold toStr
  rw [Slice.from_val,Slice.from_val,WasmLink.Meaning.toList_data]
  rfl

theorem named_ (n : String) (h : n.toByteArray.size ≤ U32.max) (plain : CoreLink.spell n.toByteArray = n) : Named n (text n) := by
  rw [text_ok (deref_ n h)]
  unfold Named
  rw [literal_utf8,plain]

theorem read_ : readOf link 0 = [(⟨"notes",⟨#[1,2,3]⟩⟩,1),(⟨".debug_info",⟨#[9]⟩⟩,2)] ∧ readOf link 1 = [(⟨"notes",⟨#[6]⟩⟩,0),(⟨"notes",⟨#[4,5]⟩⟩,1)] := by
  simp [readOf,show link.files[0]? = some first from rfl,show link.files[1]? = some second from rfl,first,second,file,List.zipIdx_cons,
    show taken "producers" = true by decide +kernel,show taken "notes" = false by decide +kernel,show taken ".debug_info" = false by decide +kernel]

theorem reads : Reads link fileOf objects.val active.val where
  order := by rw [objects_,active_]; rfl
  same := by
    intro oi o at_ on f is
    rw [objects_] at at_
    match oi with
    | 0 =>
      cases at_; cases is
      rw [show one.custom.val = [_,_] from vec_val _ _,show readOf link 0 = [(⟨"notes",⟨#[1,2,3]⟩⟩,1),(⟨".debug_info",⟨#[9]⟩⟩,2)] from read_.1]
      refine .cons ⟨named_ _ (Nat.le_trans (m := 20) (by decide +kernel) (by scalar_tac)) (by decide +kernel),?_,?_⟩ (.cons ⟨named_ _ (Nat.le_trans (m := 20) (by decide +kernel) (by scalar_tac)) (by decide +kernel),?_,?_⟩ .nil)
      · show (vec [1#u8,2#u8,3#u8] _).val.length = 3; rw [vec_val]; rfl
      · show false = !link.keeps 0 (.custom 1); rw [keeps_.1]; rfl
      · show (vec [9#u8] _).val.length = 1; rw [vec_val]; rfl
      · show false = !link.keeps 0 (.custom 2); rw [keeps_.2.1]; rfl
    | 1 => cases is
    | 2 =>
      cases at_; cases is
      rw [show two.custom.val = [_,_] from vec_val _ _,show readOf link 1 = [(⟨"notes",⟨#[6]⟩⟩,0),(⟨"notes",⟨#[4,5]⟩⟩,1)] from read_.2]
      refine .cons ⟨named_ _ (Nat.le_trans (m := 20) (by decide +kernel) (by scalar_tac)) (by decide +kernel),?_,?_⟩ (.cons ⟨named_ _ (Nat.le_trans (m := 20) (by decide +kernel) (by scalar_tac)) (by decide +kernel),?_,?_⟩ .nil)
      · show (vec [6#u8] _).val.length = 1; rw [vec_val]; rfl
      · show true = !link.keeps 1 (.custom 0); rw [keeps_.2.2.1]; rfl
      · show (vec [4#u8,5#u8] _).val.length = 2; rw [vec_val]; rfl
      · show false = !link.keeps 1 (.custom 1); rw [keeps_.2.2.2]; rfl
    | _+3 => cases at_
  own := by
    intro oi o at_ on none_
    rw [objects_] at at_
    match oi with
    | 0 => cases none_
    | 1 => cases at_; rfl
    | 2 => cases none_
    | _+3 => cases at_

/-! ## The run -/

/-- One step of a loop, and its last. -/
theorem go {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (h : body x = ok (cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop.eq_def,h]; simpa using rest
theorem fin {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {r : β} (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop.eq_def,h]; simp

theorem pushes {α : Type} (v : alloc.vec.Vec α) (x : α) (room : v.val.length < 100) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

abbrev Enumerated (T : Type) := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)

theorem next_ {T : Type} (s : Slice T) (i j : Std.Usize) (next : j.val = i.val+1) (_ : i.val < 100) (x : T) (h : s.val[i.val]? = some x) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) (⟨⟨s,i.val⟩,i⟩ : Enumerated T) =
      ok (some (i,x),⟨⟨s,j.val⟩,j⟩) := by
  have item : core.slice.iter.IteratorSliceIter.next (⟨s,i.val⟩ : core.slice.iter.Iter T) = ok (some x,⟨s,j.val⟩) := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_left (show i.val < s.len.val by simpa using lt)]
    show ok (some (s.val[i.val]),_) = _
    rw [is,next]
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,item,bind_ok,uncurry]
  obtain ⟨m,run,is⟩ := Straight.result (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have : m = j := UScalar.eq_of_val_eq (by rw [is,next]; rfl)
  subst this
  first
  | rw [run]; simp
  | have : Std.Usize.wrapping_add i 1#usize = m := UScalar.eq_of_val_eq (by
      rw [Usize.wrapping_add_val_eq,is]; exact Nat.mod_eq_of_lt (by simp [UScalar.size]; scalar_tac))
    simp [this,lift]

theorem last_ {T : Type} (s : Slice T) (i : Std.Usize) (h : s.val.length = i.val) :
    ∃ it, core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) (⟨⟨s,i.val⟩,i⟩ : Enumerated T) = ok (none,it) := by
  have item : core.slice.iter.IteratorSliceIter.next (⟨s,i.val⟩ : core.slice.iter.Iter T) = ok (none,⟨s,i.val⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_right (show ¬ i.val < s.len.val by simpa using Nat.le_of_eq h)]
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,item]

theorem stays (n : String) (h : n.toByteArray.size ≤ U32.max) (plain : CoreLink.spell n.toByteArray = n) :
    kept (toStr n h) = !(n == ".llvmbc" || n == ".llvmcmd" || (WasmLink.Strip.debug != .nothing && n.startsWith ".debug_")) := by
  unfold kept
  rw [literal_utf8,plain]

theorem few (n : String) (h : n.toByteArray.size ≤ 20) : n.toByteArray.size ≤ U32.max := Nat.le_trans h (by scalar_tac)

theorem customs1 : one.custom.val = [custom "notes" [1#u8,2#u8,3#u8] false,custom ".debug_info" [9#u8] false] := vec_val _ _
theorem customs2 : two.custom.val = [custom "notes" [6#u8] true,custom "notes" [4#u8,5#u8] false] := vec_val _ _

theorem rows_run : ∃ out, rows.rows keep objects.slice active.slice () = ok out ∧ out.val = [(0#usize,0#usize),(2#usize,1#usize)] := by
  obtain ⟨a,pa,ia⟩ := pushes (alloc.vec.Vec.new _) (0#usize,0#usize) (by simp)
  obtain ⟨b,pb,ib⟩ := pushes a (2#usize,1#usize) (by simp [ia])
  refine ⟨b,?_,by simp [ia,ib]⟩
  have notes := deref_ "notes" (few _ (by decide +kernel))
  have debug := deref_ ".debug_info" (few _ (by decide +kernel))
  have notes' := stays "notes" (few _ (by decide +kernel)) (by decide +kernel)
  have debug' := stays ".debug_info" (few _ (by decide +kernel)) (by decide +kernel)
  rw [show (!("notes" == ".llvmbc" || "notes" == ".llvmcmd" || (WasmLink.Strip.debug != .nothing && "notes".startsWith ".debug_"))) = true by decide +kernel] at notes'
  rw [show (!(".debug_info" == ".llvmbc" || ".debug_info" == ".llvmcmd" || (WasmLink.Strip.debug != .nothing && ".debug_info".startsWith ".debug_"))) = false by decide +kernel] at debug'
  have inner0 : rows.rows_loop0_loop0 keep ⟨⟨one.custom.slice,0⟩,0#usize⟩ () (alloc.vec.Vec.new _) 0#usize = ok a := by
    obtain ⟨it,stop⟩ := last_ one.custom.slice 2#usize (by show one.custom.val.length = _; rw [customs1]; rfl)
    have n0 := next_ one.custom.slice 0#usize 1#usize rfl (by decide +kernel) _ (by show one.custom.val[0]? = _; rw [customs1]; rfl)
    have n1 := next_ one.custom.slice 1#usize 2#usize rfl (by decide +kernel) _ (by show one.custom.val[1]? = _; rw [customs1]; rfl)
    unfold rows.rows_loop0_loop0
    refine go (y := ((⟨⟨one.custom.slice,1⟩,1#usize⟩ : Enumerated _),a)) ?_ (go (y := ((⟨⟨one.custom.slice,2⟩,2#usize⟩ : Enumerated _),a)) ?_ (fin ?_))
    · simp only [rows.rows_loop0_loop0.body]
      erw [n0]
      simp [custom,notes,notes',keep,pa]
    · simp only [rows.rows_loop0_loop0.body]
      erw [n1]
      simp [custom,debug,debug',keep]
    · simp only [rows.rows_loop0_loop0.body]
      erw [stop]
      simp
  have inner1 : rows.rows_loop0_loop0 keep ⟨⟨object.custom.slice,0⟩,0#usize⟩ () a 1#usize = ok a := by
    obtain ⟨it,stop⟩ := last_ object.custom.slice 0#usize rfl
    unfold rows.rows_loop0_loop0
    refine fin ?_
    simp only [rows.rows_loop0_loop0.body]
    erw [stop]
    simp
  have inner2 : rows.rows_loop0_loop0 keep ⟨⟨two.custom.slice,0⟩,0#usize⟩ () a 2#usize = ok b := by
    obtain ⟨it,stop⟩ := last_ two.custom.slice 2#usize (by show two.custom.val.length = _; rw [customs2]; rfl)
    have n0 := next_ two.custom.slice 0#usize 1#usize rfl (by decide +kernel) _ (by show two.custom.val[0]? = _; rw [customs2]; rfl)
    have n1 := next_ two.custom.slice 1#usize 2#usize rfl (by decide +kernel) _ (by show two.custom.val[1]? = _; rw [customs2]; rfl)
    unfold rows.rows_loop0_loop0
    refine go (y := ((⟨⟨two.custom.slice,1⟩,1#usize⟩ : Enumerated _),a)) ?_ (go (y := ((⟨⟨two.custom.slice,2⟩,2#usize⟩ : Enumerated _),b)) ?_ (fin ?_))
    · simp only [rows.rows_loop0_loop0.body]
      erw [n0]
      simp [custom]
    · simp only [rows.rows_loop0_loop0.body]
      erw [n1]
      simp [custom,notes,notes',keep,pb]
    · simp only [rows.rows_loop0_loop0.body]
      erw [stop]
      simp
  obtain ⟨it,stop⟩ := last_ objects.slice 3#usize (by show objects.val.length = _; rw [objects_]; rfl)
  have n0 := next_ objects.slice 0#usize 1#usize rfl (by decide +kernel) _ (by show objects.val[0]? = _; rw [objects_]; rfl)
  have n1 := next_ objects.slice 1#usize 2#usize rfl (by decide +kernel) _ (by show objects.val[1]? = _; rw [objects_]; rfl)
  have n2 := next_ objects.slice 2#usize 3#usize rfl (by decide +kernel) _ (by show objects.val[2]? = _; rw [objects_]; rfl)
  have on (i : Std.Usize) (h : i.val < 3) : Slice.index_usize active.slice i = ok true := by
    have : active.slice.val[i.val]? = some true := by
      show active.val[i.val]? = _
      rw [active_]
      match i.val, h with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    unfold Slice.index_usize
    simp [this]
  unfold rows.rows rows.rows_loop0
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine go (y := ((⟨⟨objects.slice,1⟩,1#usize⟩ : Enumerated _),a)) ?_ (go (y := ((⟨⟨objects.slice,2⟩,2#usize⟩ : Enumerated _),a)) ?_
    (go (y := ((⟨⟨objects.slice,3⟩,3#usize⟩ : Enumerated _),b)) ?_ (fin ?_)))
  · simp only [rows.rows_loop0.body]
    erw [n0]
    simp [on 0#usize (by decide +kernel),core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    erw [inner0]
    simp
  · simp only [rows.rows_loop0.body]
    erw [n1]
    simp [on 1#usize (by decide +kernel),core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    erw [inner1]
    simp
  · simp only [rows.rows_loop0.body]
    erw [n2]
    simp [on 2#usize (by decide +kernel),core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    erw [inner2]
    simp
  · simp only [rows.rows_loop0.body]
    erw [stop]
    simp

/-! ## The joined section -/

/-- The contents with their addresses filled in. -/
def patched (r : Nat × Nat) : Buffer := if r = (0,0) then vec [1#u8,2#u8,3#u8] else vec [4#u8,5#u8]

theorem list_yields {T : Type} : ∀ l : List T, (items T).Yields l l
  | [] => .nil (t := []) rfl
  | _ :: l => .cons (t := l) rfl (list_yields l)

theorem named_notes : Named "notes" (text "notes") := named_ _ (few _ (by decide +kernel)) (by decide +kernel)
theorem plain_notes : ("notes" = "__llvm_covfun") = False := by simp

theorem place_ {size size' : Std.U32} {len : Std.Usize} (sum : size'.val = size.val+len.val) :
    parts.place (text "notes") size len = ok (some size,size') := by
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

theorem places_run : ∃ starts, parts.places (items _) [(text "notes",3#usize,none),(text "notes",2#usize,none)] = ok (some starts) ∧ starts.val = [0#u32,3#u32] := by
  obtain ⟨a,pa,ia⟩ := pushes (alloc.vec.Vec.new _) 0#u32 (by simp)
  obtain ⟨b,pb,ib⟩ := pushes a 3#u32 (by simp [ia])
  refine ⟨b,?_,by simp [ia,ib]⟩
  have place1 : parts.place (text "notes") 0#u32 3#usize = ok (some 0#u32,3#u32) := place_ rfl
  have place2 : parts.place (text "notes") 3#u32 2#usize = ok (some 3#u32,5#u32) := place_ rfl
  obtain ⟨o,put⟩ := insert_ok (V := Std.U32) [] (text "notes") 3#u32
  obtain ⟨o',put'⟩ := insert_ok (V := Std.U32) [(text "notes",3#u32)] (text "notes") 5#u32
  unfold parts.places parts.places_loop
  simp only [hashbrown_1.map.HashMapKVRandomStateGlobal.new,bind_ok]
  refine go (y := ([(text "notes",2#usize,none)],[(text "notes",3#u32)],a)) ?_ (go (y := ([],[(text "notes",5#u32),(text "notes",3#u32)],b)) ?_ (fin ?_))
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

theorem gather_run : ∃ v, parts.gather (items _) [(text "notes",0#u32,some (patched (0,0))),(text "notes",3#u32,some (patched (2,1)))] = ok v := by
  have start : Whole (empty (text "notes")) := rfl
  obtain ⟨t,first,content,whole,name_,count⟩ := join_exact (empty (text "notes")) start 0#u32 (patched (0,0)) (by decide +kernel) (by
    show 0 + (vec [1#u8,2#u8,3#u8]).val.length ≤ _; rw [vec_val]; scalar_tac) (by simp [empty]; scalar_tac)
  have size : (contents t).length = 3 := by
    rw [content]
    show (contents (empty _) ++ _ ++ shown (vec [1#u8,2#u8,3#u8]).val).length = 3
    rw [vec_val]; rfl
  obtain ⟨u,second,_⟩ := join_exact t whole 3#u32 (patched (2,1)) (by rw [size]; rfl) (by
    show 3 + (vec [4#u8,5#u8]).val.length ≤ _; rw [vec_val]; scalar_tac) (by simp [empty] at count; scalar_tac)
  obtain ⟨a,pa,ia⟩ := pushes (alloc.vec.Vec.new Section) (empty (text "notes")) (by simp)
  obtain ⟨back,at_,is⟩ := change (by simpa using ia)
  obtain ⟨back',at',is'⟩ := change (is t)
  obtain ⟨o,put⟩ := insert_ok (V := Std.Usize) [] (text "notes") 0#usize
  refine ⟨back' u,?_⟩
  unfold parts.gather parts.gather_loop
  simp only [hashbrown_1.map.HashMapKVRandomStateGlobal.new,bind_ok]
  refine go (y := ([(text "notes",3#u32,some (patched (2,1)))],back t,[(text "notes",0#usize)])) ?_ (go (y := ([],back' u,[(text "notes",0#usize)])) ?_ (fin ?_))
  · have len : alloc.vec.Vec.len (alloc.vec.Vec.new Section) = 0#usize := rfl
    have named : bald_wasm_binary.binary.Custom.named (text "notes") = ok (empty (text "notes")) := rfl
    simp only [parts.gather_loop.body,items,List.head?_cons,List.tail_cons,bind_ok,uncurry,get_ok,look,List.find?_nil,Option.map_none,len,put,named,pa,
      alloc.vec.Vec.index_mut_slice_index,at_,first]
  · simp only [parts.gather_loop.body,items,List.head?_cons,List.tail_cons,bind_ok,uncurry,get_ok,look,List.find?_cons,decide_true,Option.map_some,
      alloc.vec.Vec.index_mut_slice_index,at',second]
  · simp [parts.gather_loop.body,items]

/-- The names and sizes of the two sections. -/
theorem at0 : nameOf objects.slice.val (0,0) = text "notes" ∧ WasmCustomRows.sizeOf objects.slice.val (0,0) = 3 := by
  have here : (objects.slice.val[0]?.bind (·.custom.val[0]?)) = some (custom "notes" [1#u8,2#u8,3#u8] false) := by
    rw [show objects.slice.val = _ from objects_]
    show one.custom.val[0]? = _
    rw [customs1]; rfl
  unfold nameOf WasmCustomRows.sizeOf
  simp only [here]
  exact ⟨rfl,by show (vec [1#u8,2#u8,3#u8] _).val.length = 3; rw [vec_val]; rfl⟩
theorem at2 : nameOf objects.slice.val (2,1) = text "notes" ∧ WasmCustomRows.sizeOf objects.slice.val (2,1) = 2 := by
  have here : (objects.slice.val[2]?.bind (·.custom.val[1]?)) = some (custom "notes" [4#u8,5#u8] false) := by
    rw [show objects.slice.val = _ from objects_]
    show two.custom.val[1]? = _
    rw [customs2]; rfl
  unfold nameOf WasmCustomRows.sizeOf
  simp only [here]
  exact ⟨rfl,by show (vec [4#u8,5#u8] _).val.length = 2; rw [vec_val]; rfl⟩

/-- **The joined section has the contents of both files' notes**, where the Lean linker looks for them. -/
theorem joined : ∃ out starts v, rows.rows keep objects.slice active.slice () = ok out ∧
    parts.places (items _) [(text "notes",3#usize,none),(text "notes",2#usize,none)] = ok (some starts) ∧
    parts.gather (items _) [(text "notes",0#u32,some (patched (0,0))),(text "notes",3#u32,some (patched (2,1)))] = ok v ∧
    ∃ s ∈ v.val, Named "notes" s.«name» ∧ ∀ x ∈ #[(⟨0,1,0⟩ : WasmLink.Meaning.Part),⟨1,1,3⟩], ∃ r ∈ out.val.map row, (x.file,x.custom) = placeOf link fileOf r ∧
      ((contents s).drop x.start).take (patched r).val.length = shown (patched r).val := by
  obtain ⟨out,listed,is⟩ := rows_run
  obtain ⟨starts,placed,at_⟩ := places_run
  obtain ⟨v,ran⟩ := gather_run
  refine ⟨out,starts,v,listed,placed,ran,joins_ok (keep := ()) (kept := kept) (strip := .debug) (pooled := fun _ => none) (patched := patched) ?_ keeps_right reads listed ?_ (fun _ _ _ _ => rfl)
    (it₁ := items _) ?_ placed (it₂ := items _) ?_ ran ?_ joins_ (by decide +kernel)⟩
  · intro s b h; simpa [keep,eq_comm] using h
  · intro r m
    rw [is] at m
    simp only [List.map_cons,List.map_nil,row,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · show (vec [1#u8,2#u8,3#u8] _).val.length = _
      rw [vec_val]; exact at0.2.symm
    · show (vec [4#u8,5#u8] _).val.length = _
      rw [vec_val]; exact at2.2.symm
  · rw [is]
    have len1 : (patched (0,0)).len = 3#usize := UScalar.eq_of_val_eq (by show (vec [1#u8,2#u8,3#u8] _).val.length = 3; rw [vec_val]; rfl)
    have len2 : (patched (2,1)).len = 2#usize := UScalar.eq_of_val_eq (by show (vec [4#u8,5#u8] _).val.length = 2; rw [vec_val]; rfl)
    simpa [sized,row,at0.1,at2.1,len1,len2] using list_yields (T := Str × Std.Usize × Option Std.U32) [(text "notes",3#usize,none),(text "notes",2#usize,none)]
  · rw [is,at_]
    simpa [filled,row,at0.1,at2.1] using list_yields (T := Str × Std.U32 × Option Buffer) [(text "notes",0#u32,some (patched (0,0))),(text "notes",3#u32,some (patched (2,1)))]
  · rw [is]; scalar_tac

#print axioms joined
end WasmCustomExample
