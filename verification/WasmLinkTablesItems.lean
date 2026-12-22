import WasmLinkModule
import WasmLinkTablesCodec

/-! The entries of each section of a WebAssembly module. -/
namespace WasmLink.Tables
open CoreLink

deriving instance DecidableEq for Placement
deriving instance Hashable for ValType, FuncType

/-! ### Types -/

/-- A heap type: an abstract one, or the index of a type. -/
def heap : Codec Int :=
  (Codec.signed 33).filter (fun h => 0 ≤ h || (-23 ≤ h && h ≤ -12)) "unknown heap type"

def ValType.tag : ValType → UInt8
  | .i32 => 0x7f
  | .i64 => 0x7e
  | .f32 => 0x7d
  | .f64 => 0x7c
  | .v128 => 0x7b
  /- A nullable reference to an abstract type is one byte. -/
  | .ref true h => if -23 ≤ h ∧ h ≤ -12 then .ofNat (h+128).toNat else 0x63
  | .ref false _ => 0x64

def ValType.heap? (nullable : Bool) : ValType → Option Int
  | .ref n h => if n = nullable then some h else none
  | _ => none

theorem ValType.heap?_eq (v : ValType) (h : Int) (e : ValType.heap? n v = some h) : .ref n h = v := by
  cases v <;> simp_all [ValType.heap?]

def valType : Codec ValType :=
  .choice .byte ValType.tag fun
    | 0x7f => .const .i32
    | 0x7e => .const .i64
    | 0x7d => .const .f32
    | 0x7c => .const .f64
    | 0x7b => .const .v128
    | 0x63 => heap.form (.ref true) (ValType.heap? true) ValType.heap?_eq
    | 0x64 => heap.form (.ref false) (ValType.heap? false) ValType.heap?_eq
    | c => if 0x69 ≤ c ∧ c ≤ 0x74 then .const (.ref true ((c.toNat : Int)-128)) else .none "unsupported type"

def ValType.isRef : ValType → Bool
  | .ref .. => true
  | _ => false

def refType : Codec ValType := valType.filter ValType.isRef "expected a reference type"

/-- Only function types: no recursion groups, subtypes, structures or arrays. -/
def funcType : Codec FuncType :=
  .choice .byte (fun _ => 0x60) fun
    | 0x60 => (valType.list.pair valType.list).map (fun v => ⟨v.1, v.2⟩) (fun t => (t.params, t.results))
        fun _ => rfl
    | _ => .none "unsupported form of type"

def Limits.flags (l : Limits) : Nat :=
  l.max.isSome.toNat + 2*l.shared.toNat + 4*l.wide.toNat + 8*l.page.isSome.toNat

def limits : Codec Limits :=
  .choice .byte (fun l => .ofNat (Limits.flags l)) fun flags =>
    if flags < 16 then
      let count := Codec.unsigned (if flags &&& 4 = 0 then 32 else 64)
      (count.pair ((count.optional (flags &&& 1 != 0)).pair (Codec.u32.optional (flags &&& 8 != 0)))).form
        (fun v => ⟨v.1, v.2.1, flags &&& 2 != 0, flags &&& 4 != 0, v.2.2⟩)
        (fun l => if .ofNat (Limits.flags l) = flags then some (l.min, l.max, l.page) else none)
        (by
          rintro ⟨min, max, shared, wide, page⟩ a
          split
          next h =>
            subst h
            rintro ⟨⟩
            cases max <;> cases shared <;> cases wide <;> cases page <;> simp [Limits.flags]
          next => simp)
    else .none "unsupported limits"

def tableType : Codec TableType :=
  (refType.pair limits).map (fun v => ⟨v.1, v.2⟩) (fun t => (t.element, t.limits)) fun _ => rfl

def mutability : Codec Bool := .enum [(0, false), (1, true)] "unsupported kind of global"

def globalType : Codec GlobalType :=
  (valType.pair mutability).map (fun v => ⟨v.1, v.2⟩) (fun t => (t.type, t.mutable)) fun _ => rfl

/-- The type index of a tag, which must be an exception. -/
def tagType : Codec Nat :=
  .choice .byte (fun _ => 0) fun
    | 0 => .u32
    | _ => .none "unsupported tag attribute"

/-! ### Imports and exports -/

def External.tag : External → UInt8
  | .func _ => 0
  | .table _ => 1
  | .memory _ => 2
  | .global _ => 3
  | .tag _ => 4

def external : Codec External :=
  .choice .byte External.tag fun
    | 0 => Codec.u32.form .func (fun | .func t => some t | _ => none) (by intro v; cases v <;> simp)
    | 1 => tableType.form .table (fun | .table t => some t | _ => none) (by intro v; cases v <;> simp)
    | 2 => limits.form .memory (fun | .memory t => some t | _ => none) (by intro v; cases v <;> simp)
    | 3 => globalType.form .global (fun | .global t => some t | _ => none) (by intro v; cases v <;> simp)
    | 4 => tagType.form .tag (fun | .tag t => some t | _ => none) (by intro v; cases v <;> simp)
    | _ => .none "unsupported kind of import"

def importEntry : Codec Import :=
  (Codec.name.pair (Codec.name.pair external)).map (fun v => ⟨v.1, v.2.1, v.2.2⟩)
    (fun i => (i.module, i.name, i.item)) fun _ => rfl

def space : Codec Space :=
  .enum [(0, .func), (1, .table), (2, .memory), (3, .global), (4, .tag)] "unsupported kind of export"

def exportEntry : Codec Export :=
  (Codec.name.pair (space.pair .u32)).map (fun v => ⟨v.1, v.2.1, v.2.2⟩)
    (fun e => (e.name, e.space, e.index)) fun _ => rfl

/-! ### Constant expressions -/

/-- An instruction that may compute an offset or an initial value. Floating
point numbers and vectors are their bits. -/
inductive Constant where
  | i32 (value : Int)
  | i64 (value : Int)
  | f32 (bits : Nat)
  | f64 (bits : Nat)
  | v128 (bits : Nat)
  | global (index : Nat)
  | refNull (heap : Int)
  | refFunc (index : Nat)
  /-- `i32.add`, `sub` and `mul`, then the same for `i64`. -/
  | arithmetic (opcode : UInt8)
  deriving DecidableEq, Repr, Inhabited

def Constant.tag : Constant → UInt8
  | .i32 _ => 0x41
  | .i64 _ => 0x42
  | .f32 _ => 0x43
  | .f64 _ => 0x44
  | .v128 _ => 0xfd
  | .global _ => 0x23
  | .refNull _ => 0xd0
  | .refFunc _ => 0xd2
  | .arithmetic c => c

def constantArm : UInt8 → Codec Constant
  | 0x41 => (Codec.signed 32).form .i32 (fun | .i32 n => some n | _ => none) (by intro v; cases v <;> simp)
  | 0x42 => (Codec.signed 64).form .i64 (fun | .i64 n => some n | _ => none) (by intro v; cases v <;> simp)
  | 0x43 => (Codec.fixed 4).form .f32 (fun | .f32 n => some n | _ => none) (by intro v; cases v <;> simp)
  | 0x44 => (Codec.fixed 8).form .f64 (fun | .f64 n => some n | _ => none) (by intro v; cases v <;> simp)
  | 0xfd => ((Codec.u32.filter (· == 12) "unsupported constant instruction").pair (Codec.fixed 16)).form
      (fun v => .v128 v.2) (fun | .v128 n => some (12, n) | _ => none) (by intro v; cases v <;> simp <;> rintro _ _ - rfl <;> rfl)
  | 0x23 => Codec.u32.form .global (fun | .global n => some n | _ => none) (by intro v; cases v <;> simp)
  | 0xd0 => heap.form .refNull (fun | .refNull n => some n | _ => none) (by intro v; cases v <;> simp)
  | 0xd2 => Codec.u32.form .refFunc (fun | .refFunc n => some n | _ => none) (by intro v; cases v <;> simp)
  | c => if (0x6a ≤ c ∧ c ≤ 0x6c) ∨ (0x7c ≤ c ∧ c ≤ 0x7e) then .const (.arithmetic c)
         else .none "unsupported constant instruction"

def constant : Codec Constant := .choice .byte Constant.tag constantArm

/-- Instructions up to and including `end`. -/
def getConstants : Nat → List Constant → Get (List Constant)
  | 0, _ => .fail "constant expression without an end"
  | n+1, found => fun b p =>
    if b[p]? = some 0x0b then .ok (found.reverse, p+1)
    else (do getConstants n ((← constant.get) :: found)) b p

theorem At.first (h : At b p (single c ++ t)) : b[p]? = some c := by
  obtain ⟨pre, post, rfl, rfl⟩ := h.left
  rw [getElem?_pos _ _ (by simp; omega), ByteArray.getElem_append_left (by simp),
    ByteArray.getElem_append_right (by simp)]
  simp [single, List.getElem_toByteArray]

theorem reads_constants (is found : List Constant) (h : ∀ i ∈ is, constant.ok i) (n : Nat) (m : is.length < n) :
    Reads (getConstants n found) (putAll constant.put is ++ single 0x0b) (found.reverse ++ is) := by
  induction is generalizing found n with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      intro b p a
      have : b[p]? = some 0x0b := At.first (t := .empty) (by simpa using a)
      simp [getConstants, this]
  | cons i is ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.mem_cons, forall_eq_or_imp, List.length_cons] at h m
      intro b p a
      have first : b[p]? = some i.tag := by
        rw [putAll_cons, ByteArray.append_assoc] at a
        exact At.first (by simpa [constant, Codec.choice, Codec.byte] using a.left)
      have differs : i.tag ≠ 0x0b := by
        intro e
        have := h.1
        simp only [constant, Codec.choice, e, Bool.and_eq_true] at this
        exact absurd this.2 (by simp [constantArm, Codec.none])
      have rest := (constant.exact i h.1).bind (f := fun i => getConstants n (i :: found)) (ih (i :: found) h.2 n (by omega))
      rw [← ByteArray.append_assoc, ← putAll_cons] at rest
      simpa [getConstants, first, differs] using rest b p a

theorem size_putAll (put : α → ByteArray) (vs : List α) (h : ∀ v ∈ vs, 0 < (put v).size) :
    vs.length ≤ (putAll put vs).size := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have := ih h.2
    simp; omega

/-- The instructions of an expression. -/
def constants : Codec (List Constant) where
  put is := putAll constant.put is ++ single 0x0b
  get := fun b p => getConstants (b.size-p) [] b p
  ok is := is.all constant.ok
  exact is h := by
    simp only [List.all_eq_true] at h
    intro b p a
    have := size_putAll constant.put is fun i _ => by simp [constant, Codec.choice, Codec.byte]; omega
    have := a.bound
    simp only [ByteArray.size_append, size_single] at this
    simpa using reads_constants is [] h _ (by omega) b p a

/-! An expression in a module is its bytes, which may hold padded numbers.
So reading one finds its end and keeps the bytes. That writing works then
needs the reader to do the same wherever the bytes stand. -/

/-- What `g` finds within some bytes, it finds wherever they stand. -/
def Local (g : Get α) : Prop :=
  ∀ e i v j b p, g e i = .ok (v, j) → At b p e → g b (p+i) = .ok (v, p+j)

theorem Local.pure (v : α) : Local (Pure.pure v) := by
  intro e i w j b p h _
  simp only [Pure.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

theorem Local.fail : Local (Get.fail reason : Get α) := by
  intro e i w j b p h _; simp [Get.fail] at h

theorem Local.bind {g : Get α} {f : α → Get β} (h : Local g) (k : ∀ v, Local (f v)) : Local (g >>= f) := by
  intro e i w j b p r a
  simp only [Bind.bind] at r ⊢
  split at r
  next v q s => rw [h e i v q b p s a]; exact k v e q w j b p r a
  next => simp at r

theorem Local.check : Local (Get.check test reason) := by
  unfold Get.check; split
  · exact .pure _
  · exact .fail

theorem At.get (h : At b p e) (i : Nat) (k : i < e.size) : b[p+i]? = some e[i] := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [getElem?_pos _ _ (by simp; omega), ByteArray.getElem_append_left (by simp; omega),
    ByteArray.getElem_append_right (by omega)]
  simp

theorem Local.byte : Local Get.byte := by
  intro e i v j b p r a
  unfold Get.byte at r ⊢
  split at r
  next k =>
    have := a.get i k
    have := a.bound
    simp only [Except.ok.injEq, Prod.mk.injEq] at r
    obtain ⟨rfl, rfl⟩ := r
    simp_all [show p+i < b.size by omega, Nat.add_assoc]
  next => simp at r

theorem Local.unsigned (bits : Nat) : Local (getUnsigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    unfold getUnsigned
    refine .bind .byte fun c => ?_
    dsimp only
    split
    · exact .bind .check fun _ => .pure _
    · split
      · exact .fail
      · exact .bind (ih _ (by omega)) fun _ => .pure _

theorem Local.signed (bits : Nat) : Local (getSigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    unfold getSigned
    refine .bind .byte fun c => ?_
    dsimp only
    split
    · exact .bind .check fun _ => .pure _
    · split
      · exact .fail
      · exact .bind (ih _ (by omega)) fun _ => .pure _

theorem Local.fixed (n : Nat) : Local (getFixed n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact .bind .byte fun _ => .bind ih fun _ => .pure _

theorem Local.form {c : Codec α} (h : Local c.get) : Local (c.form f g k).get :=
  .bind h fun _ => .pure _

theorem Local.filter {c : Codec α} (h : Local c.get) : Local (c.filter test reason).get :=
  .bind h fun _ => .bind .check fun _ => .pure _

theorem Local.constant : Local constant.get := by
  refine .bind .byte fun c => ?_
  unfold constantArm
  split
  · exact .form (.signed 32)
  · exact .form (.signed 64)
  · exact .form (.fixed 4)
  · exact .form (.fixed 8)
  · exact .form (.bind (.filter (.unsigned 32)) fun _ => .bind (.fixed 16) fun _ => .pure _)
  · exact .form (.unsigned 32)
  · exact .form (.filter (.signed 33))
  · exact .form (.unsigned 32)
  · split
    · exact .pure _
    · exact .fail

theorem Local.constants (n : Nat) (found : List Constant) : Local (getConstants n found) := by
  induction n generalizing found with
  | zero => exact .fail
  | succ n ih =>
    intro e i v j b p r a
    unfold getConstants at r ⊢
    have inside : i < e.size := by
      by_cases k : i < e.size
      · exact k
      · simp [Bind.bind, Tables.constant, Codec.choice, Codec.byte, Get.byte, k] at r
    simp only [a.get i inside, getElem?_pos e i inside] at r ⊢
    split at r
    next h =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at r
      obtain ⟨rfl, rfl⟩ := r
      simp [h, Nat.add_assoc]
    next h =>
      rw [ite_eq_right h]
      exact Local.bind .constant (fun _ => ih _) e i v j b p r a

theorem getConstants_more (n m : Nat) (h : getConstants n found b p = .ok r) (le : n ≤ m) :
    getConstants m found b p = .ok r := by
  induction n generalizing m found p with
  | zero => simp [getConstants, Get.fail] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      unfold getConstants at h ⊢
      split at h
      next k => rw [ite_eq_left k]; exact h
      next k =>
        rw [ite_eq_right k]
        simp only [Bind.bind] at h ⊢
        split at h
        next => exact ih m h (by omega)
        next => simp at h

/-- A constant expression, kept as its bytes. -/
def expr : Codec Expr where
  put e := e
  get := fun b p => match constants.get b p with
    | .ok (_, q) => .ok (b.extract p q, q)
    | .error e => .error e
  ok e := match constants.get e 0 with
    | .ok (_, q) => q == e.size
    | .error _ => false
  exact e h := by
    split at h
    next is q r =>
      have : q = e.size := by simpa using h
      subst this
      intro b p a
      have moved := Local.constants _ _ e 0 _ _ b p r a
      have := a.bound
      have := getConstants_more _ (b.size-p) moved (by omega)
      simp only [Nat.add_zero] at this
      simp [constants, this, a.extract]
    next => simp at h

/-- The expression of some instructions. -/
def expression (is : List Constant) : Expr := constants.put is

theorem expression_ok (is : List Constant) (h : constants.ok is) : expr.ok (expression is) := by
  simp [expr, expression, constants.exact is h _ 0 (.whole _)]

/-- The instructions can be read back, so an offset or an initial value
means what the linker chose. -/
theorem expression_exact (is : List Constant) (h : constants.ok is) :
    constants.block.get (expression is) = .ok is := constants.block.exact is h

/-! ### Globals and segments -/

def globalEntry : Codec Global :=
  (globalType.pair expr).map (fun v => ⟨v.1, v.2⟩) (fun g => (g.type, g.init)) fun _ => rfl

/-- A reference to one function, which segments can hold as a bare index. -/
def functionRef (index : Nat) : Expr := expression [.refFunc index]

def functionOf (e : Expr) : Option Nat :=
  match constants.get e 0 with
  | .ok ([.refFunc n], _) => if functionRef n = e then some n else none
  | _ => none

theorem functionOf_eq (e : Expr) (n : Nat) (h : functionOf e = some n) : functionRef n = e := by
  unfold functionOf at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- Bare indices are references that are never null. -/
def functionType : ValType := .ref false (-16)
def nullableFunctionType : ValType := .ref true (-16)

/-- The placement that the low two bits of a segment's flags ask for. -/
def placement (flags : Nat) : Codec Placement :=
  match flags%4 with
  | 0 => expr.form (.active 0) (fun | .active 0 e => some e | _ => none) (by intro v; split <;> simp)
  | 1 => .const .passive
  | 2 => (Codec.u32.pair expr).form (fun v => .active v.1 v.2) (fun | .active i e => some (i, e) | _ => none)
      (by intro v; split <;> simp)
  | _ => .const .declared

def Placement.flags : Placement → Nat
  | .active 0 _ => 0
  | .passive => 1
  | .active _ _ => 2
  | .declared => 3

/-- Bare function indices when all entries allow it, since engines without
reference types read only those. -/
def Element.flags (e : Element) : Nat :=
  if e.type = functionType ∧ e.items.all fun i => (functionOf i).isSome then Placement.flags e.placement
  else if e.type = nullableFunctionType ∨ Placement.flags e.placement ≠ 0 then 4+Placement.flags e.placement
  else 6

def elementType (flags : Nat) : Codec ValType :=
  if flags = 0 then .const functionType
  else if flags < 4 then .enum [(0, functionType)] "unsupported kind of element"
  else if flags = 4 then .const nullableFunctionType
  else refType

def elementEntry : Codec Element :=
  .choice .u32 Element.flags fun flags =>
    if flags < 8 then
      ((placement flags).pair ((elementType flags).pair
        (if flags < 4 then Codec.vec (Codec.u32.form functionRef functionOf functionOf_eq) else expr.vec))).map
        (fun v => ⟨v.1, v.2.1, v.2.2⟩) (fun e => (e.placement, e.type, e.items)) fun _ => rfl
    else .none "unsupported element segment"

def dataEntry : Codec Data :=
  .choice .u32 (fun d => Placement.flags d.placement) fun flags =>
    if flags < 3 then
      ((placement flags).pair .blob).map (fun v => ⟨v.1, v.2⟩) (fun d => (d.placement, d.bytes)) fun _ => rfl
    else .none "unsupported data segment"

end WasmLink.Tables
