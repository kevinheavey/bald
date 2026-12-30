import Aeneas
import Mathlib.Data.List.Permutation

/-! **Run a translated function on given values.** `run_def t : f x` defines `t` as what `f x` returns and proves `f x = ok t`, for closed `x`. It takes one step of the program after the
other, and the kernel checks each. A comparison with the size of a `usize`, which nothing here knows, is left to `scalar_tac`. For sorts and maps it needs EvaluateSorts too.

Nothing here has to be trusted: a mistake can only make a proof fail. -/
open Lean Meta Elab Tactic
open Aeneas.Std Result
namespace Evaluate

/-! ## Steps -/

theorem step {α β : Type} {m : Result α} {f : α → Result β} {a : α} {r : Result β} (h : m = ok a) (k : f a = r) : Aeneas.Std.bind m f = r := by
  rw [h]; exact (bind_tc_ok a f).trans k
theorem stop {α β : Type} {m : Result α} {f : α → Result β} {e : Aeneas.Std.Error} (h : m = fail e) : Aeneas.Std.bind m f = fail e := by
  rw [h]; exact bind_tc_fail e f
theorem more {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (h : body x = ok (.cont y)) (k : loop body y = r) : loop body x = r := by
  rw [loop.eq_1]; simp [h,k]
theorem last {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop.eq_1]; simp [h]
/-- A cast to or from `usize`. -/
theorem cast_ {from_ : UScalarTy} (to_ : UScalarTy) (x : UScalar from_) (n m : Nat) (is : x.val = n) (small : m < 2^to_.numBits) (cut : n % 2^to_.numBits = m) :
    UScalar.cast to_ x = UScalar.ofNatCore m small := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,is,cut]; rfl
/-- The same for a signed number that is not negative. -/
theorem signed_ {from_ : IScalarTy} (x : IScalar from_) (n : Nat) (is : x.val = Int.ofNat n) (small : n < 2^UScalarTy.Usize.numBits) :
    IScalar.hcast .Usize x = UScalar.ofNatCore n small := by
  apply UScalar.eq_of_val_eq
  change (BitVec.ofInt UScalarTy.Usize.numBits x.val).toNat = n
  rw [is,BitVec.toNat_ofInt]
  change ((n : Int) % ((2^UScalarTy.Usize.numBits : Nat) : Int)).toNat = n
  rw [← Int.natCast_emod,Int.toNat_natCast,Nat.mod_eq_of_lt small]
/-- A cast from `usize` to a signed type. -/
theorem to_signed_ (to_ : IScalarTy) (x : Usize) (n : Nat) (is : x.val = n) : UScalar.hcast to_ x = ⟨BitVec.ofNat to_.numBits n⟩ := by
  subst is
  apply congrArg IScalar.mk
  apply BitVec.eq_of_toNat_eq
  change (x.bv.setWidth _).toNat = (BitVec.ofNat _ x.bv.toNat).toNat
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
theorem bits32 : 32 ≤ UScalarTy.Usize.numBits := by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega
theorem whole {n : Nat} (h : n < 2^UScalarTy.Usize.numBits) : n % 2^UScalarTy.Usize.numBits = n := Nat.mod_eq_of_lt h
theorem wide {n : Nat} (h : n < 2^32) : n < 2^UScalarTy.Usize.numBits :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega))

theorem add_ (x y : Usize) (a b n : Nat) (one : x.val = a) (two : y.val = b) (is : a+b = n) (small : n < 2^UScalarTy.Usize.numBits) :
    UScalar.wrapping_add x y = UScalar.ofNatCore n small := by
  apply UScalar.eq_of_val_eq
  change (x.bv+y.bv).toNat = n
  rw [BitVec.toNat_add]
  change (x.val+y.val)%_ = n
  rw [one,two,is]
  exact Nat.mod_eq_of_lt small
theorem mul_ (x y : Usize) (a b n : Nat) (one : x.val = a) (two : y.val = b) (is : a*b = n) (small : n < 2^UScalarTy.Usize.numBits) :
    UScalar.wrapping_mul x y = UScalar.ofNatCore n small := by
  apply UScalar.eq_of_val_eq
  change (x.bv*y.bv).toNat = n
  rw [BitVec.toNat_mul]
  change (x.val*y.val)%_ = n
  rw [one,two,is]
  exact Nat.mod_eq_of_lt small
theorem sub_ (x y : Usize) (a b n : Nat) (one : x.val = a) (two : y.val = b) (is : a = b+n) (small : n < 2^UScalarTy.Usize.numBits) :
    UScalar.wrapping_sub x y = UScalar.ofNatCore n small := by
  apply UScalar.eq_of_val_eq
  change (x.bv-y.bv).toNat = n
  rw [BitVec.toNat_sub]
  have hx : x.bv.toNat = a := one
  have hy : y.bv.toNat = b := two
  have less : y.bv.toNat < 2^UScalarTy.Usize.numBits := y.bv.isLt
  rw [hx,hy]
  rw [hy] at less
  change (2^UScalarTy.Usize.numBits-b+a)%2^UScalarTy.Usize.numBits = n
  rw [show 2^UScalarTy.Usize.numBits-b+a = n+2^UScalarTy.Usize.numBits by omega,Nat.add_mod_right,Nat.mod_eq_of_lt small]

/-! Results that depend on the size of a `usize`. -/
def unknownSub (x y : Usize) : Usize := UScalar.wrapping_sub x y
def unknownShift (x : Usize) (y : U32) : Usize := UScalar.wrapping_shr x y
theorem unknown_sub_ (x y : Usize) : UScalar.wrapping_sub x y = unknownSub x y := rfl
theorem unknown_shift_ (x : Usize) (y : U32) : UScalar.wrapping_shr x y = unknownShift x y := rfl

/-- A shift to the right, which counts modulo the size of a `usize`. -/
theorem shift_ (x : Usize) (y : U32) (a b n : Nat) (one : x.val = a) (two : y.val = b) (few : b < 32) (is : a/2^b = n) (small : n < 2^UScalarTy.Usize.numBits) :
    UScalar.wrapping_shr x y = UScalar.ofNatCore n small := by
  apply UScalar.eq_of_val_eq
  change (x.bv.ushiftRight (y.val % UScalarTy.Usize.numBits)).toNat = n
  rw [two,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le few bits32)]
  change x.val >>> b = n
  rw [one,Nat.shiftRight_eq_div_pow,is]

/-- A difference that is checked. -/
theorem less_ (x y : Usize) (a b n : Nat) (one : x.val = a) (two : y.val = b) (is : a-b = n) (small : n < 2^UScalarTy.Usize.numBits) :
    (⟨BitVec.ofNat _ (x.val-y.val)⟩ : Usize) = ⟨⟨n,small⟩⟩ := by
  have e : x.val-y.val = n := by omega
  rw [e]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt small

/-- A number that was made as a `usize` from a natural number. -/
theorem made_ (n : Nat) (h : n % 2^UScalarTy.Usize.numBits < 2^UScalarTy.Usize.numBits) (small : n < 2^UScalarTy.Usize.numBits) :
    (⟨⟨⟨n % 2^UScalarTy.Usize.numBits,h⟩⟩⟩ : Usize) = UScalar.ofNatCore n small := by
  apply UScalar.eq_of_val_eq
  exact whole small

theorem some_ {α : Type} {m : Result α} {a : α} (h : m = ok a) : Option.ofResult m = some a := by rw [h]; simp [Option.ofResult]
theorem none_ {α : Type} {m : Result α} {e : Aeneas.Std.Error} (h : m = fail e) : Option.ofResult m = none := by rw [h]; simp [Option.ofResult]
theorem yes {α : Type} {c : Prop} [Decidable c] {a b r : α} (h : c) (k : a = r) : (if c then a else b) = r := by rw [ite_eq_left h,k]
theorem no {α : Type} {c : Prop} [Decidable c] {a b r : α} (h : ¬c) (k : b = r) : (if c then a else b) = r := by rw [ite_eq_right h,k]
theorem yes' {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} {r : α} (h : c) (k : a h = r) : (if h : c then a h else b h) = r := by rw [dite_eq_left h,k]
theorem no' {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} {r : α} (h : ¬c) (k : b h = r) : (if h : c then a h else b h) = r := by rw [dite_eq_right h,k]

/-! ## Values -/

/-- What one run knows. -/
class Run where
  /-- The shapes of terms. -/
  shapes : IO.Ref (Std.HashMap ExprStructEq Expr)
  /-- Proofs that values carry, by what they prove. -/
  proofs : IO.Ref (Std.HashMap ExprStructEq Expr)
  /-- What the tactic proved, and what it could not. -/
  known : IO.Ref (Std.HashMap ExprStructEq (Option Expr))
  /-- Lists whose order nobody knows, with the order that they have in the case at hand and the hypothesis that says so. -/
  orders : IO.Ref (List (Expr × Expr × Expr))
  /-- A list whose order stopped the run. -/
  wanted : IO.Ref (Option (Expr × Environment))
  /-- Equations that the run may use, by the function in front, with their statements and proofs. -/
  rules : List (Name × Expr × Expr)

def Run.new (rules : List (Name × Expr × Expr)) : BaseIO Run :=
  return { shapes := ← IO.mkRef {}, proofs := ← IO.mkRef {}, known := ← IO.mkRef {}, orders := ← IO.mkRef [], wanted := ← IO.mkRef none, rules }

/-- What the kernel makes of a closed term. -/
def reduced (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))

/-- Hand on a list whose elements are all in sight. The kernel does that in one go. -/
def force {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => force xs fun ys => k (x :: ys)
def forceN {α β : Type} : {n : Nat} → Aeneas.Data.ListN.ListN α n → (List α → β) → β
  | _, .nil, k => k []
  | _, .cons x xs, k => forceN xs fun ys => k (x :: ys)

inductive Part where | proof | type | value
  deriving Inhabited

/-- The same for every run. -/
initialize parts : IO.Ref (NameMap (Array Part)) ← IO.mkRef {}

/-- Which arguments of a constructor are proofs, and which are types. -/
def partsOf (info : ConstructorVal) : MetaM (Array Part) := do
  if let some p := (← parts.get).find? info.name then return p
  let p ← forallTelescope info.type fun xs _ => xs.mapM fun x => do
    let type ← inferType x
    if ← isProp type then return .proof
    if (← whnf type).isSort then return .type
    return .value
  parts.modify (·.insert info.name p)
  return p

set_option linter.concreteInstances false
variable [Run]

/-- A value with its constructors in sight. What it carries as proofs gets names, so that they don't grow. -/
partial def shape (e : Expr) : MetaM Expr := do
  if let some v := (← Run.shapes.get)[ExprStructEq.mk e]? then return v
  let v ← reduced e
  let v ← if let some n := v.rawNatLit? then pure (mkNatLit n) else if v.isAppOfArity ``Aeneas.Data.ListN.ListN.cons 4 then do
    let #[α,n,_,_] := v.getAppArgs | unreachable!
    let list := mkApp (mkConst ``List [0]) α
    let all ← spine (← reduced (mkAppN (mkConst ``forceN) #[α,list,mkApp (mkConst ``Nat.succ) n,v,mkLambda `l .default list (.bvar 0)]))
    let mut out := mkApp (mkConst ``Aeneas.Data.ListN.ListN.nil [0]) α
    let mut n := 0
    for x in all.reverse do
      out := mkAppN v.getAppFn #[α,mkNatLit n,← shape x,out]
      n := n+1
    pure out
  else if v.isAppOfArity ``List.cons 3 then do
    let α := v.appFn!.appFn!.appArg!
    let list := mkApp (mkConst ``List [0]) α
    let all ← spine (← reduced (mkAppN (mkConst ``force) #[α,list,v,mkLambda `l .default list (.bvar 0)]))
    let all ← all.mapM shape
    pure (all.foldr (fun x l => mkApp2 v.appFn!.appFn! x l) (mkApp (mkConst ``List.nil [0]) α))
  else do
    let fn := v.getAppFn
    let some (.ctorInfo info) := (← getEnv).find? (fn.constName?.getD .anonymous) | pure e
    let kinds ← partsOf info
    let args := v.getAppArgs
    let mut out := args
    let mut type := info.instantiateTypeLevelParams fn.constLevels!
    -- Types of later arguments have earlier ones in them, so go from left to right.
    for i in [0:args.size] do
      let .forallE _ want rest _ := type | break
      if i ≥ info.numParams then
        match kinds[i]! with
        | .proof => out := out.set! i (← named (want.instantiateRev (out.extract 0 i)) args[i]!)
        | .type => pure ()
        | .value => out := out.set! i (← shape args[i]!)
      type := rest
    pure (mkAppN fn out)
  Run.shapes.modify fun m => (m.insert ⟨e⟩ v).insert ⟨v⟩ v
  return v
where
  spine (l : Expr) : MetaM (List Expr) := do
    let mut l := l
    let mut out := []
    while l.isAppOfArity ``List.cons 3 do
      out := l.appFn!.appArg! :: out
      l := l.appArg!
    unless l.isAppOf ``List.nil do throwError "no list:{indentExpr l}"
    return out.reverse
  named (type proof : Expr) : MetaM Expr := do
    if proof.isConst || proof.hasFVar then return proof
    -- Any proof will do.
    if let some p := (← Run.proofs.get)[ExprStructEq.mk type]? then return p
    let p := mkConst (← mkAuxLemma [] type proof)
    Run.proofs.modify (·.insert ⟨type⟩ p)
    return p

/-- A constructor or a number in front. -/
def isValue (env : Environment) (e : Expr) : Bool :=
  e.isLit || e.getAppFn.constName?.any fun n => env.find? n matches some (.ctorInfo _)

/-- A function that is a fixed point, as `loop` is. It has an equation, but its definition says nothing about a call. -/
def isFixed (env : Environment) (f : Name) : Bool :=
  match env.find? f with
  | some (.defnInfo d) => d.value.getUsedConstants.any fun n => n == ``Lean.Order.fix
  | _ => false

/-- What `value` has a rule for. The last two are from ParModel. -/
def stops : List Name := [``Aeneas.Std.bind,``loop,``Result.ok,``Result.fail,``ite,``dite,``Option.ofResult,`bald_par.sort.stable,`bald_par.sort.unstable]

/-- Go on until the head is a step of the program. -/
partial def head (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  if stops.any e.isAppOf then return e
  if e.getAppFn.constName?.any (isFixed (← getEnv)) then return e
  if Run.rules.any fun r => e.isAppOf r.1 then return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e => head e
  | none =>
    if let .proj n i s := e.getAppFn then
      let s' ← withTransparency .all <| whnf s
      if s' != s then return ← head (mkAppN (.proj n i s') e.getAppArgs)
    return e

/-- The same proposition with numbers for all terms that are one. -/
partial def numbers (p : Expr) : MetaM Expr := transform p (pre := fun e => do
  if e.hasLooseBVars || e.isSort || e.isLambda || e.isForall || e.isRawNatLit then return .continue
  if (e.getAppFn.constName?.any fun f => f matches .str _ "read_discriminant") then return .done (← kind e)
  unless (← whnfR (← inferType e)).isConstOf ``Nat do return .continue
  let some n := (← reduced e).rawNatLit? | return .continue
  return .done (mkNatLit n))
where
  /-- The number that stands for a constructor. -/
  kind (e : Expr) : MetaM Expr := do
    let e ← whnfCore e
    if e.isAppOf ``IScalar.ofInt || e.isAppOf ``Isize.ofInt || e.isAppOf ``IScalar.ofIntCore || e.isAppOf ``Isize.ofIntCore then return e
    match ← withTransparency .all (unfoldDefinition? e) with
    | some e' => kind e'
    | none => return e

/-- Prove a proposition with the tactic, or find that it can't. The same few questions come again and again. -/
partial def settle (tac : Syntax) (goal : Expr) : TacticM (Option Expr) := do
  let goal ← numbers goal
  if let some p := (← Run.known.get)[ExprStructEq.mk goal]? then return p
  let p ← ask goal
  let p ← p.mapM fun p => return mkConst (← mkAuxLemma [] goal p)
  Run.known.modify (·.insert ⟨goal⟩ p)
  return p
where ask (goal : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprMVar goal
  let saved ← saveState
  try
    let left ← Tactic.run m.mvarId! (evalTactic tac)
    if left.isEmpty then return some (← instantiateMVars m) else saved.restore; return none
  catch _ => saved.restore; return none

/-- The number `n` in the `usize` with the value `n % 2^numBits`, and the proof beside it. -/
def made? (args : Array Expr) : Option (Expr × Expr) := do
  let #[size,bits] := args | none
  unless size.isConstOf ``UScalarTy.Usize && bits.isAppOfArity ``BitVec.ofFin 2 do none
  let fin := bits.appArg!
  unless fin.isAppOfArity ``Fin.mk 3 do none
  let val := fin.appFn!.appArg!
  unless val.isAppOfArity ``HMod.hMod 6 && val.appFn!.appArg!.rawNatLit?.isSome do none
  return (val.appFn!.appArg!,fin.appArg!)

/-- An operation whose result depends on the size of a `usize`: which one, and what it works on. -/
def sized? (e : Expr) : Option (Name × Array Expr) := do
  let args := e.getAppArgs
  let fn ← e.getAppFn.constName?
  if fn == ``UScalar.cast then
    return ← if args.size == 3 && (args[0]!.isConstOf ``UScalarTy.Usize || args[1]!.isConstOf ``UScalarTy.Usize) then some (fn,args) else none
  -- The checked difference has the numbers in it.
  if fn == ``UScalar.mk then
    if let some (n,h) := made? args then return (``made_,#[n,h])
    if args.size != 2 || !args[0]!.isConstOf ``UScalarTy.Usize || !args[1]!.isAppOfArity ``BitVec.ofNat 2 then none
    let d := args[1]!.appArg!
    if !d.isAppOfArity ``HSub.hSub 6 then none
    let number := fun (e : Expr) => if e.isAppOfArity ``UScalar.val 2 then some e.appArg! else none
    return (``less_,#[← number d.appFn!.appArg!,← number d.appArg!])
  if fn == ``UScalar.hcast then
    return ← if args.size == 3 && args[0]!.isConstOf ``UScalarTy.Usize then some (fn,args) else none
  if fn == ``IScalar.hcast then
    return ← if args.size == 3 && args[1]!.isConstOf ``UScalarTy.Usize then some (fn,args) else none
  -- `FromUsizeU16.from` is a cast too.
  if let .str (.str _ kind) "from" := fn then
    if args.size == 1 && kind.startsWith "FromUsize" then
      let from_ ← match (kind.drop 9).toString with
        | "U8" => some ``UScalarTy.U8
        | "U16" => some ``UScalarTy.U16
        | "U32" => some ``UScalarTy.U32
        | "Usize" => some ``UScalarTy.Usize
        | _ => none
      return (``UScalar.cast,#[mkConst from_,mkConst ``UScalarTy.Usize,args[0]!])
  let rule ← match fn with
    | .str _ "wrapping_add" => some ``add_
    | .str _ "wrapping_sub" => some ``sub_
    | .str _ "wrapping_mul" => some ``mul_
    | .str _ "wrapping_shr" => some ``shift_
    | _ => none
  let last := args.extract (args.size-2) args.size
  if fn.getPrefix.getString! == "Usize" && args.size == 2 then return (rule,last)
  if fn.getPrefix.getString! == "UScalar" && args.size == 3 && args[0]!.isConstOf ``UScalarTy.Usize then return (rule,last)
  none

/-- The list `l` in `(ties l).val`. -/
def ordered? (e : Expr) : Option Expr :=
  let inner := match e with
    | .proj ``Subtype 0 s => some s
    | _ => if e.isAppOfArity ``Subtype.val 3 then some e.appArg! else none
  inner.bind fun s => if s.isAppOfArity ``core.slice.Slice.ties 2 then some s.appArg! else none

/-! ## Runs -/

/-- A term without operations that depend on the size of a `usize`, and a proof that it is the same. -/
partial def uncast (e : Expr) : MetaM (Expr × Option Expr) := do
  let replace (c target q : Expr) : MetaM (Expr × Option Expr) := do
    let q ← mkExpectedTypeHint q (← mkEq c target)
    let turn ← withLocalDeclD `z (← inferType c) fun z => mkLambdaFVars #[z] (e.replace fun s => if s == c then some z else none)
    let step ← mkCongrArg turn q
    let (r,rest) ← uncast (mkApp turn target).headBeta
    match rest with
    | none => return (r,some step)
    | some rest => return (r,some (← mkEqTrans step rest))
  if let some c := e.find? fun s => !s.hasLooseBVars && (ordered? s).isSome then
    let some l := ordered? c | unreachable!
    let l ← shape l
    let some (_,order,h) := (← Run.orders.get).find? (·.1 == l) | Run.wanted.set (some (l,← getEnv)); throwError "The order of a map is not known."
    return ← replace c order h
  let some c := e.find? fun s => !s.hasLooseBVars && (sized? s).isSome | return (e,none)
  let some (rule,args) := sized? c | unreachable!
  let number (type x : Expr) : MetaM (Expr × Expr) := do
    let val := mkApp2 (mkConst ``UScalar.val) type x
    let some n := (← reduced val).rawNatLit? | throwError "no number:{indentExpr x}"
    return (mkNatLit n,← mkExpectedTypeHint (← mkEqRefl (mkNatLit n)) (← mkEq val (mkNatLit n)))
  let bound (type n : Expr) : MetaM Expr := do
    let below (m : Expr) := mkAppM ``LT.lt #[n,m]
    let two := mkNatLit 2
    if type.isConstOf ``UScalarTy.Usize then mkAppM ``wide #[← mkDecideProof (← below (← mkAppM ``HPow.hPow #[two,mkNatLit 32]))]
    else mkDecideProof (← below (← mkAppM ``HPow.hPow #[two,← mkAppM ``UScalarTy.numBits #[type]]))
  let aside (p : Expr) : MetaM Expr := return mkConst (← mkAuxLemma [] (← instantiateMVars (← inferType p)) p)
  -- First what it works on.
  let mut inner := none
  for x in if rule == ``made_ then #[] else args do
    if let (x',some p) ← uncast x then inner := some (x,x',p); break
  let (target,q) ← match inner with
    | some (x,x',p) =>
      let turn ← withLocalDeclD `z (← inferType x) fun z => mkLambdaFVars #[z] (c.replace fun s => if s == x then some z else none)
      pure (c.replace fun s => if s == x then some x' else none,← mkCongrArg turn p)
    | none =>
      let q ← if rule == ``UScalar.cast then do
          let #[from_,to_,x] := args | unreachable!
          let (n,is) ← number from_ x
          if to_.isConstOf ``UScalarTy.Usize then
            let small ← aside (← bound to_ n)
            pure (mkAppN (mkConst ``cast_) #[from_,to_,x,n,n,is,small,← aside (← mkAppM ``whole #[small])])
          else do
            let rest ← mkAppM ``HMod.hMod #[n,← mkAppM ``HPow.hPow #[mkNatLit 2,← mkAppM ``UScalarTy.numBits #[to_]]]
            let some m := (← reduced rest).rawNatLit? | throwError "no number:{indentExpr rest}"
            let m := mkNatLit m
            pure (mkAppN (mkConst ``cast_) #[from_,to_,x,n,m,is,← aside (← bound to_ m),← aside (← mkDecideProof (← mkEq rest m))])
        else if rule == ``made_ then do
          let #[n,h] := args | unreachable!
          pure (mkAppN (mkConst ``made_) #[n,h,← aside (← bound (mkConst ``UScalarTy.Usize) n)])
        else if rule == ``UScalar.hcast then do
          let #[from_,to_,x] := args | unreachable!
          let (n,is) ← number from_ x
          pure (mkAppN (mkConst ``to_signed_) #[to_,x,n,is])
        else if rule == ``IScalar.hcast then do
          let #[from_,to_,x] := args | unreachable!
          let val := mkApp2 (mkConst ``IScalar.val) from_ x
          let some n := (← reduced (mkApp (mkConst ``Int.toNat) val)).rawNatLit? | throwError "no number:{indentExpr x}"
          let n := mkNatLit n
          let whole := mkApp (mkConst ``Int.ofNat) n
          let below ← reduced (mkApp (mkConst ``Int.toNat) (mkApp (mkConst ``Int.neg) val))
          unless below.rawNatLit? == some 0 do throwError "a negative number has no fixed value as a usize:{indentExpr x}"
          pure (mkAppN (mkConst ``signed_) #[from_,x,n,← mkExpectedTypeHint (← mkEqRefl whole) (← mkEq val whole),← aside (← bound to_ n)])
        else if rule == ``shift_ then do
          let #[x,y] := args | unreachable!
          let (a,one) ← number (mkConst ``UScalarTy.Usize) x
          let (b,two) ← number (mkConst ``UScalarTy.U32) y
          let some a' := a.nat? | unreachable!
          let some b' := b.nat? | unreachable!
          if b' ≥ 32 then pure (mkApp2 (mkConst ``unknown_shift_) x y) else
          let n := mkNatLit (a'/2^b')
          let few ← mkDecideProof (← mkAppM ``LT.lt #[b,mkNatLit 32])
          let is ← mkDecideProof (← mkEq (← mkAppM ``HDiv.hDiv #[a,← mkAppM ``HPow.hPow #[mkNatLit 2,b]]) n)
          pure (mkAppN (mkConst rule) #[x,y,a,b,n,one,two,← aside few,← aside is,← aside (← bound (mkConst ``UScalarTy.Usize) n)])
        else do
          let #[x,y] := args | unreachable!
          let size := mkConst ``UScalarTy.Usize
          let (a,one) ← number size x
          let (b,two) ← number size y
          let some a' := a.nat? | unreachable!
          let some b' := b.nat? | unreachable!
          -- A branch that isn't taken can have this.
          if rule == ``sub_ && a' < b' then pure (mkApp2 (mkConst ``unknown_sub_) x y) else
          let n := if rule == ``add_ then a'+b' else if rule == ``mul_ then a'*b' else a'-b'
          let is ← if rule == ``sub_ then mkEq a (← mkAppM ``HAdd.hAdd #[b,mkNatLit n]) else if rule == ``less_ then mkEq (← mkAppM ``HSub.hSub #[a,b]) (mkNatLit n) else mkEq (← mkAppM (if rule == ``add_ then ``HAdd.hAdd else ``HMul.hMul) #[a,b]) (mkNatLit n)
          pure (mkAppN (mkConst rule) #[x,y,a,b,mkNatLit n,one,two,← aside (← mkDecideProof is),← aside (← bound size (mkNatLit n))])
      let some (_,_,v) := (← instantiateMVars (← inferType q)).eq? | unreachable!
      pure (v,q)
  replace c target q

/-- The elements of a list. -/
partial def elements (l : Expr) : MetaM (List Expr) := do
  let l ← reduced l
  if l.isAppOf ``List.cons then return (← shape l.appFn!.appArg!) :: (← elements l.appArg!) else return []

/-- What an equation says of `h`, if it is about it. The kernel decides its hypotheses. -/
def ruled (h type proof : Expr) : MetaM (Option (Expr × Expr)) := do
  if !type.isForall then
    let some (_,call,gives) := type.eq? | return none
    return if ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) h call) then some (gives,proof) else none
  let (vars,_,type) ← forallMetaTelescope type
  let some (_,call,gives) := type.eq? | return none
  unless ← isDefEq call h do return none
  for v in vars do
    unless ← v.mvarId!.isAssigned do v.mvarId!.assign (← mkDecideProof (← instantiateMVars (← v.mvarId!.getType)))
  return some (← instantiateMVars gives,← instantiateMVars (mkAppN proof vars))

/-- The value of a program, and a proof of it. -/
partial def value (tac : Syntax) (e : Expr) : TacticM (Expr × Expr) := do
  let e ← instantiateMVars e
  if let (e',some p) ← uncast e then
    let (r,q) ← value tac e'
    return (r,← mkEqTrans (← mkExpectedTypeHint p (← mkEq e e')) q)
  let h ← head e
  let args := h.getAppArgs
  let lift (r : Expr × Expr) : MetaM (Expr × Expr) := do return (r.1,← mkExpectedTypeHint r.2 (← mkEq e r.1))
  if Run.rules.any fun r => h.isAppOf r.1 then
    for (f,type,proof) in Run.rules do
      unless h.isAppOf f do continue
      if let some (gives,p) ← ruled h type proof then
        let (r,q) ← value tac gives
        return ← lift (r,← mkEqTrans (← mkExpectedTypeHint p (← mkEq h gives)) q)
    let some h ← withTransparency .all (unfoldDefinition? h) | throwError "The run needs another equation for{indentExpr h}"
    return ← lift (← value tac h)
  match h.getAppFn.constName? with
  | some ``Result.ok =>
    if let (h',some p) ← uncast h then
      let (r,q) ← value tac h'
      return ← lift (r,← mkEqTrans (← mkExpectedTypeHint p (← mkEq h h')) q)
    let v := mkApp h.appFn! (← shape h.appArg!)
    return (v,← mkExpectedTypeHint (← mkEqRefl v) (← mkEq e v))
  | some ``Result.fail => return (h,← mkExpectedTypeHint (← mkEqRefl h) (← mkEq e h))
  | some ``Aeneas.Std.bind =>
    let f := args[3]!
    let (a,p) ← value tac args[2]!
    if a.isAppOf ``Result.ok then
      let (r,q) ← value tac (mkApp f a.appArg!).headBeta
      lift (r,← mkAppOptM ``step #[none,none,none,f,a.appArg!,none,p,q])
    else
      let q ← mkAppOptM ``stop #[none,none,none,f,none,p]
      let some (_,_,r) := (← inferType q).eq? | unreachable!
      lift (r,q)
  | some ``loop =>
    let body := args[2]!
    let (a,p) ← value tac (mkApp body args[3]!).headBeta
    unless a.isAppOf ``Result.ok do throwError "the loop fails{indentExpr a}"
    let c := a.appArg!
    if c.isAppOf ``ControlFlow.cont then
      let (r,q) ← value tac (mkAppN h.getAppFn #[args[0]!,args[1]!,body,c.appArg!])
      lift (r,← mkAppOptM ``more #[none,none,body,args[3]!,c.appArg!,none,p,q])
    else
      lift (mkApp (mkApp (mkConst ``Result.ok [Level.zero]) args[1]!) c.appArg!,← mkAppOptM ``last #[none,none,body,args[3]!,c.appArg!,p])
  | some ``ite | some ``dite =>
    let dep := h.isAppOf ``dite
    let c := args[1]!
    let d ← reduced (mkApp2 (mkConst ``Decidable.decide) c args[2]!)
    let known (b : Name) (f : Name) := mkApp3 (mkConst f) c args[2]! (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst b))
    let settled ← match d.constName? with
      | some ``Bool.true => pure (some (true,known ``Bool.true ``of_decide_eq_true))
      | some ``Bool.false => pure (some (false,known ``Bool.false ``of_decide_eq_false))
      | _ => match ← settle tac c with
        | some p => pure (some (true,p))
        | none => pure ((← settle tac (mkNot c)).map (false,·))
    match settled with
    | some (yes,p) =>
      let branch := args[if yes then 3 else 4]!
      let (r,q) ← value tac (if dep then (mkApp branch p).headBeta else branch)
      -- `p` can speak of the same condition with numbers in it.
      let p ← mkExpectedTypeHint p (if yes then c else mkNot c)
      let rule := if yes then (if dep then ``yes' else ``Evaluate.yes) else if dep then ``no' else ``Evaluate.no
      lift (r,← mkAppOptM rule #[none,c,args[2]!,args[3]!,args[4]!,none,p,q])
    | none => throwError "Neither this nor its opposite is clear:{indentExpr c}"
  | some ``Option.ofResult =>
    let (a,p) ← value tac args[1]!
    if a.isAppOf ``Result.ok then lift (← mkAppM ``Option.some #[a.appArg!],← mkAppM ``some_ #[p])
    else lift (← mkAppOptM ``Option.none #[args[0]!],← mkAppM ``none_ #[p])
  | some `bald_par.sort.stable | some `bald_par.sort.unstable =>
    -- Run all comparisons, for `EvaluateSorts.stable_ok`.
    let type := args[0]!
    let cmp := args[1]!
    let items ← elements (← mkAppM ``Aeneas.Std.Slice.val #[args[2]!])
    let list ← mkListLit type items
    let orders := mkApp (mkConst ``List [0]) (mkConst ``Ordering)
    let mut table : Expr := mkConst ``True.intro
    let mut rows := #[]
    for x in items.reverse do
      let mut row : Expr := mkConst ``True.intro
      let mut os := []
      for y in items.reverse do
        let (o,p) ← value tac (mkApp2 cmp x y).headBeta
        let last := os.isEmpty
        os := o.appArg! :: os
        let rest ← if last then pure (mkConst ``True) else inferType row
        row := mkApp4 (mkConst ``And.intro) (← inferType p) rest p row
      let r ← mkListLit (mkConst ``Ordering) os
      let rest ← if rows.isEmpty then pure (mkConst ``True) else inferType table
      table := mkApp4 (mkConst ``And.intro) (← inferType row) rest row table
      rows := #[r] ++ rows
    let t ← mkListLit orders rows.toList
    let runs ← mkExpectedTypeHint table (mkAppN (mkConst `EvaluateSorts.Table) #[type,cmp,list,list,t])
    let is ← mkExpectedTypeHint (← mkEqRefl list) (← mkEq (← mkAppM ``Aeneas.Std.Slice.val #[args[2]!]) list)
    let lawful ← mkDecideProof (mkApp2 (mkConst `EvaluateSorts.Lawful) t (mkNatLit items.length))
    let p ← mkAppOptM (if h.isAppOf `bald_par.sort.stable then `EvaluateSorts.stable_ok else `EvaluateSorts.unstable_ok) #[none,none,none,none,is,t,runs,lawful]
    let some (_,_,r) := (← inferType p).eq? | unreachable!
    let v := mkApp r.appFn! (← shape r.appArg!)
    lift (v,← mkExpectedTypeHint p (← mkEq h v))
  | _ =>
    if let some info ← matchMatcherApp? h then
      -- What it looks at comes first.
      for i in [0:info.discrs.size] do
        let d := info.discrs[i]!
        if isValue (← getEnv) d then continue
        let (d',p) ← value tac d
        let out (z : Expr) := {info with discrs := info.discrs.set! i z}.toExpr
        let turn ← withLocalDeclD `z (← inferType d) fun z => mkLambdaFVars #[z] (out z)
        let (r,q) ← value tac (out d')
        return ← lift (r,← mkEqTrans (← mkCongrArg turn p) q)
    if isValue (← getEnv) h then
      let v ← shape h
      return (v,← mkExpectedTypeHint (← mkEqRefl v) (← mkEq e v))
    if let some f := h.getAppFn.constName? then
      if isFixed (← getEnv) f then
        let some rule ← getUnfoldEqnFor? f (nonRec := true) | throwError "no equation for {f}"
        let p := mkAppN (mkConst rule h.getAppFn.constLevels!) args
        let some (_,_,turn) := (← instantiateMVars (← inferType p)).eq? | throwError "no equation{indentExpr p}"
        let (r,q) ← value tac turn
        return ← lift (r,← mkEqTrans p q)
    throwError "stuck at{indentExpr h}"

/-- The same for a program that goes through maps, whose result must not depend on the order. -/
partial def result (tac : Syntax) (e : Expr) : TacticM (Expr × Expr) := do
  try
    Run.wanted.set none
    value tac e
  catch problem =>
    let some (l,env) ← Run.wanted.get | throw problem
    -- The names in `l` are from there.
    setEnv env
    let type := (← inferType l).appArg!
    let mut cases := []
    for x in ← elements (← mkAppM ``List.permutations' #[l]) do
      let there ← mkEq (← mkAppM ``Subtype.val #[← mkAppM ``core.slice.Slice.ties #[l]]) x
      cases := (← withLocalDeclD `h there fun h => do
        let before ← Run.orders.get
        Run.orders.set ((l,x,h) :: before)
        try
          let (v,p) ← result tac e
          return (v,there,← mkLambdaFVars #[h] p)
        finally Run.orders.set before) :: cases
    let some (v,_,_) := cases.head? | throw problem
    let goal ← mkEq e v
    let mut proof := mkConst ``True.intro
    let mut all := mkConst ``True
    for (v',there,p) in cases do
      unless v' == v do throwError "The result depends on the order of{indentExpr l}"
      let one ← mkArrow there goal
      proof := mkApp4 (mkConst ``And.intro) one all p proof
      all := mkApp2 (mkConst ``And) one all
    return (v,mkAppN (mkConst `EvaluateSorts.all_orders) #[type,l,goal,proof])

/-- What settles comparisons with the size of a `usize`. -/
def sizes : MetaM Syntax := `(tacticSeq| first | scalar_tac | (simp; scalar_tac) | exact Nat.lt_of_lt_of_le (m := 32) (by decide) bits32)

/-- Prove `m = ok ?y` by running `m`, for as long as that takes. -/
elab "run_ok" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_,m,r) := (← instantiateMVars (← goal.getType)).eq? | throwError "no equation"
  have := ← Run.new []
  let (v,p) ← withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) (result (← sizes) m)
  unless ← isDefEq r v do throwError "The result is{indentExpr v}"
  goal.assign p
  replaceMainGoal []

/-- `run_def t : f x` runs `f x`, with the equations behind `using` for calls that the kernel can't run. They can have variables, and hypotheses that it can decide. It defines what comes out as `t`, or what is in it for `.Ok t`
and `some t`, and proves the equation as `t_run`. -/
syntax (docComment)? "run_def " ident " : " term (" using " term,+)? : command
elab_rules : command
  | `($[$doc]? run_def $title : $t $[using $given,*]?) => Command.liftTermElabM do
  let m ← Term.elabTermAndSynthesize t none
  let m ← instantiateMVars m
  let rules ← (given.map (·.getElems.toList)).getD [] |>.mapM fun (given : TSyntax `term) => do
    let p ← instantiateMVars (← Term.elabTermAndSynthesize given none)
    let type ← instantiateMVars (← inferType p)
    let some f ← forallTelescope type fun _ e => return (e.eq?.map (·.2.1.getAppFn)).bind (·.constName?) | throwError "no equation for a function:{indentExpr type}"
    return (f,type,p)
  have := ← Run.new rules
  let goal ← mkFreshExprMVar (mkConst ``True)
  let ((v,p),_) ← withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) <| (result (← sizes) m).run {elaborator := .anonymous} |>.run {goals := [goal.mvarId!]}
  unless v.isAppOf ``Result.ok do throwError "This does not return:{indentExpr v}"
  let v := v.appArg!
  let inner := v.isAppOf `Aeneas.Std.core.result.Result.Ok || v.isAppOf ``Option.some
  let x := if inner then v.appArg! else v
  let full := (← getCurrNamespace) ++ title.getId
  addAndCompile <| .defnDecl {«name» := full, levelParams := [], type := ← inferType x, value := x, hints := .abbrev, safety := .safe}
  let named := if inner then mkApp v.appFn! (mkConst full) else mkConst full
  addDecl <| .thmDecl {«name» := full.appendAfter "_run", levelParams := [], type := ← mkEq m (← mkAppM ``Result.ok #[named]), value := p}
  if let some doc := doc then addDocString full (mkNullNode) doc
  Term.addTermInfo' title (mkConst full) (isBinder := true)

/-- The bytes of an ASCII text. -/
def ascii (s : String) : List U8 := s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩
/-- The same as a vector. -/
def text (s : String) (h : (ascii s).length ≤ 255 := by decide) : alloc.vec.Vec U8 := .from (ascii s) (by scalar_tac)

end Evaluate
