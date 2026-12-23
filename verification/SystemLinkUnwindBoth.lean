import SystemLinkHandlerProofs

/-! Unwind two files of one command side by side. Each has compared equal to the plan, and each
has every frame description, exception table and class of the inputs. Then an unwinder and the C++
and Rust runtimes do the same in both. -/
namespace SystemLink.Unwinding
open Relr.Elf
open Relr.Dynamic.Runtime (Call)
open LinkReference (Name)
open LinkReference.Dynamic.RuntimeCompare.Unwind.Search (dispatch)
open LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality (Phase run)

variable {x : Image} {one two : ByteArray}

/-- The table and the graph mean the same class by a name. -/
def Single {m : Atoms x} (g : Graph m) (d : Described m) : Prop :=
  ∀ e ∈ d.handler, ∀ k ∈ e.known.toOption, ∀ t ∈ k.types, ∀ c ∈ g.classes, named x c.key = named x t.2.2 → c.key = t.2.2

instance {m : Atoms x} (g : Graph m) (d) : Decidable (Single g d) := by unfold Single; infer_instance

structure SameUnwind (x : Image) (one two : ByteArray) (folding : Option Compare.Folding) where
  first : Compare.Agreement x one none
  second : Compare.Agreement x two folding
  atoms : Atoms x
  frames : List (Described atoms)
  /-- These are all frame descriptions of the plan. -/
  all : described atoms = .ok frames
  left : Unwound atoms frames first
  right : Unwound atoms frames second
  classes : Graph atoms
  here : classes.In left.sight
  there : classes.In right.sight
  single : ∀ d ∈ frames, Single classes d

def sameUnwind (x : Image) (one two : ByteArray) (freedom : Compare.Freedom) : Result (SameUnwind x one two freedom.folds) := do
  let first ← Compare.run x one
  let second ← Compare.run x two freedom
  let m := Atoms.of x
  match all : described m with
  | .error e => throw e
  | .ok ds =>
    let left ← unwound m ds first
    let right ← unwound m ds second
    let g ← graph fun p => (left.sight.place p).isSome && (right.sight.place p).isSome
    let here ← g.find left.sight
    let there ← g.find right.sight
    let single ← CoreLink.need _ "two classes of one name"
    return ⟨first,second,m,ds,all,left,right,g,here.down,there.down,single.down⟩

variable {f : Option Compare.Folding} (u : SameUnwind x one two f)

/-- Stop both programs at any instruction of a function that both have. The unwinder finds the record
in each, and both records give the same rule for the caller's registers. If the function has an
exception table, then for each thrown C++ type both runtimes find the same handler, landing pad or
cleanup, and in each phase of a panic the Rust routine gives the same reply. The files can be at
any address and can have bound any functions. -/
theorem SameUnwind.stops {d : Described u.atoms} (live : d ∈ u.frames) {c e : Nat} (left : u.left.sight.place d.code = some c)
    (right : u.right.sight.place d.code = some e) {off : Nat} (inside : off < d.recipe.span) (k l : View.Loader) (before after : List Call) :
    ∃ w z, d.At u.left.sight c w ∧ d.At u.right.sight e z ∧
      Unwind.lookup u.left.sight.table (c+off) = (c,w.at_) ∧ Unwind.lookup u.right.sight.table (e+off) = (e,z.at_) ∧
      (∃ row, loadedRule (u.left.sight.mem k before) w.at_ d.recipe.first off = some row ∧
        loadedRule (u.right.sight.mem l after) z.at_ d.recipe.first off = some row) ∧
      ∀ h ∈ d.handler, ∀ n ∈ h.known.toOption,
        (∀ src : Name, dispatch n.source (controlBytes n w (u.left.sight.mem k before) k.bias) (u.classes.entries u.left.sight) src off =
          dispatch n.source (controlBytes n z (u.right.sight.mem l after) l.bias) (u.classes.entries u.right.sight) src off) ∧
        ∀ phase : Phase, run n.source (controlBytes n w (u.left.sight.mem k before) k.bias) off phase =
          run n.source (controlBytes n z (u.right.sight.mem l after) l.bias) off phase := by
  obtain ⟨w,z,one,two⟩ := matched u.left u.right live left right
  obtain ⟨found,found',row⟩ := rulesAt one two inside k l before after
  exact ⟨w,z,one,two,found,found',row,fun h some_ n known =>
    ⟨fun src => sameHandler u.classes one two some_ known k l before after src off,
      fun phase => samePanic one two some_ known k l before after off phase⟩⟩

/-- Every exception table leads to the same routine and types in both, by the address that each loader
has for them. -/
theorem SameUnwind.handlers {here there : Key → Nat} {d : Described u.atoms} (live : d ∈ u.frames) {c e : Nat} (left : u.left.sight.place d.code = some c)
    (right : u.right.sight.place d.code = some e) (k l : View.Loader) (ok : u.left.sight.Meets k here) (ok' : u.right.sight.Meets l there)
    (before after : List Call) {o : Routine u.atoms d.atom d.recipe} (owner : o ∈ d.routine) {h : Handler u.atoms d.atom d.recipe}
    (some_ : h ∈ d.handler) {n : Known u.atoms h.table d.recipe.span} (known : n ∈ h.known.toOption) :
    ∃ w z a a', Installed u.left.sight k before here o h w a n ∧ Installed u.right.sight l after there o h z a' n := by
  obtain ⟨w,z,one,two⟩ := matched u.left u.right live left right
  obtain ⟨a,a',i,j⟩ := compared one two ok ok' before after owner some_ known
  exact ⟨w,z,a,a',i,j⟩

/-- Both have the same classes, and conversions between them take the same path. -/
theorem SameUnwind.conversions (src name : Name) :
    (LinkReference.Dynamic.Rtti.conversion (u.classes.entries u.left.sight) src name).map (Option.map LinkReference.Dynamic.RuntimeCompare.Unwind.route) =
      (LinkReference.Dynamic.Rtti.conversion (u.classes.entries u.right.sight) src name).map (Option.map LinkReference.Dynamic.RuntimeCompare.Unwind.route) :=
  sameConversion u.classes _ _ src name

end SystemLink.Unwinding
