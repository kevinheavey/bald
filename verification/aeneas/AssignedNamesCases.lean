import ResolveAssign

/-! The number that a new name gets, and what --defsym and -u store for it. -/
open Aeneas Aeneas.Std Result bald_resolve_assign
namespace AssignedNamesCases

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit

/-- A table that never finds a name. -/
instance : Calls Unit where
  function0 _ := ok ()
  function1 _ := ok 0#u64
  function2 _ _ := ok 0#u64
  function3 a n := ok (n,a)
  function4 _ _ _ _ _ := ok none
  function5 t _ _ _ _ := ok t
  function6 _ _ := fail .panic

/-- The number and the count of globals after one name is added to one other. -/
def NewName : Option (Nat × Nat) :=
  match (do
      let g ← bald_resolve_types.Global.undefined (σ := Unit) (Slice.new Std.U8)
      let gs ← alloc.vec.Vec.push (alloc.vec.Vec.new _) g
      bald_resolve_types.intern_extra ⟨alloc.vec.Vec.new _,none⟩ gs () (Slice.new Std.U8) : Result _).match with
  | .ok (id,gs,_) => some ((show Std.U32 from id).val,gs.val.length)
  | _ => none

/-- The value and size that --defsym stores for a name. -/
def DefinedNumber : Option (Nat × Nat) :=
  match (do
      let zero ← bald_input_types.SymbolValue.resolved 0#u64
      let values ← alloc.vec.Vec.push (alloc.vec.Vec.new _) zero
      define_numbers (σ := Unit) () ⟨alloc.vec.Vec.new _,none⟩ (alloc.vec.Vec.new _) values ()
        (Slice.from [("a",5#u64)] (by scalar_tac)) : Result _).match with
  | .ok (_,gs,_,_) => match (gs.val.map fun g => g.def : List bald_resolve_types.Definition) with
    | [.Absolute value size _ _] => some (value.val,size.val)
    | _ => none
  | _ => none

/-- How -u marks a new name. -/
def MarkedName : Option (List Nat) :=
  match (force_name (σ := Unit) () ⟨alloc.vec.Vec.new _,none⟩ (alloc.vec.Vec.new _) () (Slice.new Std.U8)).match with
  | .ok (_,gs,_) => some (gs.val.map (·.strong.val))
  | _ => none

/-- Nothing but the steps that every link has. -/
def alone : order.Others (σ := Unit) Unit where
  target_bounds s sh gs ids := ok (sh,gs,s,ids)
  before_numbers s a sh gs v := ok (a,sh,gs,s,v)
  before_forced s a sh gs v := ok (a,sh,gs,s,v)
  after_forced s a sh gs v := ok (a,sh,gs,s,v)
  bind s sh gs v := ok (sh,gs,s,v)
  «alias» s sh gs v _ := ok (sh,gs,s,v)

/-- Which globals the linker defines itself: GNU ld's three bounds, but not a name that -u adds. -/
def SettledNames : Option (List Bool) :=
  match (order.settle (σ := Unit) alone () ⟨alloc.vec.Vec.new _,none⟩ (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ()
      ⟨true,Slice.new _,Slice.from [alloc.vec.Vec.new Std.U8] (by scalar_tac)⟩ ()).match with
  | .ok (_,_,gs,_,_) => some (gs.val.map fun g => match g.def with | .LinkerDefined => true | _ => false)
  | _ => none

/-- The visibilities of these names. -/
def SettledSights : Option (List Nat) :=
  match (order.settle (σ := Unit) alone () ⟨alloc.vec.Vec.new _,none⟩ (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ()
      ⟨true,Slice.new _,Slice.from [alloc.vec.Vec.new Std.U8] (by scalar_tac)⟩ ()).match with
  | .ok (_,_,gs,_,_) => some (gs.val.map (·.visibility.val))
  | _ => none

end AssignedNamesCases
