import DriverTwicePairBind

/-! Exercise the refusal boundary with concrete Calls for direct regular
objects. The suffix is inert. Only opening through binding is modeled. -/
namespace LinkReference.Equivalence.DriverTwicePair.Model
open LinkEvaluate CoreLink DriverGnuDomain DriverGnuDomain.Clash LinkRoutes
open DriverRouteEvidence.Witness (args o1)
open DriverPositiveExample
open SystemExample (b read_b)
open LinkShared (second)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def types : Between :=
  ⟨Unit,List String,String × ByteArray,SystemLink.ObjectFile,Unit,Rows,Unit,String → Walk,
    String → Walk,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

def parse (raw : String × ByteArray) :=
  (SystemLink.ObjectFile.read raw.1 raw.2).toOption

/-- Read paths in argv order and retain occurrences. With no groups to
discard, each file contributes its entire regular summary. -/
def stages (allow : Bool) : Calls types.types where
  openInputs _ xs := if xs.take 6 = argv true [] then some ((),xs.drop 6) else none
  select fs _ paths := paths.mapM fun p => (fs.read p).map (p,·)
  parse := parse
  comdat _ _ := some ()
  globals _ us := some (rows us)
  edges _ _ := some ()
  winners _ _ _ rs := walk allow rs
  bind _ us _ w := if clean (rows us) w then some w else none
  overlaps _ _ _ := false
  markEarly _ _ _ _ _ := ()
  drain _ _ := ()
  finishMarks _ _ _ _ _ := some fun _ _ => true
  collect _ _ _ _ _ := some fun _ _ => true
  collects _ := false
  kept _ _ _ := true
  classify _ _ _ := some ()
  undefined _ _ _ _ := some ()
  bin _ _ _ _ := some ()
  references _ _ _ _ := some ()
  scan _ _ _ _ _ _ := some ()
  place _ _ _ _ _ := some ()
  shape _ _ _ _ _ _ := some ()
  frames _ _ _ _ _ := some ()
  assign _ _ _ _ _ := some ()
  first := ()
  next _ _ _ _ _ := none
  count _ := 0
  sizes _ := []
  sections _ := ()
  extent _ _ _ _ _ := some 0
  contents _ _ _ _ _ := some ⟨[],[]⟩
  dynamic _ _ _ _ _ := some []
  unwind _ _ _ _ _ := some []
  tables _ _ _ _ _ := some []
  headers _ _ _ _ _ := some []
  identify _ bs := some bs

/-- Rewrite selection before reducing the parser, so checking the batch
uses the two reader equalities without decoding either object again. -/
private theorem objectsOfReads {allow fs bytes x}
    (selected : Ideal.raw (stages allow) fs args = some [("a.o",bytes),("b.o",second)])
    (read : SystemLink.ObjectFile.read "a.o" bytes = .ok x) :
    Ideal.objects (stages allow) fs args = some [x,b] := by
  simp only [Ideal.objects,selected,Option.bind_eq_bind]
  change [("a.o",bytes),("b.o",second)].mapM parse = some [x,b]
  simp only [List.mapM_cons,parse,read,read_b]
  rfl

theorem parsed (allow : Bool) : Ideal.objects (stages allow) files args = some [a,b] :=
  objectsOfReads rfl read_a

theorem pc_parsed : Ideal.objects (stages o1.multiple) PC.files args = some [PC.a,b] :=
  objectsOfReads rfl PC.read_a

theorem checked {allow fs us} (h : Ideal.objects (stages allow) fs args = some us) :
    Ideal.binding (stages allow) fs args =
      if clean (rows us) (walk allow (rows us)) then some (walk allow (rows us)) else none := by
  have cmd : Ideal.command (stages allow) fs args = some ((),["a.o","b.o"]) := by rfl
  simp only [Ideal.binding,Ideal.winners,Ideal.dropped,Ideal.shards,cmd,h,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

theorem rejected : Ideal.binding (stages o1.multiple) files args = none := by
  rw [checked (parsed _),observed,ordinary.2.2.2.2]; rfl

theorem refused : (driven (stages o1.multiple)).link files args = none := by
  apply driven_refused _ (fun u => (u.summary {}).offers.toList)
  · intro us h
    cases (parsed _).symm.trans h
    rfl
  · intro x xs _ us
    change (if clean (rows us) (walk o1.multiple (rows us)) then
      some (walk o1.multiple (rows us)) else none).isSome = true →
      clean (rows us) (walk o1.multiple (rows us)) = true
    split <;> simp_all

evaluated callerOffers : List (Offer SystemLink.Claim) := (PC.a.summary {}).offers.toList

theorem callerRows : rows [PC.a,b] =
    [[⟨"_start",1,.regular false⟩],[⟨"f",1,.regular false⟩]] := by
  simp only [rows,List.map_cons,List.map_nil,callerOffers_is,pair_offers.2]
  rfl

/-- Same bytes with duplicates permitted, then the ordinary strict
command with just the first object changed to the PC32 caller. -/
theorem controls :
    Ideal.binding (stages true) files args = some (walk true (rows [a,b])) ∧
    Domain PC.files args ∧
    Ideal.binding (stages o1.multiple) PC.files args =
      some (walk o1.multiple (rows [PC.a,b])) ∧
    walk o1.multiple (rows [PC.a,b]) "f" = ⟨.strong,some (1,1),false⟩ := by
  refine ⟨?_,pc,?_,?_⟩
  · rw [checked (parsed _),observed]; rfl
  · rw [checked pc_parsed,ordinary.2.2.2.2,callerRows]; rfl
  · rw [ordinary.2.2.2.2,callerRows]; rfl

#print axioms parsed
#print axioms rejected
#print axioms refused
#print axioms controls
end LinkReference.Equivalence.DriverTwicePair.Model
