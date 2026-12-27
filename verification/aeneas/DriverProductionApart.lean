import DriverProductionApartRooms
import BaldStageFields

/-! Geometric ownership at the final static calls. Job data need not be
correct encodings. Writes may overlap within one job, as with copying a
section and patching it in place. -/
open Aeneas Aeneas.Std
namespace DriverProductionApart
open DriverWriters DriverWriters.Separation LinkRoutes
open BaldStage (Zone inputZone frameZone)
variable {σ τ F : Type} [bald_output_apply_types.Foreign σ] [bald_layout_builtin_order.Foreign τ]
  {x : Output} {z : Nat} {r : Run x σ τ F}

/-- An input byte from the placement table. Both a whole part and a divided
entry use the same lookup, even when entries have been merged. -/
theorem Run.part (r : Run x σ τ F) (h : x.Located z) {p : LinkObjects.Part}
    (mem : p ∈ r.g.parts r.t) (init : p.zeroFill = false) (plain : ¬BaldStage.IsNote r.m p.block.id)
    {i : Nat} (lt : i < p.size) :
    inputZone x.sections (x.atEnd z)
      ((LinkPlan.atId (r.g.layout (x.atEnd 0) r.t) p.block.id).file + i) := by
  have fits : BaldStage.Fits x.sections r.g (r.g.cut r.t).parts p := by
    by_cases div : r.g.divided p.block.id
    · exact r.merged.fits p mem div
    · exact r.arranged.fits p mem div
  obtain ⟨o,get,inside,_,_,info⟩ := fits.inside
  have pos : 0 < p.size := by omega
  have stored : o.sh_type.val ≠ 8 := fun e => Bool.false_ne_true (init.symm.trans ((info pos).2.mpr e))
  have alloc := (fits.memory o get).1
  obtain ⟨v,after⟩ : ∃ v, (x.atEnd z).outputs[(r.g.place p.block.id).1]? = some v :=
    ⟨_,List.getElem?_eq_getElem (by rw [h.sited.same.1]; exact (List.getElem?_eq_some_iff.mp get).1)⟩
  obtain ⟨flags,ty,grows,_⟩ := h.sited.same.2 _ o v get after
  have bits : v.flags.val &&& 2 ≠ 0 := by
    have e := Nat.and_two_pow o.flags.val 1
    simp only [Nat.reducePow] at e
    rw [flags,e,alloc]; decide
  obtain ⟨frames,metadata,note⟩ := r.arranged.generated p mem pos
  have lookup : (x.atEnd 0).outputs[(r.g.place p.block.id).1]? = some v := after
  rw [BaldStage.at_part r.merged mem,BaldStage.Plan.base,lookup]
  simp only [LinkReference.coordinate,ite_eq_right (Nat.ne_of_gt pos)]
  exact ⟨_,frames,fun e => plain (note e),metadata,v,after,by rw [ty]; exact stored,bits,by omega,by omega⟩

/-- A byte of a job described by section and local offset. These are source
coordinates, independent of the other jobs and of the loaded file end. -/
inductive Source (r : Run x σ τ F) : Group → Nat → Prop where
  | part {p : LinkObjects.Part} {i : Nat} (mem : p ∈ r.g.parts r.t) (init : p.zeroFill = false)
      (plain : ¬BaldStage.IsNote r.m p.block.id) (lt : i < p.size) :
      Source r .inputs ((LinkPlan.atId (r.g.layout (x.atEnd 0) r.t) p.block.id).file + i)
  | unloaded {s j i} (at_ : FilePlaces.At (LoadStage.over DefaultCalls.filed x.last) x.order.slice j s)
      (off : ¬FilePlaces.Loaded s) (lt : i < FilePlaces.room s) :
      Source r .inputs (FilePlaces.pos s + i)
  | loaded {k i} (byte : Zone (x.atEnd 0) k i) : Source r (group x.sections k) i

/-- Local bounds on a whole piece suffice for all its emitted stores. -/
theorem partStores {p : LinkObjects.Part} {b : ByteArray} {start : Nat}
    (mem : p ∈ r.g.parts r.t) (init : p.zeroFill = false) (plain : ¬BaldStage.IsNote r.m p.block.id)
    (fit : start + b.size ≤ p.size) {w}
    (m : w ∈ stores [((LinkPlan.atId (r.g.layout (x.atEnd 0) r.t) p.block.id).file + start,b)]) :
    Source r .inputs w.1 := by
  obtain ⟨q,one,lo,hi⟩ := DriverWriters.range m
  obtain rfl := List.mem_singleton.mp one
  let base := (LinkPlan.atId (r.g.layout (x.atEnd 0) r.t) p.block.id).file
  change base + start ≤ w.1 at lo
  change w.1 < base + start + b.size at hi
  have eq : w.1 = base + (w.1 - base) := by omega
  rw [eq]
  exact .part mem init plain (by omega)

theorem Source.owns {g i n} (h : x.Located z) (src : Source r g i) :
    (x.plan z n).Room g i ∨ g = .inputs ∧ z ≤ i ∧ i < x.dataEnd := by
  cases src with
  | part mem init plain lt => exact .inl (h.rooms.inputs _ (r.part h mem init plain lt))
  | unloaded at_ off lt =>
    have := h.unloaded at_ off
    exact .inr ⟨rfl,by omega,by omega⟩
  | loaded byte => exact .inl (h.room byte)

/-- Correspondence at the five writer returns. A local store may be
repeated or omitted. Only the static dynamic job must be empty. -/
structure Writes (r : Run x σ τ F) (t : Tail) (n : Nat) (one : Content) (two three four five : Stores) : Prop where
  directory : Directory t x.base n
  inputs : ∀ w ∈ one.inputs, Source r .inputs w.1
  dynamic : two = []
  frames : ∀ w ∈ three, Source r .frames w.1
  notes : ∀ w ∈ one.notes, Source r .notes w.1
  tables : ∀ w ∈ four, ∃ q ∈ t.pieces x.base, ∃ i < q.2.size, w.1 = q.1 + i
  headers : ∀ w ∈ five, w.1 < 64 ∨ ∃ j < x.rows.val.length, ∃ i < 56, w.1 = 64 + 56*j + i

variable {t : Tail} {n : Nat} {one : Content} {two three four five : Stores}

theorem Writes.facts (w : Writes r t n one two three four five) (h : x.Located z) :
    (x.plan z n).Facts (groups one two three four five) := by
  have ok := (h.geometry w.directory).2.2
  have sorted := ok.sorted
  have le : x.dataEnd ≤ x.base := by unfold Output.base; omega
  let p := x.plan z n
  have loaded {g i} (src : Source r g i) (ne : g ≠ .inputs) : p.Room g i :=
    (src.owns h).resolve_right fun bad => ne bad.1
  have inputs : ∀ y ∈ one.inputs, p.input y.1 := by
    intro y m
    rcases (w.inputs y m).owns (n := n) h with room | ⟨_,low,high⟩
    · exact .inl room
    · exact .inr ⟨low,Nat.lt_of_lt_of_le high le⟩
  have frames := fun y m => loaded (w.frames y m) (by decide)
  have notes := fun y m => loaded (w.notes y m) (by decide)
  have tables : ∀ y ∈ four, p.base ≤ y.1 ∧ y.1 < p.size := by
    intro y m
    obtain ⟨q,mem,i,lt,eq⟩ := w.tables y m
    have := w.directory.inside (by simp [Output.base]) q mem
    change x.base ≤ y.1 ∧ y.1 < n
    omega
  have headers : ∀ y ∈ five, y.1 < p.front := by
    intro y m
    change y.1 < 64 + 56 * (x.rows.val.map LayoutHeaders.shown).length
    rw [List.length_map]
    rcases w.headers y m with lo | ⟨j,lt,i,hi,eq⟩ <;> omega
  have empty := w.dynamic
  subst two
  refine ⟨ok,?_,preserves_of_mem inputs,fun _ _ _ => rfl,preserves_of_mem frames,
    preserves_of_mem ?_,fun y m => Plan.bounds ok (notes y m),fun y m => (tables y m).1,headers⟩
  · change ∀ g, ∀ y ∈ groups one [] three four five g, y.1 < p.size
    change p.front ≤ p.image.finish ∧ p.image.finish ≤ p.base ∧ p.base ≤ p.size at sorted
    intro g y m
    cases g with
    | inputs =>
      rcases inputs y m with room | tail
      · have bound : y.1 < p.image.finish := (Plan.bounds ok room).2
        omega
      · omega
    | dynamic => cases m
    | frames =>
      have bound : y.1 < p.image.finish := (Plan.bounds ok (frames y m)).2
      omega
    | notes =>
      have bound : y.1 < p.image.finish := (Plan.bounds ok (notes y m)).2
      omega
    | tables => exact (tables y m).2
    | headers => have := headers y m; omega
  · intro y m
    change y ∈ one.notes ++ four ++ five at m
    rcases List.mem_append.mp m with rest | head
    · rcases List.mem_append.mp rest with note | table
      · exact .inr (.inl (notes y note))
      · exact .inr (.inr (Nat.le_trans sorted.2.1 (tables y table).1))
    · exact .inl (headers y head)

/-- The same intermediate end gives the static stage rooms and all six
ownership facts. No reference success, map call or scheduler premise. -/
theorem Writes.ownership (w : Writes r t n one two three four five) :
    ∃ z, x.Located z ∧ Rooms (x.plan z n) x.sections (x.atEnd z) ∧
      (x.plan z n).Facts (groups one two three four five) := by
  obtain ⟨z,h⟩ := r.located
  exact ⟨z,h,h.rooms,w.facts h⟩

/-- A representable directory at the aligned split rules out the wrap
case of the actual callee, including in the unchecked build. -/
theorem Writes.aligned (w : Writes r t n one two three four five) :
    x.dataEnd + 7 < 2^64 ∧ ∃ split_, bald_layout_segments.bald_arithmetic.align_up_pow2
      x.addresses.file 8#u64 = .ok split_ ∧ split_.val = x.base := by
  have size := w.directory.size_eq (u := 0) (by simp [Output.base])
  have small := w.directory.small
  have fit : x.dataEnd + 7 < 2^64 := by
    unfold Output.base at size
    omega
  exact ⟨fit,split x.addresses.file fit⟩

variable {T : Types} {c : Calls T} {files : T.Files} {args : T.Args}
  {output : Program T → T.Sections → T.Addresses → Option Output}

/-- The outstanding caller correspondence, restricted to the last successful
calls. The projection reads the same output for all jobs of this layout. -/
def Reached (σ τ F : Type) [bald_output_apply_types.Foreign σ] [bald_layout_builtin_order.Foreign τ]
    (c : Calls T) (files : T.Files) (args : T.Args)
    (output : Program T → T.Sections → T.Addresses → Option Output) : Prop :=
  ∀ p o a one two three four five, Stage.inputs c files args = some p → Stage.arrange c p = some o →
    Stage.assign c p = some a → c.contents p.settings p.files p.binding o a = some one →
    c.dynamic p.settings p.files p.binding o a = some two → c.unwind p.settings p.files p.binding o a = some three →
    c.tables p.settings p.files p.binding o a = some four → c.headers p.settings p.files p.binding o a = some five →
    ∃ x, ∃ r : Run x σ τ F, ∃ t n, output p o a = some x ∧ Writes r t n one two three four five

theorem reachedOwnership (reached : Reached σ τ F c files args output)
    {p o a} (hp : Stage.inputs c files args = some p) (ho : Stage.arrange c p = some o)
    (ha : Stage.assign c p = some a) (h1 : c.contents p.settings p.files p.binding o a = some one)
    (h2 : c.dynamic p.settings p.files p.binding o a = some two)
    (h3 : c.unwind p.settings p.files p.binding o a = some three)
    (h4 : c.tables p.settings p.files p.binding o a = some four)
    (h5 : c.headers p.settings p.files p.binding o a = some five) :
    ∃ x z n split_, output p o a = some x ∧ x.Located z ∧
      bald_layout_segments.bald_arithmetic.align_up_pow2 x.addresses.file 8#u64 = .ok split_ ∧
      split_.val = x.base ∧ Rooms (x.plan z n) x.sections (x.atEnd z) ∧
      (x.plan z n).Facts (groups one two three four five) := by
  obtain ⟨_,_,_,_,out,w⟩ := reached p o a one two three four five hp ho ha h1 h2 h3 h4 h5
  obtain ⟨_,loc,rooms,facts⟩ := w.ownership
  obtain ⟨_,call,eq⟩ := w.aligned.2
  exact ⟨_,_,_,_,out,loc,call,eq,rooms,facts⟩

/-- The apart field alone, with no assumption on earlier rounds. -/
theorem apart (reached : Reached σ τ F c files args output) :
    ∀ p o a one two three four five, Stage.inputs c files args = some p → Stage.arrange c p = some o →
      Stage.assign c p = some a → c.contents p.settings p.files p.binding o a = some one →
      c.dynamic p.settings p.files p.binding o a = some two → c.unwind p.settings p.files p.binding o a = some three →
      c.tables p.settings p.files p.binding o a = some four → c.headers p.settings p.files p.binding o a = some five →
      Apart [one.inputs,two,three,one.notes,four,five] := by
  apply DriverWriters.apart
  intro p o a one two three four five hp ho ha h1 h2 h3 h4 h5
  obtain ⟨_,_,_,_,-,-,-,-,-,facts⟩ := reachedOwnership reached hp ho ha h1 h2 h3 h4 h5
  exact ⟨_,facts⟩

#print axioms Writes.aligned
#print axioms reachedOwnership
#print axioms Run.part
#print axioms partStores
#print axioms Source.owns
#print axioms Writes.facts
#print axioms Writes.ownership
#print axioms apart
end DriverProductionApart
