import SystemLinkClassProofs
import LinkReferenceDynamicSearchProofs
import LinkReferenceDynamicRustPersonalityProofs

/-! What the C++ and Rust personality routines decide in a file that compares equal to a plan.
They read the exception table through the loaded frame, so the results hold for the memory of the
running program, at any load address and after any sequence of first calls. Two files of one plan
lead to the same decisions, with the same landing pads counted from the start of the function. -/
namespace SystemLink.Unwinding
open Relr.Elf
open Relr.Store (File)
open Relr.Dynamic.PltX86 (rip)
open Relr.Dynamic.Runtime (Call)
open LinkReference (Name)
open LinkReference.Dynamic (Cxx.imported)
open LinkReference.Dynamic.Rtti (conversion Match Observed walk)
open LinkReference.Dynamic.RuntimeCompare.Unwind.Search (dispatch matchesType)

variable {x : Image} {m : Atoms x} {b : ByteArray} {s : Sight m b} {l : View.Loader} {history : List Call}
  {address : Key → Nat} {d : Described m} {code : Nat} {w : Where} {o : Routine m d.atom d.recipe} {e : Handler m d.atom d.recipe}
  {k : Known m e.table d.recipe.span} {off pad index : Nat} {src name : Name}

/-- The exception table as a routine reads it, starting from the pointer in the frame record. -/
def controlBytes (k : Known m e.table d.recipe.span) (w : Where) (mem : File) (bias : Nat) : List Nat :=
  k.source.loaded (rip (bias+(w.at_+e.field)) (peek 4 mem (w.at_+e.field))-bias) mem

theorem controls (h : d.At s code w) (some_ : e ∈ d.handler) (known : k ∈ e.known.toOption) :
    controlBytes k w (s.mem l history) l.bias = k.source.data := by
  obtain ⟨a,_,leads,tables⟩ := h.handler e some_
  unfold controlBytes
  rw [leads.loaded,Nat.add_sub_cancel_left]
  exact (tables k known).loadedTable.1

/-- If the search finds a typed handler, the type is an entry of the table, it accepts the thrown
type, and the landing pad is inside the function. -/
theorem picked (h : d.At s code w) (some_ : e ∈ d.handler) (known : k ∈ e.known.toOption) {ds : List LinkReference.Dynamic.Rtti.Entry}
    (pick : dispatch k.source (controlBytes k w (s.mem l history) l.bias) ds src off = some (.handler pad index (some name))) :
    0 < pad ∧ pad < d.recipe.span ∧ matchesType ds src name = some true ∧ ∃ t ∈ k.types, t.1 = index ∧ named x t.2.2 = name := by
  rw [controls h some_ known] at pick
  obtain ⟨cxx,_,_,hit,ok⟩ := LinkReference.Dynamic.RuntimeCompare.Unwind.Search.dispatched k.valid pick
  obtain ⟨_,pos,bound,_,_,_,_,_,_,_,kind⟩ := LinkReference.Dynamic.RuntimeCompare.Unwind.Search.handler k.valid cxx hit ok
  rcases kind with ⟨a,entry,idx,same,matched⟩ | ⟨never,_⟩
  · cases same
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp entry
    exact ⟨pos,bound,matched,t,mem,idx,rfl⟩
  · cases never

/-- For a type of the C++ library, the table leads to the descriptor that the loader finds, by the
name, library and version of the inputs, or to the program's copy of it. -/
theorem pickedImport (h : d.At s code w) (ok : s.Meets l address) (some_ : e ∈ d.handler) (known : k ∈ e.known.toOption)
    {ds : List LinkReference.Dynamic.Rtti.Entry}
    (pick : dispatch k.source (controlBytes k w (s.mem l history) l.bias) ds src off = some (.handler pad index (some name))) :
    ∃ a, s.place e.table = some a ∧ ∃ t ∈ k.types, t.1 = index ∧ named x t.2.2 = name ∧
      indirect (s.mem l history) l.bias (a+(k.payload.length-4*t.1)) = address t.2.2 % 2^64 ∧
      ∃ slot, s.place t.2.1 = some slot ∧ s.Points slot t.2.2 0 := by
  obtain ⟨_,_,_,t,mem,idx,same⟩ := picked h some_ known pick
  obtain ⟨a,place,_,tables⟩ := h.handler e some_
  have table := tables k known
  obtain ⟨slot,at_,_,points⟩ := table.2 t mem
  exact ⟨a,place,t,mem,idx,same,table.loadedType ok mem,slot,at_,points⟩

/-- For a class of the inputs, the thrown class has a public and unambiguous conversion to it, and
the descriptors in memory lead along it to the base of the thrown object. `single` says that the
table and the graph mean the same class by a name. -/
theorem pickedClass {g : Graph m} (h : d.At s code w) (ok : s.Meets l address) (all : g.In s) (chosen : Chosen g s l.bias address)
    (owner : o ∈ d.routine) (some_ : e ∈ d.handler) (known : k ∈ e.known.toOption) (user : Cxx.imported name = false)
    (single : ∀ t ∈ k.types, ∀ c ∈ g.classes, named x c.key = named x t.2.2 → c.key = t.2.2)
    (pick : dispatch k.source (controlBytes k w (s.mem l history) l.bias) (g.entries s) src off = some (.handler pad index (some name))) :
    ∃ a, s.place e.table = some a ∧ ∃ t ∈ k.types, t.1 = index ∧ named x t.2.2 = name ∧
      ∃ path, Match (g.entries s) ⟨src,[]⟩ name path ∧ ∀ object obj out, Observed object path.hops obj out →
        ∃ c ∈ g.entries s, c.name = src ∧
          walk (s.mem l history) object l.bias (indirect (s.mem l history) l.bias (a+(k.payload.length-4*t.1))) path.hops
            ((l.bias+c.address) % 2^64) obj = some out := by
  obtain ⟨_,_,test,t,mem,idx,same⟩ := picked h some_ known pick
  have localSrc : Cxx.imported src = false := by
    cases imp : Cxx.imported src with
    | false => rfl
    | true => simp [matchesType,imp,user] at test
  obtain ⟨path,route,matchOk⟩ := LinkReference.Dynamic.RuntimeCompare.Unwind.Search.userMatch localSrc test
  obtain ⟨a,place,installed⟩ := h.loadedHandler (history := history) ok owner some_ known
  obtain ⟨entry,he,target⟩ := matchOk.1.target
  obtain ⟨c,live,rfl⟩ := List.mem_map.mp he
  have key := single t mem c live (target.trans (matchOk.2.1.trans same.symm))
  refine ⟨a,place,t,mem,idx,same,path,matchOk,?_⟩
  intro object obj out seen
  exact catchObject installed all ok chosen mem live key (by rw [key,same]; exact route) seen

/-- When the Rust routine installs a landing pad, it is inside the same function and the one of the call
site that covers the instruction. -/
theorem panicPad (h : d.At s code w) (some_ : e ∈ d.handler) (known : k ∈ e.known.toOption)
    {phase : LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality.Phase}
    (ok : LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality.run k.source (controlBytes k w (s.mem l history) l.bias) off phase =
      some (.install pad)) :
    let start := l.bias+code
    start < start+pad ∧ start+pad < start+d.recipe.span ∧ ∃ site, callSite k.table off = some site ∧ site.pad = pad := by
  rw [controls h some_ known] at ok
  obtain ⟨pos,bound,site⟩ := LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality.landing k.valid ok
  change pad < d.recipe.span at bound
  exact ⟨Nat.lt_add_of_pos_right pos,Nat.add_lt_add_left bound _,site⟩

/-! ## Two files of one plan -/

variable {one two : ByteArray} {s : Sight m one} {t : Sight m two} {c e' : Nat} {z : Where}

/-- The search for a handler does not depend on where a file puts the classes. -/
theorem placement (g : Graph m) (s : Sight m one) (t : Sight m two) (a : Lsda) (src : Name) (data : List Nat) (off : Nat) :
    dispatch a data (g.entries s) src off = dispatch a data (g.entries t) src off := by
  have present := congrArg Option.isSome (sameConversion g s t src src)
  simp only [Option.isSome_map] at present
  have eq : matchesType (g.entries s) src = matchesType (g.entries t) src := by
    funext dst
    have h := congrArg (Option.map Option.isSome) (sameConversion g s t src dst)
    simp only [Option.map_map,Function.comp_def,Option.isSome_map] at h
    unfold matchesType
    rw [h]
  unfold dispatch
  rw [present,eq]

/-- For each thrown type and each instruction, both programs find the same handler and landing pad,
run the same cleanup, or go on to the caller. -/
theorem sameHandler (g : Graph m) (left : d.At s c w) (right : d.At t e' z) (some_ : e ∈ d.handler) (known : k ∈ e.known.toOption)
    (i j : View.Loader) (before after : List Call) (src : Name) (off : Nat) :
    dispatch k.source (controlBytes k w (s.mem i before) i.bias) (g.entries s) src off =
      dispatch k.source (controlBytes k z (t.mem j after) j.bias) (g.entries t) src off := by
  rw [controls left some_ known,controls right some_ known]
  exact placement g s t k.source src k.source.data off

/-- The Rust routine answers the same in both. -/
theorem samePanic (left : d.At s c w) (right : d.At t e' z) (some_ : e ∈ d.handler) (known : k ∈ e.known.toOption)
    (i j : View.Loader) (before after : List Call) (off : Nat) (phase : LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality.Phase) :
    LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality.run k.source (controlBytes k w (s.mem i before) i.bias) off phase =
      LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality.run k.source (controlBytes k z (t.mem j after) j.bias) off phase := by
  rw [controls left some_ known,controls right some_ known]

end SystemLink.Unwinding
