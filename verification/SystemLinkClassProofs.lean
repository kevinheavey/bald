import SystemLinkClasses
import SystemLinkUnwindProofs
import LinkReferenceDynamicCatchPlacement
import LinkReferenceDynamicCatchCompare

/-! The class descriptors in memory, in any file that compares equal to a plan. Their graph is the
one of the inputs, so a C++ runtime comes to the same decision about a conversion in every such
file and follows it to the same base of the thrown object. -/
namespace SystemLink.Unwinding
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call)
open LinkReference (Name)
open LinkReference.Dynamic.Rtti (Base Pointers pointer shape conversion Observed ObjectPath Path walk adjust Placed)
open LinkReference.Dynamic.RuntimeCompare.Unwind (route conversionSame)

variable {x : Image} {m : Atoms x} {b : ByteArray} {s : Sight m b} {l : View.Loader} {history : List Call}
  {address : Key → Nat} {g : Graph m}

/-- Descriptors as memory has them. -/
def pointers (s : Sight m b) (mem : File) (bias : Nat) : Pointers where
  relative p v := peek 8 mem p = (bias+v) % 2^64
  absolute p i a := s.view.word b p = some (.found i a)
  constant p v := peek 8 mem p = v

/-- The loader has chosen the file's own classes. This is always so for a program, as it comes
first in the search. For a library it says that no other module replaces them. -/
def Chosen (g : Graph m) (s : Sight m b) (bias : Nat) (address : Key → Nat) : Prop :=
  ∀ c ∈ g.classes, address c.key = bias+(c.entry s).address ∧ address c.label = bias+(c.entry s).text

theorem Chosen.of_own (all : g.In s) (ok : s.Meets l address)
    (own : ∀ c ∈ g.classes, x.plan.dynamic c.key = false ∧ x.plan.dynamic c.label = false) : Chosen g s l.bias address := by
  intro c live
  obtain ⟨a,t,at_⟩ := all c live
  obtain ⟨key,label⟩ := own c live
  refine ⟨ok.own _ _ key ?_,ok.own _ _ label ?_⟩
  · simp [Sight.home,c.placed.1,at_.place.1,Class.entry]
  · simp [Sight.home,c.placed.2,at_.place.2,Class.entry]

/-- Classes are known by name. -/
theorem Graph.same (g : Graph m) {c d : Class m} (hc : c ∈ g.classes) (hd : d ∈ g.classes) (name : named x c.key = named x d.key) : c = d := by
  have unique := g.unique
  revert hc hd unique
  generalize g.classes = cs
  induction cs with
  | nil => simp
  | cons e cs ih =>
    intro hc hd unique
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at unique
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · exact absurd name.symm (unique.1 d hd')
    · exact absurd name (unique.1 c hc')
    · exact ih hc' hd' unique.2

theorem Stays.loaded {a n : Nat} (h : Stays s a n) : peek 8 (s.mem l history) a = n := by
  obtain ⟨p,off,quiet,eq⟩ := h
  rw [← eq]
  exact Sight.Still.word (i := 0) ⟨off,quiet⟩ (Nat.le_refl _)

/-- A descriptor in memory starts with the vtable that the loader finds for its kind, and names
its class. -/
theorem ClassAt.loadedClass {c : Class m} {a t : Nat} (h : ClassAt s c a t) (ok : s.Meets l address) :
    let mem := s.mem l history
    peek 8 mem a = (address c.vtable+16) % 2^64 ∧ peek 8 mem (a+8) = address c.label % 2^64 ∧
      read mem t (spelled x c.key).length = spelled x c.key := by
  have one := h.vtable.loaded (history := history) ok
  have two := h.label.loaded (history := history) ok
  obtain ⟨p,off,quiet,eq⟩ := h.text
  refine ⟨by omega,by omega,?_⟩
  exact (Sight.Still.part (i := 0) ⟨off,quiet⟩ (Nat.le_of_eq (Nat.zero_add _))).trans eq

/-- The bytes at an address up to the first zero. -/
def nameAt (mem : File) (a n : Nat) : Name := (read mem a n).takeWhile (· != 0)

/-- The bytes that a descriptor points to are the rest of its symbol's name, with every template argument. -/
theorem ClassAt.loadedName {c : Class m} {a t : Nat} (h : ClassAt s c a t) :
    letters "_ZTI" ++ nameAt (s.mem l history) t (spelled x c.key).length = named x c.key := by
  obtain ⟨p,off,quiet,eq⟩ := h.text
  unfold nameAt
  have whole : read (s.mem l history) t (spelled x c.key).length = spelled x c.key :=
    (Sight.Still.part (i := 0) ⟨off,quiet⟩ (Nat.le_of_eq (Nat.zero_add _))).trans eq
  rw [whole,spelled,List.takeWhile_append_of_pos (fun n hn => by
    have : n ≠ 0 := fun z => c.spelling.2 (z ▸ List.mem_of_mem_drop hn)
    simpa using this)]
  simp only [List.takeWhile_cons,bne_self_eq_false,Bool.false_eq_true,ite_false,List.append_nil,← c.spelling.1]
  exact List.take_append_drop 4 _

/-- In two files, wherever they are loaded, two descriptors have the same name exactly if they are the same class. -/
theorem sameType {two : ByteArray} {t : Sight m two} {k : View.Loader} {after : List Call} {c d : Class m} {a e u v : Nat}
    (left : ClassAt s c a u) (right : ClassAt t d e v) (one : c ∈ g.classes) (other : d ∈ g.classes) :
    nameAt (s.mem l history) u (spelled x c.key).length = nameAt (t.mem k after) v (spelled x d.key).length ↔ c = d := by
  constructor
  · intro same
    refine g.same one other ?_
    rw [← left.loadedName (l := l) (history := history),← right.loadedName (l := k) (history := after),same]
  · rintro rfl
    refine List.append_cancel_left (as := letters "_ZTI") ?_
    rw [left.loadedName,right.loadedName]

/-- Everything needed to walk the graph of classes in memory. -/
theorem loadedClasses (all : g.In s) (ok : s.Meets l address) (chosen : Chosen g s l.bias address) :
    LinkReference.Dynamic.Rtti.Loaded (g.entries s) (pointers s (s.mem l history) l.bias) (s.mem l history) l.bias := by
  refine ⟨?_,?_,fun h => h,fun h => h⟩
  · intro d live
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp live
    obtain ⟨a,t,at_⟩ := all c mem
    have here : (c.entry s).address = a := by simp [Class.entry,at_.place.1]
    refine ⟨fun big => ⟨?_,(c.header big).1⟩,?_⟩
    · have := (at_.header big).loaded (l := l) (history := history)
      rw [← here] at this
      simpa [pointers,Class.entry,Class.parents] using this
    · rintro ⟨i,e⟩ edge
      obtain ⟨lt,eq⟩ := List.mem_indexed edge
      have lt' : i < c.bases.length := by simpa [Class.entry,Class.parents] using lt
      obtain ⟨b,hb,name,_,layout⟩ := c.rows i (List.mem_range.mpr lt')
      obtain ⟨b',hb',points,word⟩ := at_.rows i (List.mem_range.mpr lt')
      cases Option.some.inj (hb.symm.trans hb')
      have same : e = b.1 := by
        have hb := (List.getElem?_eq_some_iff.mp hb).choose_spec
        rw [eq]
        simp [Class.entry,Class.parents,hb]
      subst same
      have form : (c.entry s).form = shape (c.bases.map (·.1)) := rfl
      have slot : (c.entry s).slot i = a+pointer c.form i := by
        unfold LinkReference.Dynamic.Rtti.Entry.slot
        rw [here]
        rfl
      constructor
      · obtain ⟨d,dl,key⟩ := g.closed c mem b (List.mem_of_getElem? hb)
        refine ⟨d.entry s,List.mem_map_of_mem dl,by simp [Class.entry,key,name],?_⟩
        have value := points.loaded (history := history) ok
        rw [← key,(chosen d dl).1] at value
        simp only [pointers,slot]
        omega
      · rw [form]
        split at layout <;> rename_i f
        · simpa [f] using layout
        · have := (word f).loaded (l := l) (history := history)
          simp only [beq_iff_eq,f,ite_false,pointers,slot]
          exact ⟨this,layout.2⟩
  · intro d e hd he same
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨c',hc',rfl⟩ := List.mem_map.mp he
    rw [g.same hc hc' same]

/-! ## Handlers for classes -/

section Handler
variable {d : Described m} {w : Where} {o : Routine m d.atom d.recipe} {e : Handler m d.atom d.recipe} {k : Known m e.table d.recipe.span}
  {a : Nat} {t : Nat × InputPlace × Key} {c : Class m}

/-- The type of a handler for one of these classes is the descriptor itself. -/
theorem Installed.class_ (h : Installed s l history address o e w a k) (chosen : Chosen g s l.bias address) (typed : t ∈ k.types)
    (live : c ∈ g.classes) (key : c.key = t.2.2) :
    indirect (s.mem l history) l.bias (a+(k.payload.length-4*t.1)) = (l.bias+(c.entry s).address) % 2^64 := by
  rw [h.type t typed,← key,(chosen c live).1]

variable {from_ to : LinkReference.Dynamic.Rtti.Entry} {hops : List (LinkReference.Dynamic.Rtti.Entry × Nat)}

private theorem reached (g : Graph m) (live : c ∈ g.classes) (mem : to ∈ g.entries s) (same : to.name = named x c.key) :
    to.address = (c.entry s).address := by
  obtain ⟨c',hc',rfl⟩ := List.mem_map.mp mem
  rw [g.same hc' live same]

/-- From the thrown class, the pointers in memory lead to the class of the handler by any public
path of fixed bases, with the sum of their offsets. -/
theorem handlerPath (h : Installed s l history address o e w a k) (all : g.In s) (ok : s.Meets l address)
    (chosen : Chosen g s l.bias address) (typed : t ∈ k.types) (live : c ∈ g.classes) (key : c.key = t.2.2)
    {n : Nat} (path : Path (g.entries s) from_ hops to n) (name : to.name = named x c.key) :
    adjust (s.mem l history) l.bias (indirect (s.mem l history) l.bias (a+(k.payload.length-4*t.1))) hops
      ((l.bias+from_.address) % 2^64) = some n := by
  rw [h.class_ chosen typed live key,← reached g live path.live.2 name]
  exact (loadedClasses all ok chosen).basePath path

/-- The same for virtual bases, whose places the thrown object gives. `object` is memory with that
object, which another module can have made. -/
theorem virtualHandler (h : Installed s l history address o e w a k) (all : g.In s) (ok : s.Meets l address)
    (chosen : Chosen g s l.bias address) (typed : t ∈ k.types) (live : c ∈ g.classes) (key : c.key = t.2.2)
    {object : File} {obj out : Nat} (path : ObjectPath (g.entries s) object from_ obj hops to out) (name : to.name = named x c.key) :
    walk (s.mem l history) object l.bias (indirect (s.mem l history) l.bias (a+(k.payload.length-4*t.1))) hops
      ((l.bias+from_.address) % 2^64) obj = some out := by
  rw [h.class_ chosen typed live key,← reached g live path.live.2 name]
  exact (loadedClasses all ok chosen).objectPath path

/-- The handler receives the base that the search for a conversion has chosen. -/
theorem catchObject (h : Installed s l history address o e w a k) (all : g.In s) (ok : s.Meets l address)
    (chosen : Chosen g s l.bias address) (typed : t ∈ k.types) (live : c ∈ g.classes) (key : c.key = t.2.2)
    {src : Name} {pick : LinkReference.Dynamic.Rtti.Candidate} {object : File} {obj out : Nat}
    (choice : conversion (g.entries s) src (named x c.key) = some (some pick)) (seen : Observed object pick.hops obj out) :
    ∃ d ∈ g.entries s, d.name = src ∧
      walk (s.mem l history) object l.bias (indirect (s.mem l history) l.bias (a+(k.payload.length-4*t.1))) pick.hops
        ((l.bias+d.address) % 2^64) obj = some out := by
  obtain ⟨d,_,root,target,path⟩ := LinkReference.Dynamic.Rtti.chosenPath choice seen
  exact ⟨d,path.live.1,root,virtualHandler h all ok chosen typed live key path target⟩

end Handler

/-! ## The search for a conversion -/

/-- Each search ends with an answer, and it finds a base exactly if there is one that the language
allows: public, and the only one of its type. -/
theorem completeSearch (g : Graph m) (s : Sight m b) {c : Class m} (live : c ∈ g.classes) (name : Name) :
    ∃ result, conversion (g.entries s) (named x c.key) name = some result ∧
      (result.isSome ↔ ∃ pick, LinkReference.Dynamic.Rtti.Match (g.entries s) ⟨named x c.key,[]⟩ name pick) :=
  LinkReference.Dynamic.Rtti.completeSearch (d := c.node) g.valid (List.mem_map_of_mem live)
    (Placed.of (by simp [Graph.entries,Class.entry,Class.node])) name

variable {one two : ByteArray} {s : Sight m one} {t : Sight m two}

/-- Both files have the same classes with the same bases and flags. -/
theorem sameClasses (g : Graph m) (s : Sight m one) (t : Sight m two) :
    (g.entries s).map LinkReference.Dynamic.RuntimeCompare.Unwind.shape = (g.entries t).map LinkReference.Dynamic.RuntimeCompare.Unwind.shape := by
  simp [Graph.entries,Class.entry,LinkReference.Dynamic.RuntimeCompare.Unwind.shape]

/-- Both files give the same answer with the same path, or have none for the same reason. -/
theorem sameConversion (g : Graph m) (s : Sight m one) (t : Sight m two) (src name : Name) :
    (conversion (g.entries s) src name).map (Option.map route) = (conversion (g.entries t) src name).map (Option.map route) :=
  conversionSame (sameClasses g s t) src name

end SystemLink.Unwinding
