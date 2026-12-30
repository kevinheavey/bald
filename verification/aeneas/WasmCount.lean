import WasmWins
import WasmArrivals

/-! The inputs of the command as Bald counts them: its objects in turn, and the archive members, each with how many objects precede it. -/
open WasmLink WasmLink.Meaning CoreLink
namespace WasmReplay

/-- Bald leaves out members that define nothing for others. It keeps `kept` of these files. -/
inductive Keeps : List ObjectFile → List ObjectFile → Prop
  | nil : Keeps [] []
  | keep {f : ObjectFile} {files kept} (more : Keeps files kept) : Keeps (f::files) (f::kept)
  | drop {f : ObjectFile} {files kept} (nothing : (seenOf f).filter isDefinition = []) (more : Keeps files kept) : Keeps (f::files) kept

/-- **What Bald reads for these inputs,** after `o` objects: more objects, and members with the number of objects before each. -/
inductive Counted : List Input → Nat → List ObjectFile → List (ObjectFile × Nat) → Prop
  | nil {o : Nat} : Counted [] o [] []
  | object {f : ObjectFile} {inputs o objects members} (more : Counted inputs (o+1) objects members) : Counted (.object f::inputs) o (f::objects) members
  /-- `--whole-archive` -/
  | whole {path : String} {files : Array ObjectFile} {inputs o objects members} (more : Counted inputs (o+files.size) objects members) :
      Counted (.archive path files true::inputs) o (files.toList ++ objects) members
  | archive {path : String} {files : Array ObjectFile} {inputs o objects members kept} (keeps : Keeps files.toList kept) (more : Counted inputs o objects members) :
      Counted (.archive path files false::inputs) o objects (kept.map (·,o) ++ members)

/-- The numbers of these members in the Lean linker, which counts all files of archives. -/
structure Places (places : List Nat) (p : Nat) (q : Nat) : Prop where
  up : places.Pairwise (· < ·)
  from_ : ∀ x ∈ places, p ≤ x
  upto : ∀ x ∈ places, x < q

theorem Places.append {a b : List Nat} {p q r : Nat} (h : Places a p q) (k : Places b q r) (le : p ≤ q) (le' : q ≤ r) : Places (a ++ b) p r where
  up := List.pairwise_append.mpr ⟨h.up,k.up,fun x mx y my => Nat.lt_of_lt_of_le (h.upto x mx) (k.from_ y my)⟩
  from_ x m := (List.mem_append.mp m).elim (h.from_ x) fun m => Nat.le_trans le (k.from_ x m)
  upto x m := (List.mem_append.mp m).elim (fun m => Nat.lt_of_lt_of_le (h.upto x m) le') (k.upto x)

/-- A setting numbers its members as the lists do, from `m` on. -/
def Numbers (g : Setting) (m : Nat) (members : List ObjectFile) (places : List Nat) : Prop :=
  places.length = members.length ∧ ∀ i f p, members[i]? = some f → places[i]? = some p → g.member (m+i) = f ∧ g.place (m+i) = p

theorem Numbers.split {g : Setting} {m : Nat} {a b : List ObjectFile} {pa pb : List Nat} (h : Numbers g m (a++b) (pa++pb)) (same : pa.length = a.length) :
    Numbers g m a pa ∧ Numbers g (m+a.length) b pb := by
  obtain ⟨len,each⟩ := h
  simp only [List.length_append] at len
  refine ⟨⟨same,fun i f p hf hp => each i f p ?_ ?_⟩,⟨by omega,fun i f p hf hp => ?_⟩⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]; exact hf
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1]; exact hp
  · have := each (a.length+i) f p (by rw [List.getElem?_append_right (by omega)]; simpa using hf) (by rw [List.getElem?_append_right (by omega),same]; simpa using hp)
    rwa [← Nat.add_assoc] at this

theorem Keeps.places {files kept} (h : Keeps files kept) : ∀ p, ∃ places, Places places p (p+files.length) ∧ places.length = kept.length ∧
    ∀ (g : Setting) m, Numbers g m kept places → g.Shelf files p m kept.length := by
  induction h with
  | nil => exact fun p => ⟨[],⟨by simp,by simp,by simp⟩,rfl,fun _ _ _ => .nil⟩
  | @keep f files kept _ ih =>
    intro p
    obtain ⟨places,a,len,b⟩ := ih (p+1)
    refine ⟨p::places,?_,by simp [len],fun g m h => ?_⟩
    · have one : Places [p] p (p+1) := ⟨by simp,by simp,by simp⟩
      have := one.append a (by omega) (by omega)
      rwa [show p+1+files.length = p+(f::files).length by simp; omega] at this
    · have here := h.2 0 f p rfl rfl
      have rest := (h.split (a := [f]) (pa := [p]) rfl).2
      have := b g (m+1) rest
      rw [← here.1]
      exact .kept here.2 this
  | @drop f files kept nothing _ ih =>
    intro p
    obtain ⟨places,a,len,b⟩ := ih (p+1)
    refine ⟨places,⟨a.up,fun x m => by have := a.from_ x m; omega,fun x m => by have := a.upto x m; simp only [List.length_cons]; omega⟩,len,fun g m h => .dropped nothing (b g m h)⟩

/-- The events that these counts stand for. -/
theorem placed_objects {w : World} {es : List Event} : ∀ {n o m l : Nat}, o + n ≤ w.eager → w.Placed es (o+n) m l → w.Placed (List.replicate n .object ++ es) o m l := by
  intro n
  induction n with
  | zero => intro o m l _ h; simpa using h
  | succ n ih => intro o m l le h; exact ⟨by omega,ih (by omega) (by rwa [show o+1+n = o+(n+1) by omega])⟩

theorem placed_members {w : World} {es : List Event} : ∀ {n o m l : Nat}, (∀ i < n, w.positions[m+i]? = some o) → w.Placed es o (m+n) l → w.Placed (List.replicate n .member ++ es) o m l := by
  intro n
  induction n with
  | zero => intro o m l _ h; simpa using h
  | succ n ih =>
    intro o m l each h
    exact ⟨each 0 (by omega),ih (fun i lt => by rw [show m+1+i = m+(i+1) by omega]; exact each (i+1) (by omega)) (by rwa [show m+1+n = m+(n+1) by omega])⟩

/-- **These counts give the order of the inputs** (`Setting.Lists`, `World.Placed`), if the setting has their files. -/
theorem Counted.lists {inputs o objects members} (h : Counted inputs o objects members) : ∀ p, ∃ places q, Places places p q ∧ p ≤ q ∧ places.length = members.length ∧
    ∀ (g : Setting) m, (∀ i f, objects[i]? = some f → g.file (o+i) = f) → Numbers g m (members.map (·.1)) places → g.w.eager = o+objects.length → g.w.libraries = [] →
      g.w.positions.length = m+members.length → (∀ i x, members[i]? = some x → g.w.positions[m+i]? = some x.2) → ∃ es, g.Lists inputs o m p es ∧ g.w.Placed es o m 0 := by
  induction h with
  | nil => exact fun p => ⟨[],p,⟨by simp,by simp,by simp⟩,Nat.le_refl _,rfl,fun g m _ _ e l len _ => ⟨[],.nil,⟨by simpa using e.symm,by simpa using len.symm,by simp [l]⟩⟩⟩
  | @object f inputs o objects members _ ih =>
    intro p
    obtain ⟨places,q,a,le,len,b⟩ := ih p
    refine ⟨places,q,a,le,len,fun g m files_ nums e l n pos => ?_⟩
    obtain ⟨es,x,y⟩ := b g m (fun i f' h => by have := files_ (i+1) f' h; rwa [show o+(i+1) = o+1+i by omega] at this) nums (by simp only [List.length_cons] at e; omega) l n pos
    exact ⟨.object::es,.object (by simpa using files_ 0 f rfl) x,by simp only [List.length_cons] at e; omega,y⟩
  | @whole path files inputs o objects members _ ih =>
    intro p
    obtain ⟨places,q,a,le,len,b⟩ := ih p
    refine ⟨places,q,a,le,len,fun g m files_ nums e l n pos => ?_⟩
    have size : files.toList.length = files.size := Array.length_toList
    obtain ⟨es,x,y⟩ := b g m (fun i f' h => by
      have := files_ (files.size+i) f' (by rw [List.getElem?_append_right (by omega),size,Nat.add_sub_cancel_left]; exact h)
      rwa [← Nat.add_assoc] at this) nums (by simp only [List.length_append,size] at e; omega) l n pos
    refine ⟨_,.whole (fun i f' h => files_ i f' (by rw [List.getElem?_append_left (by rw [size]; exact (Array.getElem?_eq_some_iff.mp h).1),Array.getElem?_toList]; exact h)) x,
      placed_objects (by simp only [List.length_append,size] at e; omega) y⟩
  | @archive path files inputs o objects members kept keeps _ ih =>
    intro p
    obtain ⟨mine,a1,len1,b1⟩ := keeps.places p
    have size : files.toList.length = files.size := Array.length_toList
    rw [size] at a1
    obtain ⟨places,q,a,le,len,b⟩ := ih (p+files.size)
    refine ⟨mine ++ places,q,a1.append a (by omega) le,by omega,by simp [len1,len],fun g m files_ nums e l n pos => ?_⟩
    rw [List.map_append,List.map_map] at nums
    have same_ : (kept.map ((·.1) ∘ (·,o))) = kept := by simp [Function.comp_def]
    rw [same_] at nums
    obtain ⟨n1,n2⟩ := nums.split len1
    simp only [List.length_append,List.length_map] at n
    obtain ⟨es,x,y⟩ := b g (m+kept.length) files_ n2 e l (by omega) (fun i x h => by
      rw [Nat.add_assoc]
      exact pos (kept.length+i) x (by rw [List.getElem?_append_right (by simp)]; simpa using h))
    refine ⟨_,.archive (b1 g m n1) x,placed_members (fun i lt => ?_) y⟩
    exact pos i (kept[i],o) (by rw [List.getElem?_append_left (by simpa using lt)]; simp [lt])

/-! What Bald reads in turn is those files. -/
section
open WasmArrivals (Arrival Read)
variable {E L O M : Type}

/-- **What Bald's queue gets for these inputs:** the bytes of each object, and of each archive member that is kept, or the member if it is read already. -/
inductive Arrives (object : E → ObjectFile → Prop) (waits : L → ObjectFile → Prop) (member : M → ObjectFile → Prop) : List Input → List (Arrival E L M) → Prop
  | nil : Arrives object waits member [] []
  | object {f : ObjectFile} {e : E} {inputs A} (is : object e f) (more : Arrives object waits member inputs A) : Arrives object waits member (.object f::inputs) (.object e::A)
  | whole {path : String} {files : Array ObjectFile} {es : List E} {inputs A} (are : List.Forall₂ object es files.toList) (more : Arrives object waits member inputs A) :
      Arrives object waits member (.archive path files true::inputs) (es.map .object ++ A)
  | archive {path : String} {files : Array ObjectFile} {kept found inputs A} (keeps : Keeps files.toList kept)
      (are : List.Forall₂ (fun a f => (∃ l, a = .waits l ∧ waits l f) ∨ ∃ m, a = .member m ∧ member m f) found kept) (more : Arrives object waits member inputs A) :
      Arrives object waits member (.archive path files false::inputs) (found ++ A)

/-- **Bald's objects are the files of the command in their order,** and its members count the objects before them as `Counted` does. -/
theorem counted_right {object : E → ObjectFile → Prop} {waits : L → ObjectFile → Prop} {member : M → ObjectFile → Prop} {parsed : E → O → Prop} {scanned : L → M → Prop} {inputs A}
    (h : Arrives object waits member inputs A) : ∀ {n os ms}, Read parsed scanned A n os ms → ∃ objects placed, Counted inputs n objects placed ∧
      List.Forall₂ (fun f o => ∃ e, object e f ∧ parsed e o) objects os ∧
      List.Forall₂ (fun f m => f.2 = m.2 ∧ ((∃ l, waits l f.1 ∧ scanned l m.1) ∨ member m.1 f.1)) placed ms := by
  induction h with
  | nil => intro n os ms h; cases h; exact ⟨[],[],.nil,.nil,.nil⟩
  | object is _ ih =>
    intro n os ms h
    cases h with
    | object p more =>
      obtain ⟨objects,placed,a,b,c⟩ := ih more
      exact ⟨_,placed,.object a,.cons ⟨_,is,p⟩ b,c⟩
  | @whole path files es inputs A are _ ih =>
    have all : ∀ {es fs}, List.Forall₂ object es fs → ∀ {n os ms}, Read parsed scanned (es.map .object ++ A) n os ms → ∃ here rest, os = here ++ rest ∧
        List.Forall₂ (fun f o => ∃ e, object e f ∧ parsed e o) fs here ∧ Read parsed scanned A (n+fs.length) rest ms := by
      intro es fs are
      induction are with
      | nil => exact fun h => ⟨[],_,rfl,.nil,h⟩
      | cons is _ ih =>
        intro n os ms h
        cases h with
        | object p more =>
          obtain ⟨here,rest,rfl,a,b⟩ := ih more
          exact ⟨_::here,rest,rfl,.cons ⟨_,is,p⟩ a,by rwa [List.length_cons,Nat.add_comm _ 1,← Nat.add_assoc]⟩
    intro n os ms h
    obtain ⟨here,rest,rfl,a,b⟩ := all are h
    rw [Array.length_toList] at b
    obtain ⟨objects,placed,c,d,e⟩ := ih b
    exact ⟨_,placed,.whole c,List.rel_append a d,e⟩
  | @archive path files kept found inputs A keeps are _ ih =>
    have all : ∀ {found fs}, List.Forall₂ (fun (a : Arrival E L M) f => (∃ l, a = .waits l ∧ waits l f) ∨ ∃ m, a = .member m ∧ member m f) found fs → ∀ {n os ms}, Read parsed scanned (found ++ A) n os ms →
        ∃ here rest, ms = here ++ rest ∧ List.Forall₂ (fun f m => f.2 = m.2 ∧ ((∃ l, waits l f.1 ∧ scanned l m.1) ∨ member m.1 f.1)) (fs.map (·,n)) here ∧ Read parsed scanned A n os rest := by
      intro found fs are
      induction are with
      | nil => exact fun h => ⟨[],_,rfl,.nil,h⟩
      | cons is _ ih =>
        intro n os ms h
        rcases is with ⟨l,rfl,is⟩ | ⟨m,rfl,is⟩
        · cases h with
          | waits p more =>
            obtain ⟨here,rest,rfl,a,b⟩ := ih more
            exact ⟨_::here,rest,rfl,.cons ⟨rfl,.inl ⟨_,is,p⟩⟩ a,b⟩
        · cases h with
          | member more =>
            obtain ⟨here,rest,rfl,a,b⟩ := ih more
            exact ⟨_::here,rest,rfl,.cons ⟨rfl,.inr is⟩ a,b⟩
    intro n os ms h
    obtain ⟨here,rest,rfl,a,b⟩ := all are h
    obtain ⟨objects,placed,c,d,e⟩ := ih b
    exact ⟨objects,_,.archive keeps c,d,List.rel_append a e⟩
end

#print axioms Counted.lists
#print axioms counted_right
end WasmReplay
