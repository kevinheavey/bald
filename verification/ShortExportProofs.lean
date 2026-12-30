import ShortVersionProofs
import ShortMeaningProofs

/-! What the detailed description demands of an exported name, in the words of the short one. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open CoreLink (letters)
open Relr

variable {b : ByteArray} {v : View} {moves : Bool}

/-- The type, binding, visibility and size of a row. -/
theorem linked_attributes (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) {i info other size : Nat} (at_ : v.attributes b i = some (info,other,size)) :
    (nameRow b i).bind = info/16 ∧ (nameRow b i).kind = info % 16 ∧ (nameRow b i).visibility = other % 4 ∧ (nameRow b i).size = size := by
  have r := linked_reads ok
  unfold View.attributes at at_
  simp only [r.machine,linked_tag ok,Option.bind_eq_bind,Option.bind_eq_some_iff] at at_
  obtain ⟨t,tag6,p,off,at_⟩ := at_
  have off : Mapping.mapRange v.segments b.size (t+24*i) 24 = some p := off
  have there := range_stored k r off (i := 0) (.inr rfl)
  simp only [Nat.add_zero] at there
  have fields : SystemLink.Machine.x86.format.readSymbol b p = (num b p 4,num b (p+4) 1,num b (p+5) 1,num b (p+6) 2,num b (p+8) 8,num b (p+16) 8) := readSymbol_parts b p
  rw [fields] at at_
  simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at at_
  obtain ⟨rfl,rfl,rfl⟩ := at_
  have one : ∀ q, num b q 1 = byte b q := fun q => by simp [num,List.range,List.range.loop]
  unfold nameRow
  simp only [tag6,Option.getD_some,there,one]
  simp

/-- The place of a row, read as a word of its own. -/
theorem linked_place (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) {i t p : Nat} (tag6 : tag b 6 = some t)
    (row : Mapping.mapRange v.segments b.size (t+24*i) 24 = some p) {q : Nat} (at_ : Mapping.mapRange v.segments b.size (t+24*i+6) 2 = some q) :
    (nameRow b i).place = num b q 2 := by
  have r := linked_reads ok
  have there := range_stored k r row (i := 0) (.inr rfl)
  have six := range_stored k r row (i := 6) (.inl (by omega))
  have here := range_stored k r at_ (i := 0) (.inr rfl)
  simp only [Nat.add_zero] at there here
  unfold nameRow
  simp only [tag6,Option.getD_some,there]
  rw [← here,six]

private theorem getD_true {o : Option Bool} (h : o.getD false = true) : o = some true := by
  cases o with
  | none => cases h
  | some x => exact congrArg some h

namespace Loaded
variable {c : Case}

/-- The definition that a key stands for: its name without a version, binding, kind and size. The linker's own names have none. -/
def defined (c : Case) (k : Key) : String × Nat × Nat × Nat := match c.link.definition k with
  | some (_,y) => ((SystemLink.splitVersion y.name).1,y.binding,y.kind,y.size)
  | none => (c.label k,1,0,0)

/-- Where the row of an exported name leads. -/
def Leads (c : Case) (k : Key) (r : NameRow) : Prop := match c.place k with
  | .inside g n off =>
    let d := c.link.source.files[g]!.sections[n]!
    if c.indirect k = true ∧ r.kind = 10 then c.home (g,n) off = some r.value
    else if d.tls = true then ∃ t ∈ c.view.template, c.home (g,n) off = some (t.1+r.value)
    else if Case.mergeable d = true ∨ c.indirect k = true then c.exposes k r.value = true
    else c.home (g,n) off = some r.value
  | .absolute n => r.value = n
  | .layout _ => c.places.edge[c.label k]? = some r.value
  | _ => False

/-- The version under which a definition is exported, and whether only references that name it find it. -/
def exportTag (c : Case) (k : Key) : Option (String × Bool) :=
  (SystemLink.ownVersion c.plan k).filter fun (t : String × Bool) => !(t.1.isEmpty && c.view.tags.lookup 0x6ffffff0 == none)

/-- GNU ld can give a limit of the image, such as `end`, the type and size of a variable of a library with the same name. -/
def Lent (c : Case) (k : Key) (r : NameRow) : Prop := (∃ e, c.place k = .layout e) ∧ (defined c k).1 ∈ SystemLink.limits ∧
  ∃ l ∈ c.link.source.libraries, ∃ y ∈ l.symbols, y.defined = true ∧ y.name = (defined c k).1 ∧ y.kind = r.kind ∧ y.size = r.size

/-- A plain number (`v=5`) can have the type and size of a variable or function of the same name elsewhere. -/
def Given (c : Case) (k : Key) (r : NameRow) : Prop := (∃ n, c.place k = .absolute n) ∧ (defined c k).2.2.1 = 0 ∧ r.kind ≤ 2 ∧ c.indirect k = false

/-- All that `Case.exportsName` says about a row. -/
structure Exported (c : Case) (k : Key) (r : NameRow) : Prop where
  name : r.name = letters (defined c k).1
  bind : r.bind = (defined c k).2.1
  visibility : r.visibility = c.plan.visibility k % 4
  place : r.place ≠ 0
  /-- Where the file moves, exactly the rows for plain numbers say SHN_ABS. -/
  moving : c.view.kind ≠ 2 → r.kind ≠ 6 → (r.place = 0xfff1 ↔ ∃ n, c.place k = .absolute n)
  kind : r.kind = (defined c k).2.2.1 ∨ c.indirect k = true ∧ (r.kind = 2 ∨ r.kind = 10) ∨ Lent c k r ∨ Given c k r
  size : c.indirect k = true ∨ r.size = (defined c k).2.2.2 ∨ Lent c k r ∨ Given c k r
  leads : Leads c k r

theorem exported_row (h : Loaded c moves) {k : Key} {row : Nat} (ok : c.exportsName k row = true) : Exported c k (nameRow c.bytes row) ∧
    ∃ s, c.view.symbol c.bytes row = some s ∧ s.tag = (exportTag c k).map (fun t => (letters t.1,t.2)) ∧
      ((exportTag c k).isSome = true ∨ ∀ t ∈ tag c.bytes 0x6ffffff0, c.number (t+2*row) 2 = some 1) := by
  unfold Case.exportsName at ok
  cases at_ : c.view.symbol c.bytes row with
  | none => simp [at_] at ok
  | some s =>
    cases attributes : c.view.attributes c.bytes row with
    | none => simp [at_,attributes] at ok
    | some a =>
      obtain ⟨info,other,size⟩ := a
      obtain ⟨b1,b2,b3,b4⟩ := linked_attributes h.mappable h.read attributes
      have row_ : (nameRow c.bytes row).name = s.name ∧ (s.defined = true ↔ (nameRow c.bytes row).place ≠ 0) ∧ (nameRow c.bytes row).value = s.value := by
        have := linked_symbol h.mappable h.read at_
        cases tag6 : tag c.bytes 0x6ffffff0 with
        | none => have := this.2 tag6; exact ⟨this.1.symm,this.2.1,this.2.2.1.symm⟩
        | some _ => obtain ⟨_,r⟩ := this.1 (by rw [tag6]; rfl); exact ⟨r.name.symm,r.defined,r.value.symm⟩
      simp only [at_,attributes,Option.bind_eq_bind,Option.bind_some] at ok
      have ok := getD_true ok
      simp only [Option.bind_eq_some_iff,guard_some,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
      obtain ⟨_,⟨⟨some_,name⟩,tag_⟩,_,index,_,⟨bind,visible⟩,z,⟨t6,tag6,read⟩,_,abs,ok⟩ := ok
      have moving : c.view.kind ≠ 2 → (nameRow c.bytes row).kind ≠ 6 → ((nameRow c.bytes row).place = 0xfff1 ↔ ∃ n, c.place k = .absolute n) := by
        intro kind six
        obtain ⟨p,near,rfl⟩ := Option.map_eq_some_iff.mp read
        have at_row : ∃ p, Mapping.mapRange c.view.segments c.bytes.size (t6+24*row) 24 = some p := by
          unfold View.symbol at at_
          simp only [(linked_reads h.read).machine,Option.bind_eq_bind,Option.bind_eq_some_iff] at at_
          obtain ⟨t,tagged,p,off,_⟩ := at_
          rw [tag6] at tagged; cases tagged
          exact ⟨p,off⟩
        obtain ⟨q,at_row⟩ := at_row
        rw [linked_place h.mappable h.read (by rw [← linked_tag h.read]; exact tag6) at_row near]
        rw [num_eq] at abs
        rcases abs with (abs | abs) | abs
        · exact absurd abs kind
        · exact absurd (b2.trans abs) six
        · constructor
          · intro same
            rw [same,beq_self_eq_true] at abs
            generalize c.place k = there at abs ⊢
            split at abs
            · exact ⟨_,rfl⟩
            · cases abs
          · rintro ⟨n,same⟩
            rw [same] at abs
            simpa using abs.symm
      refine ⟨?_,s,rfl,tag_,index.imp id fun all t mem => ?_⟩
      rotate_left
      · rw [← linked_tag h.read] at mem
        rw [show List.lookup 0x6ffffff0 c.view.tags = some t from mem] at all
        exact beq_iff_eq.mp all
      split at ok
      · rename_i own
        split at ok
        · rename_i g n off inside
          have home : c.home (g,n) off = some s.value := by simpa using ok
          refine ⟨row_.1.trans name,b1.trans bind,b3.trans visible,row_.2.1.mp some_,moving,
            .inr (.inl ⟨own.1,.inr (b2.trans own.2)⟩),.inl own.1,?_⟩
          unfold Leads
          rw [inside]
          dsimp only
          rw [ite_eq_left ⟨own.1,b2.trans own.2⟩,row_.2.2]
          exact home
        · simp at ok
      · rename_i other_
        simp only [Option.bind_eq_some_iff,guard_some] at ok
        obtain ⟨_,shape,ok⟩ := ok
        have shape : (Lent c k (nameRow c.bytes row) ∨ Given c k (nameRow c.bytes row)) ∨ (size = (defined c k).2.2.2 ∨ c.indirect k = true ∧ size = 0) ∧
            (info % 16 = (defined c k).2.2.1 ∨ c.indirect k = true ∧ info % 16 = 2) := by
          refine shape.imp (fun either => ?_) id
          rcases either with lent | ⟨⟨⟨⟨⟨⟨number,none_⟩,_⟩,few⟩,own⟩,_⟩,_⟩
          case inr =>
            refine .inr ⟨?_,none_,by rw [b2]; exact of_decide_eq_true few,by simpa using own⟩
            split at number
            · exact ⟨_,‹_›⟩
            · cases number
          left
          obtain ⟨⟨layout,limit⟩,from_⟩ := lent
          refine ⟨?_,List.contains_iff_mem.mp limit,?_⟩
          · split at layout
            · exact ⟨_,‹_›⟩
            · cases layout
          · obtain ⟨l,ml,y,my,rest⟩ := by simpa only [Array.any_eq_true'] using from_
            simp only [Bool.and_eq_true,beq_iff_eq] at rest
            exact ⟨l,ml,y,my,rest.1.1.1,rest.1.1.2,rest.1.2.trans b2.symm,rest.2.trans b4.symm⟩
        have not_ : ¬ (c.indirect k = true ∧ (nameRow c.bytes row).kind = 10) := by rw [b2]; exact other_
        refine ⟨row_.1.trans name,b1.trans bind,b3.trans visible,row_.2.1.mp some_,moving,?_,?_,?_⟩
        · rcases shape with lent | ⟨_,sort | ⟨own,two⟩⟩
          · exact .inr (.inr lent)
          · exact .inl (b2.trans sort)
          · exact .inr (.inl ⟨own,.inl (b2.trans two)⟩)
        · rcases shape with lent | ⟨same | ⟨own,_⟩,_⟩
          · exact .inr (.inr lent)
          · exact .inr (.inl (b4.trans same))
          · exact .inl own
        · unfold Leads
          split at ok
          · rename_i g n off inside
            rw [inside]
            dsimp only
            rw [ite_eq_right not_,row_.2.2]
            split at ok
            · rename_i tls
              rw [ite_eq_left tls]
              have ok : (c.view.template.any fun t => c.home (g,n) off == some (t.1+s.value)) = true := by simpa using ok
              obtain ⟨t,there,same⟩ := any_some ok
              exact ⟨t,there,beq_iff_eq.mp same⟩
            · rename_i tls
              rw [ite_eq_right tls]
              split at ok
              · rename_i merge; rw [ite_eq_left merge]; simpa using ok
              · rename_i merge; rw [ite_eq_right merge]; simpa using ok
          · rename_i n inside; rw [inside,row_.2.2]; simpa using ok
          · rename_i inside; rw [inside,row_.2.2]; simpa using ok
          · cases ok

/-- The version of an exported name, as the short description has it: a hash and a name, or none. -/
def shortTag (t : Option (String × Bool)) : Option Version × Bool := match t with
  | none => (none,false)
  | some (v,hidden) => (if letters v = [] then none else some (sysvHash (letters v),letters v),hidden)

/-- An empty name is for what a script gives the version without a name. It is number 1, and only references with a version can't find it. -/
theorem exported_version (h : Loaded c moves) (same : SameVersions c.bytes c.view) (once : ((versions c.bytes).map (·.number)).Nodup) {k : Key} {row : Nat}
    (ok : c.exportsName k row = true) (named : ∀ v ∈ c.view.own, v.2 ≠ []) :
    ((nameRow c.bytes row).version,(nameRow c.bytes row).hidden) = shortTag (exportTag c k) := by
  obtain ⟨_,s,at_,tag_,index⟩ := h.exported_row ok
  have both := linked_symbol h.mappable h.read at_
  have version : (nameRow c.bytes row).version = if (nameRow c.bytes row).number < 2 then none else
      ((versions c.bytes).find? (·.number == (nameRow c.bytes row).number)).map (·.version) := rfl
  cases table : tag c.bytes 0x6ffffff0 with
  | none =>
    obtain ⟨_,_,_,number,hidden,_,none_⟩ := both.2 table
    have plain : exportTag c k = none := by
      cases kept : exportTag c k with
      | none => rfl
      | some e =>
        rw [kept,none_] at tag_
        cases found : c.view.own.lookup 0 with
        | none => rw [found] at tag_; cases tag_
        | some n =>
          obtain ⟨a,ma,_,zero,_⟩ := (same.own _ _).mp (lookup_mem found)
          have := (same.defined a ma).2.1
          omega
    rw [version,number,hidden,plain]
    rfl
  | some t =>
    obtain ⟨w,r⟩ := both.1 (by rw [table]; rfl)
    cases kept : exportTag c k with
    | none =>
      have one : c.number (t+2*row) 2 = some 1 := (index.resolve_left (by rw [kept]; decide)) t (by rw [table]; rfl)
      obtain ⟨p,near,one⟩ := Option.map_eq_some_iff.mp one
      rw [num_eq] at one
      have at_p := range_stored h.mappable (linked_reads h.read) near (i := 0) (.inr rfl)
      simp only [Nat.add_zero] at at_p
      have word : numberAt c.bytes (t+2*row) 2 = 1 := by unfold numberAt; rw [at_p]; exact one
      have number : (nameRow c.bytes row).number = 1 := by unfold nameRow; simp only [table,Option.elim,word]
      have hidden : (nameRow c.bytes row).hidden = false := by unfold nameRow; simp only [table,Option.elim,word]; decide
      rw [version,number,hidden]
      rfl
    | some e =>
      obtain ⟨v,hidden⟩ := e
      rw [kept] at tag_
      have tag_ : s.tag = some (letters v,hidden) := tag_
      by_cases special : w = 0x8001
      · rw [r.tag,ite_eq_left special] at tag_
        simp only [Option.some.injEq,Prod.mk.injEq] at tag_
        rw [version,r.number,r.hidden,special]
        unfold shortTag
        dsimp only
        rw [← tag_.1,← tag_.2]
        rfl
      · obtain ⟨a,b⟩ := same.exported once r tag_ special
        have some_ : letters v ≠ [] := by
          rw [r.tag,ite_eq_right special] at tag_
          obtain ⟨n,found,eq⟩ := Option.map_eq_some_iff.mp tag_
          simp only [Prod.mk.injEq] at eq
          rw [← eq.1]
          exact named _ (lookup_mem found)
        rw [a,b]
        unfold shortTag
        dsimp only
        rw [ite_eq_right some_]

end Loaded
end Short
