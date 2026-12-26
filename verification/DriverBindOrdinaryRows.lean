import DriverBindOrdinaryNodup
import DriverBindOrdinaryOwner
import DriverBindOrdinaryWalk
import DriverStrongHome

/-! Direct objects without discarded groups, excluded definitions or version
aliases. The walk reads the object summaries, never the reference globals. -/
namespace LinkReference.Equivalence.DriverBindOrdinary
open SystemLink DriverStrongHome DriverTwicePair DriverTwiceBind
open CoreLink (Offer)

structure PlainFile (a : ObjectFile) : Prop where
  groups : a.comdats = []
  names : ∀ y ∈ a.symbols, definedNames y.name = [y.name]
  ordinary : ∀ j, j < a.symbols.size → a.symbols[j]!.binding ≠ 0 →
    0 < j ∧ a.symbols[j]!.binding = 1 ∧ a.symbols[j]!.location ≠ .common ∧
      a.loses {} a.symbols[j]! = false

structure Plain (c : Choosing) : Prop where
  files : ∀ a ∈ c.files, PlainFile a
  drops : ∀ f, f < c.files.size → c.dropped[f]? = some {}

variable {c : Choosing} {n : String} {f j : Nat} {a : ObjectFile}

private theorem symbolMem (lt : j < a.symbols.size) : a.symbols[j]! ∈ a.symbols := by
  rw [getElem!_pos a.symbols j lt]
  exact Array.getElem_mem lt

theorem PlainFile.offer (h : PlainFile a) {o : Offer Claim}
    (mem : o ∈ (a.summary {}).offers) :
    o.claim = .regular false ∧ o.symbol < a.symbols.size ∧
    a.symbols[o.symbol]!.name = o.name ∧ a.symbols[o.symbol]!.binding = 1 ∧
    ((∃ i, a.symbols[o.symbol]!.location = .inside i) ∨
      a.symbols[o.symbol]!.location = .absolute) := by
  obtain ⟨i,range,bind,defn,_,name,pos,claim⟩ := ((a.summary_exact {}).1 o).mp mem
  rw [List.mem_range'] at range
  have lt : i < a.symbols.size := by omega
  obtain ⟨_,one,no,_⟩ := h.ordinary i lt bind
  rw [h.names _ (symbolMem lt)] at name
  rw [pos]
  refine ⟨by simp [claim,InputSymbol.claim,no,one],lt,(List.mem_singleton.mp name).symm,one,?_⟩
  cases eq : a.symbols[i]!.location <;> simp_all

abbrev direct (c : Choosing) := rows c.files.toList

theorem Plain.ordered_eq (h : Plain c) : ordered c = direct c := by
  apply List.ext_getElem?
  intro i
  simp only [ordered,DriverAuditRefusal.rows,List.getElem?_map,List.getElem?_zipWith,
    Array.getElem?_toList,direct,rows]
  by_cases lt : i < c.files.size
  · simp [h.drops i lt,lt]
  · simp [Array.getElem?_eq_none (by omega : c.files.size ≤ i)]

theorem Plain.offers (h : Plain c) : Offers (direct c) n f j ↔ Strong c.files n f j := by
  simp only [Offers,direct,rows,List.getElem?_map,Array.getElem?_toList]
  constructor
  · rintro ⟨os,atRow,mem⟩
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp atRow
    have lt := (Array.getElem?_eq_some_iff.mp hb).1
    have eq : c.files[f]! = b := by simp [getElem!_def,hb]
    obtain ⟨_,row,name,bind,loc⟩ := (h.files b (Array.mem_of_getElem? hb)).offer
      (Array.mem_toList_iff.mp mem)
    rw [← eq] at row name bind loc
    exact ⟨lt,row,name,bind,loc⟩
  · intro s
    have hf : c.files[f]? = some c.files[f]! := by simp [s.file]
    have b := h.files _ (Array.mem_of_getElem? hf)
    obtain ⟨pos,_,no,kept⟩ := b.ordinary j s.row (by simp [s.binding])
    refine ⟨_,by rw [hf]; rfl,Array.mem_toList_iff.mpr ?_⟩
    apply ((c.files[f]!.summary_exact {}).1 _).mpr
    refine ⟨j,?_,by simp [s.binding],?_,kept,?_,rfl,?_⟩
    · have := s.row
      rw [List.mem_range']
      exact ⟨j-1,by omega,by omega⟩
    · rcases s.defined with ⟨i,eq⟩ | eq <;> simp [eq]
    · rw [b.names _ (symbolMem s.row),s.spelling]; exact .head _
    · simp [InputSymbol.claim,no,s.binding]

theorem Plain.atRow (h : Plain c) (s : Strong c.files n f j) :
    c.files[f]? = some c.files[f]! ∧ c.dropped[f]? = some {} ∧
    (⟨n,j,.regular false⟩ : Offer Claim) ∈ (c.files[f]!.summary {}).offers := by
  have hf : c.files[f]? = some c.files[f]! := by simp [s.file]
  obtain ⟨os,eq,mem⟩ := h.offers.mpr s
  simp only [direct,rows,List.getElem?_map,Array.getElem?_toList,hf,Option.map_some,
    Option.some.injEq] at eq
  subst os
  exact ⟨hf,h.drops f s.file,Array.mem_toList_iff.mp mem⟩

theorem Plain.unique (h : Plain c) (single : ¬ c.Twice) :
    ∀ n f j g i, Strong c.files n f j → Strong c.files n g i → f = g ∧ j = i := by
  intro n f j g i x y
  obtain ⟨a,b,d⟩ := h.atRow x
  obtain ⟨e,k,l⟩ := h.atRow y
  rcases Nat.lt_trichotomy f g with lt | rfl | gt
  · exact (single ⟨n,f,g,j,i,_,_,_,_,.inl lt,a,b,e,k,d,l⟩).elim
  · exact ⟨rfl,Classical.byContradiction fun ne =>
      single ⟨n,f,f,j,i,_,_,_,_,.inr ⟨rfl,ne⟩,a,b,e,k,d,l⟩⟩
  · exact (single ⟨n,g,f,i,j,_,_,_,_,.inl gt,e,k,a,b,l,d⟩).elim

/-- Two positions, even in the same file, are enough. Repetition of
one position as a use is irrelevant. -/
theorem Plain.twice_iff (h : Plain c) :
    c.Twice ↔ ∃ n f j g i, Strong c.files n f j ∧ Strong c.files n g i ∧ (f,j) ≠ (g,i) := by
  constructor
  · rintro ⟨n,f,g,j,i,a,b,s,t,apart,af,sf,bg,tg,x,y⟩
    rw [h.drops f (Array.getElem?_eq_some_iff.mp af).1] at sf
    rw [h.drops g (Array.getElem?_eq_some_iff.mp bg).1] at tg
    cases sf
    cases tg
    refine ⟨n,f,j,g,i,h.offers.mp ?_,h.offers.mp ?_,?_⟩
    · exact ⟨_,by simp [direct,rows,af],Array.mem_toList_iff.mpr x⟩
    · exact ⟨_,by simp [direct,rows,bg],Array.mem_toList_iff.mpr y⟩
    · simp only [ne_eq,Prod.mk.injEq]
      omega
  · rintro ⟨n,f,j,g,i,x,y,ne⟩
    exact Classical.byContradiction fun single => ne (Prod.ext
      (h.unique single n f j g i x y).1 (h.unique single n f j g i x y).2)

theorem Plain.exact (h : Plain c) (single : ¬ c.Twice) :
    clean (direct c) (walk false (direct c)) = true ∧
    ∀ n f j, (walk false (direct c) n).winner = some (f,j) ↔ Strong c.files n f j := by
  have file : ∀ os ∈ direct c, ∃ a, PlainFile a ∧ os = (a.summary {}).offers.toList := by
    intro os mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact ⟨b,h.files _ (Array.mem_toList_iff.mp hb),rfl⟩
  obtain ⟨ok,iff⟩ := exactWalk (rs := direct c)
    (by
      intro os mem o ho
      obtain ⟨b,hb,rfl⟩ := file os mem
      exact (hb.offer (Array.mem_toList_iff.mp ho)).1)
    (by
      intro os mem
      obtain ⟨b,hb,rfl⟩ := file os mem
      exact nodup b {} hb.names)
    (fun n f j g i x y => h.unique single n f j g i (h.offers.mp x) (h.offers.mp y))
  exact ⟨ok,fun n f j => (iff n f j).trans h.offers⟩

theorem Plain.clean_iff (h : Plain c) :
    clean (direct c) (walk false (direct c)) = true ↔ ¬ c.Twice := by
  refine ⟨fun ok dup => ?_,fun single => (h.exact single).1⟩
  rw [← h.ordered_eq,dirty dup] at ok
  cases ok

/-- Materialize the walk's answers on precisely the names the inputs offer. -/
def binding (files : Array ObjectFile) : Binding :=
  let rs := rows files.toList
  let keys := Std.HashMap.ofList (rs.flatten.map fun o => (o.name,()))
  ⟨files,keys.filterMap fun n _ => (walk false rs n).winner⟩

theorem Plain.lookup (h : Plain c) (single : ¬ c.Twice) :
    (binding c.files).winners[n]? = some (f,j) ↔ Strong c.files n f j := by
  let keys := Std.HashMap.ofList ((direct c).flatten.map fun o => (o.name,()))
  change (keys.filterMap fun m _ => (walk false (direct c) m).winner)[n]? = _ ↔ _
  rw [Std.HashMap.getElem?_filterMap',Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,_,w⟩
    exact ((h.exact single).2 n f j).mp w
  · intro s
    obtain ⟨os,atRow,mem⟩ := h.offers.mpr s
    have has : n ∈ keys := by
      simp only [keys,Std.HashMap.mem_ofList,List.contains_iff_mem,List.map_map]
      exact List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨os,List.mem_of_getElem? atRow,mem⟩,rfl⟩
    exact ⟨_,Std.HashMap.getElem?_eq_some_iff.mpr ⟨has,rfl⟩,((h.exact single).2 n f j).mpr s⟩

#print axioms Plain.clean_iff
#print axioms Plain.lookup
end LinkReference.Equivalence.DriverBindOrdinary
