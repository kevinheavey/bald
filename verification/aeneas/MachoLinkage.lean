import MachoObjectChecks
import MachoLinkReadObject
import MachoNameDriver

/-! Which names of an object the search of archives looks at, as defined and as wanted, are what the claim says of them (`ObjectFile.summary`). -/
open Aeneas Aeneas.Std Result bald_macho_object_checks
open bald_macho_types (Nlist64)
open MachoLink (Claim Symbol Location ObjectFile Candidate)
open MachoLink.Read (Row readSymbol symbolLocation)
namespace MachoLinkage
set_option linter.unusedSimpArgs false

/-- A row of the symbol table, as Bald has it and as the Lean linker reads it. The section of an undefined symbol is zero. The Lean linker does not look at that,
and Bald takes no notice of a symbol with another. -/
structure Same (y : Nlist64) (r : Row) : Prop where
  type : r.type = y.n_type.val
  value : r.value = y.n_value.val
  section_ : r.kind = 0 → y.n_sect.val = 0

/-- What a symbol means to other files. -/
def means (s : Symbol) : linkage.Linkage :=
  if s.external then match s.location with
    | .undefined => .Undefined
    | .alias _ => .Indirect
    | _ => .Defined
  else .Own

theorem masks (v : Std.U8) (m : Std.U8) : ((v &&& m) != 0#u8) = (v.val &&& m.val != 0) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,UScalar.eq_equiv,UScalar.val_and]; rfl

theorem n_stab_val : bald_macho_types.N_STAB.val = 224 := by unfold bald_macho_types.N_STAB; rfl
theorem n_ext_val : bald_macho_types.N_EXT.val = 1 := by unfold bald_macho_types.N_EXT; rfl
theorem n_type_val : bald_macho_types.N_TYPE.val = 14 := by unfold bald_macho_types.N_TYPE; rfl

/-- **What Bald makes of a symbol** is what it means to other files. Rows for debuggers mean nothing. -/
theorem linkage_is {y : Nlist64} {r : Row} (h : Same y r) {sections : Array MachoLink.Section} {s : Symbol} (read : readSymbol r sections = .ok s) :
    linkage.linkage y = ok (if r.stab then .Own else means s) := by
  have stab : bald_macho_types.Nlist64.is_stab y = ok r.stab := by
    simp only [bald_macho_types.Nlist64.is_stab,lift,bind_ok,bind_tc_ok,masks,n_stab_val]; rw [Row.stab,h.type]
  have ext : bald_macho_types.Nlist64.is_ext y = ok r.external := by
    simp only [bald_macho_types.Nlist64.is_ext,lift,bind_ok,bind_tc_ok,masks,n_ext_val]; rw [Row.external,h.type]
  have kind : bald_macho_types.Nlist64.n_type_field y = ok (y.n_type &&& bald_macho_types.N_TYPE) := by
    simp only [bald_macho_types.Nlist64.n_type_field,lift,bind_ok,bind_tc_ok]
  have same : (y.n_type &&& bald_macho_types.N_TYPE).val = r.kind := by rw [UScalar.val_and,n_type_val,← h.type]; rfl
  unfold linkage.linkage
  simp only [stab,ext,kind,bind_ok,bind_tc_ok]
  cases r.stab with
  | true => rfl
  | false =>
  obtain ⟨location,at_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  cases read
  unfold means
  cases r.external with
  | false => rfl
  | true =>
  have is {k : Std.U8} (e : r.kind = k.val) : y.n_type &&& bald_macho_types.N_TYPE = k := by rw [UScalar.eq_equiv,same,e]
  unfold symbolLocation at at_
  split at at_
  · rename_i k
    rw [is (k := 0#u8) k]
    have : y.n_sect = 0#u8 := by rw [UScalar.eq_equiv]; exact h.section_ k
    have value : y.n_value = 0#u64 ↔ r.value = 0 := by rw [UScalar.eq_equiv,h.value]; rfl
    simp only [this,value,ite_true]
    split at at_ <;> rename_i v <;> cases at_
    · simp only [beq_iff_eq] at v
      change (if r.value = 0 then ok linkage.Linkage.Undefined else ok .Defined) = _
      rw [ite_eq_left v]; rfl
    · simp only [beq_iff_eq] at v
      change (if r.value = 0 then ok linkage.Linkage.Undefined else ok .Defined) = _
      rw [ite_eq_right v]; rfl
  · rename_i k; cases at_; rw [is (k := 2#u8) k]; rfl
  · rename_i k; cases at_; rw [is (k := 10#u8) k]; rfl
  · rename_i k
    split at at_
    · obtain ⟨_,_,at_⟩ := CoreLink.bind_ok.mp at_
      obtain ⟨_,_,at_⟩ := CoreLink.bind_ok.mp at_
      cases at_; rw [is (k := 14#u8) k]; rfl
    · cases at_
  · cases at_

/-! ## All symbols of an object -/

variable {T : Type}

/-- What one symbol adds to what the search sees as defined and as wanted: its name, and the name that it stands for. -/
def defined : linkage.Linkage × T × T → Option T
  | (.Defined,n,_) | (.Indirect,n,_) => some n
  | _ => none

def wanted : linkage.Linkage × T × T → Option T
  | (.Undefined,n,_) => some n
  | (.Indirect,_,t) => some t
  | _ => none

/-- A row as Bald sees it, and the symbol that it is to the Lean linker, which drops rows for debuggers. -/
def Seen (f : String → T) (x : linkage.Linkage × T × T) : Option Symbol → Prop
  | none => x.1 = .Own
  | some s => x.1 = means s ∧ x.2.1 = f s.name ∧ ∀ t, s.location = .alias t → x.2.2 = f t

theorem defined_one {f : String → T} {x : linkage.Linkage × T × T} {s : Symbol} (h : Seen f x (some s)) : defined x = s.claim.map fun _ => f s.name := by
  obtain ⟨k,n,t⟩ := x
  obtain ⟨rfl,rfl,_⟩ := h
  unfold Symbol.claim means
  cases s.external <;> cases s.location <;> rfl

/-- What a symbol of the Lean linker refers to so that archives are searched for it. -/
def refers (s : Symbol) : Option String :=
  match s.location with
  | .undefined => if s.external then some s.name else none
  | .alias t => some t
  | _ => none

theorem wanted_one {f : String → T} {x : linkage.Linkage × T × T} {s : Symbol} (h : Seen f x (some s)) (seen : ∀ t, s.location = .alias t → s.external = true) :
    wanted x = (refers s).map f := by
  obtain ⟨k,n,t⟩ := x
  obtain ⟨rfl,rfl,other⟩ := h
  unfold means refers
  dsimp only at other
  cases l : s.location with
  | «alias» u => rw [seen u l]; simp only [ite_true,wanted,other u l,Option.map_some]
  | _ => cases s.external <;> rfl

theorem numbered {α β γ : Type} {g : Nat → α → Option β} {p : β → γ} {q : α → Option γ} (each : ∀ i s, (g i s).map p = q s) (l : List α) :
    ((l.mapIdx g).filterMap id).map p = l.filterMap q := by
  induction l generalizing g with
  | nil => rfl
  | cons s l ih =>
    have := ih (g := fun i => g (i+1)) fun i s => each (i+1) s
    rw [List.mapIdx_cons,List.filterMap_cons,List.filterMap_cons,← each 0 s,← this]
    cases g 0 s <;> rfl

/-- **The names that archives are searched for and by.** -/
theorem names_searched {f : String → T} {rows : List (linkage.Linkage × T × T)} {read : List (Option Symbol)} (same : List.Forall₂ (Seen f) rows read)
    {o : ObjectFile} (symbols : read.filterMap id = o.symbols.toList) (seen : ∀ s ∈ o.symbols.toList, ∀ t, s.location = .alias t → s.external = true)
    {path : String} {always : Bool} {position : Nat} :
    let c := Candidate.new path (.ok o) always position
    rows.filterMap defined = MachoNameDriver.defs f c ∧ rows.filterMap wanted = MachoNameDriver.asks f c := by
  intro c
  have same_ : ∀ {p : linkage.Linkage × T × T → Option T} {q : Symbol → Option T}, (∀ x, x.1 = .Own → p x = none) →
      (∀ x s, s ∈ o.symbols.toList → Seen f x (some s) → p x = q s) → rows.filterMap p = o.symbols.toList.filterMap q := by
    intro p q none_ some_
    rw [← symbols] at some_ ⊢
    clear symbols seen
    induction same with
    | nil => rfl
    | @cons x s _ rest h _ ih =>
      cases s with
      | none =>
        rw [List.filterMap_cons_none (none_ x h),List.filterMap_cons_none (by rfl)]
        exact ih fun x s hs => some_ x s (by simpa using hs)
      | some s =>
        have one := some_ x s (by simp) h
        rw [List.filterMap_cons (f := id),List.filterMap_cons,one]
        dsimp only [id]
        rw [List.filterMap_cons,ih fun x s hs => some_ x s (by simp only [List.filterMap_cons,id]; exact List.mem_cons_of_mem _ hs)]
  constructor
  · rw [same_ (q := fun s => s.claim.map fun _ => f s.name) (fun x h => by obtain ⟨k,n,t⟩ := x; cases h; rfl) fun x s _ h => defined_one h]
    simp only [c,MachoNameDriver.defs,Candidate.new,ObjectFile.summary,Array.toList_filterMap,Array.toList_mapIdx]
    exact (numbered (fun i s => by cases s.claim <;> rfl) _).symm
  · rw [same_ (q := fun s => (refers s).map f) (fun x h => by obtain ⟨k,n,t⟩ := x; cases h; rfl) fun x s hs h => wanted_one h (seen s hs)]
    simp only [c,MachoNameDriver.asks,Candidate.new,ObjectFile.summary,Array.toList_filterMap,Array.toList_mapIdx]
    rw [List.filter_eq_self.mpr]
    · exact (numbered (fun i s => by unfold refers; cases s.location <;> cases s.external <;> rfl) _).symm
    · intro d hd
      obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp hd
      obtain ⟨i,lt,rfl⟩ := List.mem_mapIdx.mp hx
      dsimp only [id] at e
      split at e
      · split at e <;> cases e; rfl
      · cases e; rfl
      · cases e

#print axioms linkage_is
#print axioms names_searched
end MachoLinkage
