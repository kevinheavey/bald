import SystemLinkResolve

/-! The libraries that a program loads without naming them, and what all of them demand of the link. -/
namespace SystemLink
open Std

/-! ## Libraries behind others -/

/-- The loader finds this library, which is not one of the link, by following the needed names. -/
inductive Resolved.Loads (r : Resolved) (from_ : List SharedFile) : SharedFile → Prop
  | first {user lib : SharedFile} (source : user ∈ r.libraries) (mem : lib ∈ from_) (new : ∀ l ∈ r.libraries, l.soname ≠ lib.soname)
      (named : lib.soname ∈ user.needed) : Loads r from_ lib
  | next {user lib : SharedFile} (source : Loads r from_ user) (mem : lib ∈ from_) (new : ∀ l ∈ r.libraries, l.soname ≠ lib.soname)
      (named : lib.soname ∈ user.needed) : Loads r from_ lib

private theorem rounds {α β : Type} (f : List α → List α) : ∀ (xs : List β) (init : List α), xs.foldl (fun s _ => f s) init = Nat.repeat f xs.length init
  | [], _ => rfl
  | _::xs, init => by
    rw [List.foldl_cons,rounds f xs]
    have swap : ∀ n s, Nat.repeat f n (f s) = f (Nat.repeat f n s) := by
      intro n s; induction n with
      | zero => rfl
      | succ n ih => exact congrArg f ih
    exact swap _ _

/-- Growing sublists of a list stop growing after as many rounds as it has members. -/
private theorem settled {α : Type} {f : List α → List α} {xs : List α} (sub : ∀ s, (f s).Sublist xs)
    (grow : ∀ s t, (∀ x ∈ s, x ∈ t) → (f s).Sublist (f t)) : f (Nat.repeat f xs.length []) = Nat.repeat f xs.length [] := by
  have up : ∀ n, (Nat.repeat f n []).Sublist (Nat.repeat f (n+1) []) := by
    intro n; induction n with
    | zero => exact List.nil_sublist _
    | succ n ih => exact grow _ _ fun x h => ih.subset h
  have far : ∀ n, n ≤ (Nat.repeat f n []).length ∨ Nat.repeat f (n+1) [] = Nat.repeat f n [] := by
    intro n; induction n with
    | zero => exact .inl (Nat.zero_le _)
    | succ n ih =>
      rcases ih with ih | ih
      · by_cases same : (Nat.repeat f n []).length = (Nat.repeat f (n+1) []).length
        · exact .inr (congrArg f ((up n).eq_of_length same).symm)
        · have := (up n).length_le
          exact .inl (by omega)
      · exact .inr (congrArg f ih)
  rcases far xs.length with full | done
  · have whole : (Nat.repeat f xs.length []).Sublist xs := by
      cases xs with
      | nil => exact List.nil_sublist _
      | cons x xs => exact sub _
    have a := whole.eq_of_length (Nat.le_antisymm whole.length_le full)
    have b := (sub (Nat.repeat f xs.length [])).eq_of_length (Nat.le_antisymm (sub _).length_le
      (Nat.le_trans full (up _).length_le))
    exact b.trans a.symm
  · exact done

theorem Resolved.indirect_iff {r : Resolved} {inputs : List Input} {lib : SharedFile} :
    lib ∈ r.indirect inputs ↔ r.Loads (shareds inputs) lib := by
  unfold indirect
  dsimp only
  generalize hrest : (shareds inputs).filter (fun l => !r.libraries.any (·.soname == l.soname)) = rest
  have fresh : ∀ l, l ∈ rest ↔ l ∈ shareds inputs ∧ ∀ k ∈ r.libraries, k.soname ≠ l.soname := fun l => by
    rw [← hrest,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,Array.any_eq_true']
    simp
  let f := fun found : List SharedFile => rest.filter fun l => (r.libraries.toList ++ found).any (·.needed.contains l.soname)
  have step : ∀ s l, l ∈ f s ↔ l ∈ rest ∧ ∃ b, (b ∈ r.libraries ∨ b ∈ s) ∧ l.soname ∈ b.needed := fun s l => by
    simp only [f,List.mem_filter,List.any_eq_true,List.mem_append,Array.mem_toList_iff,List.contains_iff_mem]
  change lib ∈ rest.foldl (fun s _ => f s) [] ↔ _
  rw [rounds]
  constructor
  · generalize rest.length = n
    intro mem
    induction n generalizing lib with
    | zero => cases mem
    | succ n ih =>
      obtain ⟨here,b,from_,named⟩ := (step _ _).mp mem
      obtain ⟨inputs_,new⟩ := (fresh _).mp here
      exact from_.elim (.first · inputs_ new named) fun h => .next (ih h) inputs_ new named
  · have fixed : f (Nat.repeat f rest.length []) = Nat.repeat f rest.length [] := settled (fun _ => List.filter_sublist) fun s t sub => by
      have : f s = (f t).filter fun l => (r.libraries.toList ++ s).any (·.needed.contains l.soname) := by
        simp only [f,List.filter_filter]
        refine List.filter_congr fun l _ => ?_
        rw [Bool.eq_iff_iff,Bool.and_eq_true]
        refine ⟨fun h => ⟨h,?_⟩,And.left⟩
        obtain ⟨b,hb,named⟩ := List.any_eq_true.mp h
        exact List.any_eq_true.mpr ⟨b,(List.mem_append.mp hb).elim (List.mem_append_left _) fun h => List.mem_append_right _ (sub b h),named⟩
      rw [this]; exact List.filter_sublist
    intro h
    induction h with
    | first from_ mem new named => rw [← fixed]; exact (step _ _).mpr ⟨(fresh _).mpr ⟨mem,new⟩,_,.inl from_,named⟩
    | next _ mem new named ih => rw [← fixed]; exact (step _ _).mpr ⟨(fresh _).mpr ⟨mem,new⟩,_,.inr ih,named⟩

/-- A library that counts although the link leaves it out. -/
def Resolved.Beside (r : Resolved) (lld : Bool) (inputs : List Input) (lib : SharedFile) : Prop :=
  if lld then lib ∈ shareds inputs ∧ ∀ l ∈ r.libraries, l.soname ≠ lib.soname else r.Loads (shareds inputs) lib

theorem Resolved.around_iff {r : Resolved} {lld : Bool} {inputs : List Input} {lib : SharedFile} :
    lib ∈ r.around lld inputs ↔ r.Beside lld inputs lib := by
  unfold around Beside
  split
  · rw [List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,Array.any_eq_true']
    simp
  · exact indirect_iff

/-! ## What libraries leave open -/

/-- A definition answers to its name with its version. It answers to the plain name if it is
the default version, or if old versions count too. -/
def SharedSymbol.Answers (old : Bool) (s : SharedSymbol) (n : String) : Prop :=
  s.defined = true ∧ (n = s.wanted ∨ (s.hidden = false ∨ old = true) ∧ n = s.name)

/-- In a finished link, a library with all its dependencies at hand has every name that it cannot do without: from
another library, or from the objects or the layout, unless an object needs it too. This also holds for the libraries beside the link. -/
theorem Resolved.complete_exact {r : Resolved} {lld checked : Bool} {inputs : List Input} {ignored : List String}
    (ok : r.complete lld checked inputs ignored = .ok ()) {lib : SharedFile} (mem : lib ∈ r.libraries ∨ r.Beside lld inputs lib)
    (deps : ∀ n ∈ lib.needed, ∃ l, (l ∈ r.libraries ∨ r.Beside lld inputs l) ∧ l.soname = n)
    {s : SharedSymbol} (hs : s ∈ lib.symbols) (open_ : s.defined = false) (strong : s.binding ≠ 2) (counts : s.name ∉ ignored) :
    (∃ l ∈ r.libraries, ∃ d ∈ l.symbols, d.Answers false s.wanted) ∨
    (∃ l, r.Beside lld inputs l ∧ ∃ d ∈ l.symbols, d.Answers (!lld) s.wanted) ∨
    (∃ k, r.index[s.wanted]? = some k ∧ ((r.globals[k]!).own = true ∨ checked = true ∧ (r.globals[k]!).firm = true)) ∨ s.name ∈ layoutNames := by
  unfold complete at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i none_
  by_cases found : (∃ l ∈ r.libraries, ∃ d ∈ l.symbols, d.Answers false s.wanted) ∨
      ∃ l, r.Beside lld inputs l ∧ ∃ d ∈ l.symbols, d.Answers (!lld) s.wanted
  · exact found.elim .inl (.inr ∘ .inl)
  refine .inr (.inr ?_)
  have known : ∀ l, l ∈ r.libraries.toList ++ r.around lld inputs ↔ l ∈ r.libraries ∨ r.Beside lld inputs l := fun l => by
    simp [around_iff]
  have pass := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp none_ lib (List.mem_filter.mpr
    ⟨(known lib).mpr mem,List.all_eq_true.mpr fun n hn => by
      obtain ⟨l,hl,eq⟩ := deps n hn
      exact List.any_eq_true.mpr ⟨l,(known l).mpr hl,beq_iff_eq.mpr eq⟩⟩))) s (Array.mem_toList_iff.mpr hs)
  simp only [Bool.not_eq_true',Bool.not_eq_false,Bool.or_eq_true,open_,Bool.false_eq_true,false_or,beq_iff_eq,strong,List.contains_iff_mem,
    counts,HashSet.contains_iff_mem,HashSet.mem_ofList,List.mem_append,List.mem_flatMap,Array.mem_toList_iff,Array.mem_filter] at pass
  rcases pass with ((⟨l,hl,d,⟨hd,defined⟩,name⟩ | ⟨l,hl,d,⟨hd,defined⟩,name⟩) | own) | layout
  · refine absurd (.inl ⟨l,hl,d,hd,defined,?_⟩) found
    cases h : d.hidden <;> simp [h] at name ⊢ <;> grind
  · refine absurd (.inr ⟨l,around_iff.mp hl,d,hd,defined,?_⟩) found
    cases lld <;> cases h : d.hidden <;> simp [h] at name ⊢ <;> grind
  · obtain ⟨k,at_,own⟩ := (Option.any_eq_true _ _).mp own
    exact .inl ⟨k,at_,by simpa using own⟩
  · exact .inr layout

end SystemLink
