import SymbolStep

/-! All occurrences of one name, in the order of a walk. The result depends
only on which definitions there are: the strong one, else the largest
tentative size, else the weak definition that was loaded first. With
--allow-multiple-definition it is the strong one that was loaded first. -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace bald_resolve_walk
open bald_input_types (ObjectFile InputSymbolId)
open bald_resolve_types (Definition)
variable {σ : Type} [Foreign σ]

/-- One symbol with the name. -/
structure Visit (σ : Type) [Foreign σ] where
  source : InputSymbolId
  file : ObjectFile (σ := σ)
  sym : bald_elf_abi.Sym
  gone : Bool

namespace Visit
def live (o : Visit σ) : Bool := o.sym.st_shndx.val != 0 && !o.gone
def tentative (o : Visit σ) : Bool := o.live && o.sym.st_shndx.val == 0xfff2
def weak (o : Visit σ) : Bool := o.live && o.sym.st_shndx.val != 0xfff2 && o.sym.st_info.val / 16 == 2
def strong (o : Visit σ) : Bool := o.live && o.sym.st_shndx.val != 0xfff2 && o.sym.st_info.val / 16 != 2
end Visit

/-- The global while nothing defines it. -/
def start : Choice := ⟨0,.WeakUndef⟩

/-- The steps of a walk, with whether any of them reported a collision. -/
inductive Steps (files : Slice (ObjectFile (σ := σ))) (many : Bool) : List (Visit σ) → Choice → Bool → Prop
  | nil : Steps files many [] start false
  | snoc {os o c next hit clash} : Steps files many os c clash →
      Step files many (show Std.U32 from o.source.file).val o.file o.sym o.gone (show Std.U32 from o.source.sym).val c next hit →
      Steps files many (os ++ [o]) next (clash || hit)

/-- The larger of two numbers in a list, or zero. -/
def largest (xs : List Nat) : Nat := xs.foldl max 0

/-- The symbol that was loaded first. -/
def first (turn : Visit σ → Nat) (rest : List (Visit σ)) (x : Visit σ) : Visit σ :=
  rest.foldl (fun old new => if turn new < turn old then new else old) x

/-- The result of a walk. `turn` numbers the files in the order in which they were loaded. -/
def Settled (turn : Visit σ → Nat) (many : Bool) (os : List (Visit σ)) (c : Choice) : Prop :=
  match os.filter (·.strong) with
  | s :: rest => c = ⟨3,.Section (if many then first turn rest s else s).source⟩
  | [] =>
    if os.filter (·.tentative) ≠ [] then ∃ size align, c = ⟨2,.Common size align⟩ ∧
        size.val = largest ((os.filter (·.tentative)).map (·.sym.st_size.val)) ∧
        align.val = largest ((os.filter (·.tentative)).map (·.sym.st_value.val))
    else match os.filter (·.weak) with
      | w :: ws => c = ⟨1,.Section (first turn ws w).source⟩
      | [] => c = start

private theorem largest_snoc (xs : List Nat) (x : Nat) : largest (xs ++ [x]) = max (largest xs) x := by
  simp [largest]

private theorem bigger (a b : Std.U64) : (core.cmp.impls.OrdU64.max a b).val = max a.val b.val :=
  core.cmp.impls.OrdU64.max_val a b

private theorem ceil (k : Nat) : UScalar.ceilPow2 (2^k) = 2^k := by
  unfold UScalar.ceilPow2
  cases k with
  | zero => rfl
  | succ k =>
    have pos : 1 ≤ 2^k := Nat.one_le_two_pow
    have twice : 2^(k+1) = 2 * 2^k := by omega
    rw [ite_eq_right (by omega)]
    have : (2^(k+1)-1).log2 = k := (Nat.log2_eq_iff (by omega)).mpr (by omega)
    rw [this]

private theorem rounded {raw align : Std.U64} (h : Rounds raw align) (power : ∃ k < 64, raw.val = 2^k) : align = raw := by
  obtain ⟨a,round,get⟩ := h
  obtain ⟨k,small,is⟩ := power
  simp only [bald_arithmetic.Pow2Alignment.get,ok.injEq] at get
  subst get
  obtain ⟨top,shift⟩ : ∃ top : Std.U64, (1#u64 <<< 63#i32 : Result Std.U64) = ok top := ⟨_,rfl⟩
  simp only [bald_arithmetic.Pow2Alignment.round_up_saturating,lift,shift,bind_ok] at round
  have fits : (2:Nat)^k < 2^64 := Nat.pow_lt_pow_right (by decide) small
  have value := UScalar.tryMkOpt_eq .U64 (UScalar.ceilPow2 raw.val)
  rw [is,ceil] at value
  have there : core.num.U64.checked_next_power_of_two raw = UScalar.tryMkOpt .U64 (2^k) := by
    rw [← ceil k,← is]; rfl
  rw [there] at round
  cases made : UScalar.tryMkOpt .U64 (2^k) with
  | none =>
    rw [made] at value
    exact absurd ((UScalar.check_bounds_eq_inBounds .U64 _).mpr fits) (by simpa using value)
  | some b =>
    rw [made] at value round
    simp only [core.option.Option.unwrap_or,ok.injEq] at round
    subst round
    exact UScalar.eq_of_val_eq (value.1.trans is.symm)

private theorem kept_ (turn : Visit σ → Nat) (rest : List (Visit σ)) (x : Visit σ) :
    first turn rest x ∈ x :: rest := by
  unfold first
  induction rest generalizing x with
  | nil => simp
  | cons y rest ih =>
    rw [List.foldl_cons]
    split
    · exact List.mem_cons_of_mem _ (ih y)
    · rcases List.mem_cons.mp (ih x) with h | h
      · rw [h]; simp
      · simp [h]

/-- Two definitions between which the order of loading decides. -/
def Rivals (many : Bool) (p o : Visit σ) : Prop :=
  p.weak = true ∧ o.weak = true ∨ many = true ∧ p.strong = true ∧ o.strong = true

/-- Any walk settles as `Settled` says, if the load order that Bald asks for is
that of `turn`, and reports a collision exactly for a second strong definition. -/
theorem settled (files : Slice (ObjectFile (σ := σ))) (turn : Visit σ → Nat)
    {os : List (Visit σ)} {c : Choice} {clash : Bool} {many : Bool} (walk : Steps files many os c clash)
    (own : ∀ o ∈ os, files.val[(show Std.U32 from o.source.file).val]? = some o.file)
    (order : ∀ before o after, os = before ++ o :: after → ∀ p ∈ before, Rivals many p o →
      bald_input_origin.Origin.loaded_before o.file.origin p.file.origin = ok (decide (turn o < turn p)))
    (powers : ∀ o ∈ os, o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k) :
    Settled turn many os c ∧ (clash = true ↔ 2 ≤ (os.filter (·.strong)).length) := by
  induction walk with
  | nil => simp [Settled]
  | @snoc os o c next hit clash _ step ih =>
    have ih := ih (fun o m => own o (List.mem_append_left _ m))
      (fun b x a e => order b x (a ++ [o]) (by simp [e])) (fun o m => powers o (List.mem_append_left _ m))
    obtain ⟨so,report⟩ := ih
    have adds (p : Visit σ → Bool) : (os ++ [o]).filter p = os.filter p ++ if p o then [o] else [] := by
      by_cases h : p o <;> simp [h]
    cases step with
    | keep why =>
      have dead : o.live = false := by rcases why with w | w <;> simp [Visit.live,w]
      have a : o.strong = false := by simp [Visit.strong,dead]
      have b : o.tentative = false := by simp [Visit.tentative,dead]
      have d : o.weak = false := by simp [Visit.weak,dead]
      simp only [Settled,adds,a,b,d,Bool.false_eq_true,ite_false,List.append_nil,Bool.or_false]
      exact ⟨so,report⟩
    | @tentative align common live rounds =>
      have alive : o.live = true := by simp [Visit.live,common,live]
      have a : o.strong = false := by simp [Visit.strong,common]
      have b : o.tentative = true := by simp [Visit.tentative,alive,common]
      have d : o.weak = false := by simp [Visit.weak,common]
      have same (r : c.rank ≠ 3) := rounded (rounds r) (powers o (by simp) b)
      refine ⟨?_,by simpa [adds,a] using report⟩
      simp only [Settled,adds,a,b,d,Bool.false_eq_true,ite_false,ite_true,List.append_nil] at so ⊢
      split
      · next s _ eq =>
        simp only [eq] at so
        rw [so]; rfl
      · next eq =>
        simp only [eq] at so
        rw [ite_eq_left (by simp)]
        split at so
        · obtain ⟨size,al,rfl,hs,ha⟩ := so
          have same := same (by simp)
          exact ⟨_,_,rfl,by simp [hs,largest_snoc],by simp [ha,largest_snoc,same]⟩
        · next none_ =>
          have none_ : os.filter (·.tentative) = [] := by simpa using none_
          have low : c.rank ≠ 3 ∧ c.rank ≠ 2 := by
            split at so <;> rw [so] <;> simp [start]
          have same := same low.1
          refine ⟨core.cmp.impls.OrdU64.max 0#u64 o.sym.st_size,core.cmp.impls.OrdU64.max 0#u64 align,?_,?_,?_⟩
          · unfold allot
            split <;> simp_all
          · simp [none_,largest]
          · simp [none_,largest,same]
    | @definition source earlier present plain live file sym asked =>
      have source_ : source = o.source := by
        have e1 : source.file = o.source.file := UScalar.eq_of_val_eq file
        have e2 : source.sym = o.source.sym := UScalar.eq_of_val_eq sym
        cases source; cases hs : o.source; simp_all
      subst source_
      have alive : o.live = true := by simp [Visit.live,present,live]
      have b : o.tentative = false := by simp [Visit.tentative,plain]
      by_cases w : o.sym.st_info.val / 16 = 2
      · have a : o.strong = false := by simp [Visit.strong,w]
        have d : o.weak = true := by simp [Visit.weak,alive,plain,w]
        have flag : (o.sym.st_info.val / 16 == 2) = true := by simp [w]
        rw [flag] at *
        have silent : (define c o.source true earlier many).2 = false := by unfold define; split <;> simp
        refine ⟨?_,by simpa [adds,a,silent] using report⟩
        simp only [Settled,adds,a,b,d,Bool.false_eq_true,ite_false,ite_true,List.append_nil] at so ⊢
        split
        · next s _ eq =>
          simp only [eq] at so
          rw [so]; rfl
        · next eq =>
          simp only [eq] at so
          split at so
          · next some_ =>
            rw [ite_eq_left some_]
            obtain ⟨size,al,rfl,hs,ha⟩ := so
            exact ⟨size,al,rfl,hs,ha⟩
          · next none_ =>
            rw [ite_eq_right none_]
            cases ws : os.filter (·.weak) with
            | nil =>
              simp only [ws] at so
              rw [so]; rfl
            | cons first rest =>
              simp only [ws] at so
              have held := kept_ turn rest first
              rw [← ws,List.mem_filter] at held
              generalize now : bald_resolve_walk.first turn rest first = old at so held
              have ran := asked old.source old.file (by rw [so]) (.inl ⟨by rw [so],by simp [w]⟩) (own old (List.mem_append_left _ held.1))
              rw [order os o [] rfl old held.1 (.inl ⟨held.2,d⟩)] at ran
              have ran : decide (turn o < turn old) = earlier := by simpa using ran
              rw [so,← ran]
              unfold bald_resolve_walk.first at now ⊢
              simp only [List.cons_append,List.foldl_append,List.foldl_cons,List.foldl_nil,now,define]
              by_cases t : turn o < turn old <;> simp [t]
      · have a : o.strong = true := by simp [Visit.strong,alive,plain,w]
        have flag : (o.sym.st_info.val / 16 == 2) = false := by simp [w]
        rw [flag] at *
        cases eq : os.filter (·.strong) with
        | cons s rest =>
          simp only [Settled,eq] at so
          have hit : (define c o.source false earlier many).2 = true := by rw [so]; rfl
          refine ⟨?_,by simp [adds,a,eq,hit]⟩
          simp only [Settled,adds,a,eq,ite_true,List.cons_append]
          cases many with
          | false => rw [so]; rfl
          | true =>
            simp only [ite_true] at so ⊢
            have held := kept_ turn rest s
            rw [← eq,List.mem_filter] at held
            generalize now : first turn rest s = old at so held
            have ran := asked old.source old.file (by rw [so]) (.inr ⟨by rw [so],by simp [w],rfl⟩) (own old (List.mem_append_left _ held.1))
            rw [order os o [] rfl old held.1 (.inr ⟨rfl,held.2,a⟩)] at ran
            have ran : decide (turn o < turn old) = earlier := by simpa using ran
            rw [so,← ran]
            unfold first at now ⊢
            simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,now,define]
            by_cases t : turn o < turn old <;> simp [t]
        | nil =>
          have low : c.rank < 3 := by
            simp only [Settled,eq] at so
            split at so
            · obtain ⟨_,_,rfl,_⟩ := so; simp
            · split at so <;> rw [so] <;> simp [start]
          have result : define c o.source false earlier many = (⟨3,.Section o.source⟩,false) := by
            have : c.rank = 0 ∨ c.rank = 1 ∨ c.rank = 2 := by omega
            rcases this with r | r | r <;> simp [define,r]
          rw [eq] at report
          simp [Settled,adds,a,eq,result] at report ⊢
          exact ⟨by simp [first],report⟩

#print axioms settled
end bald_resolve_walk
