import PeScanState

/-! The queue of Bald's walk for GNU ld: a heap, and the sorted list of the names that the files of the command line ask for. -/
open Aeneas Aeneas.Std Result bald_pe_extract_scan
namespace PeScanRust
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The visit, the sweep, the library, the member's offset and the name. -/
abbrev Entry := Std.U64 × Std.Usize × Std.Usize × Std.U64 × Std.Usize

/-- `a` comes before `b`. -/
def Below (a b : Entry) : Prop :=
  a.1.val < b.1.val ∨ (a.1.val = b.1.val ∧ (a.2.1.val < b.2.1.val ∨ (a.2.1.val = b.2.1.val ∧ (a.2.2.1.val < b.2.2.1.val ∨ (a.2.2.1.val = b.2.2.1.val ∧
    (a.2.2.2.1.val < b.2.2.2.1.val ∨ (a.2.2.2.1.val = b.2.2.2.1.val ∧ a.2.2.2.2.val < b.2.2.2.2.val)))))))

theorem Below.trans {a b c : Entry} (h : ¬Below b a) (k : ¬Below c b) : ¬Below c a := by unfold Below at *; omega
theorem Below.irrefl (a : Entry) : ¬Below a a := by unfold Below; omega
theorem Below.not {a b : Entry} (h : Below a b) : ¬Below b a := by unfold Below at *; omega

abbrev ord : core.cmp.Ord Entry := TupleXWVUT.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdUsize core.cmp.OrdUsize core.cmp.OrdU64 core.cmp.OrdUsize

theorem order_u64 (a b : Std.U64) : core.cmp.OrdU64.cmp a b = ok (compare a.val b.val) := rfl
theorem order_usize (a b : Std.Usize) : core.cmp.OrdUsize.cmp a b = ok (compare a.val b.val) := rfl

theorem cmp_is (a b : Entry) : ∃ o, ord.cmp a b = ok o ∧ (o = .lt ↔ Below a b) ∧ (o = .gt ↔ Below b a) := by
  show ∃ o, TupleXWVUT.Insts.CoreCmpOrd.cmp _ _ _ _ _ a b = ok o ∧ _
  unfold TupleXWVUT.Insts.CoreCmpOrd.cmp Below
  simp only [order_u64,order_usize,Std.bind_ok,Nat.compare_eq_eq]
  split
  · split
    · split
      · split
        · exact ⟨_,rfl,by rw [Nat.compare_eq_lt]; omega,by rw [Nat.compare_eq_gt]; omega⟩
        · exact ⟨_,rfl,by rw [Nat.compare_eq_lt]; omega,by rw [Nat.compare_eq_gt]; omega⟩
      · exact ⟨_,rfl,by rw [Nat.compare_eq_lt]; omega,by rw [Nat.compare_eq_gt]; omega⟩
    · exact ⟨_,rfl,by rw [Nat.compare_eq_lt]; omega,by rw [Nat.compare_eq_gt]; omega⟩
  · exact ⟨_,rfl,by rw [Nat.compare_eq_lt]; omega,by rw [Nat.compare_eq_gt]; omega⟩

abbrev rev : core.cmp.Ord (core.cmp.Reverse Entry) := core.cmp.Reverse.Insts.CoreCmpOrd ord
theorem rev_cmp (a b : Entry) : rev.cmp a b = ord.cmp b a := rfl

/-- The least entry comes first. -/
def Up (l : List Entry) : Prop := l.Pairwise fun a b => ¬Below b a

private theorem placed (x : Entry) : ∀ h : List Entry, Up h → ∃ os : List Ordering, h.mapM (rev.cmp · x) = ok os ∧
    let n := (os.takeWhile (· == .gt)).length
    Up (h.take n ++ x :: h.drop n) ∧ (h.take n ++ x :: h.drop n).Perm (x :: h)
  | [], _ => ⟨[],rfl,by simp [Up],by simp⟩
  | y::h, up => by
    obtain ⟨least,rest⟩ := List.pairwise_cons.mp up
    obtain ⟨os,run,sorted,perm⟩ := placed x h rest
    obtain ⟨o,one,_,gt⟩ := cmp_is x y
    refine ⟨o::os,by rw [List.mapM_cons,rev_cmp,one,run]; simp [pure],?_⟩
    by_cases lt : Below y x
    · obtain rfl := gt.mpr lt
      simp only [List.takeWhile_cons,beq_self_eq_true,ite_true,List.length_cons,List.take_succ_cons,List.drop_succ_cons,List.cons_append]
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_,sorted⟩,(perm.cons y).trans (.swap _ _ _)⟩
      rcases List.mem_cons.mp (perm.mem_iff.mp hz) with rfl | m
      · exact lt.not
      · exact least z m
    · have c : (o == .gt) = false := by rw [beq_eq_false_iff_ne]; exact fun e => lt (gt.mp e)
      simp only [List.takeWhile_cons,c,Bool.false_eq_true,ite_false,List.length_nil,List.take_zero,List.drop_zero,List.nil_append]
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_,up⟩,.refl _⟩
      rcases List.mem_cons.mp hz with rfl | m
      · exact lt
      · exact Below.trans lt (least z m)

theorem push_ok {h g : List Entry} {x : Entry} (ran : alloc.collections.binary_heap.BinaryHeap.push (A := alloc.alloc.Global) rev h x = ok g) :
    Up g ∧ g.Perm (x :: h) := by
  have all (l : List Entry) : ∀ h : List Entry, Up h → ∃ g : List Entry, l.foldlM (fun (h : List Entry) x => do
      let orders ← h.mapM (rev.cmp · x)
      let n := (orders.takeWhile (· == .gt)).length
      ok (h.take n ++ x :: h.drop n)) h = ok g ∧ Up g ∧ g.Perm (l ++ h) := by
    induction l with
    | nil => exact fun h up => ⟨h,rfl,up,.refl _⟩
    | cons x l ih =>
      intro h up
      obtain ⟨os,orders,a,b⟩ := placed x h up
      obtain ⟨g,run,sorted,perm⟩ := ih _ a
      refine ⟨g,?_,sorted,perm.trans ((List.Perm.append_left l b).trans List.perm_middle)⟩
      rw [List.foldlM_cons,orders,Std.bind_ok]
      exact (Std.bind_ok _ _).trans run
  obtain ⟨g',run,sorted,perm⟩ := all (core.slice.Slice.ties (x :: h)).val [] .nil
  rw [List.append_nil] at perm
  cases same (run.symm.trans ran)
  exact ⟨sorted,perm.trans (core.slice.Slice.ties (x :: h)).property⟩

theorem Up.first {x : Entry} {l : List Entry} (up : Up (x::l)) : (∀ e ∈ l, ¬Below e x) ∧ Up l := List.pairwise_cons.mp up

end PeScanRust
