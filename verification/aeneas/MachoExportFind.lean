import MachoExportNode

/-! A patch looks up single names in the export trie of the image that it changes. -/
open Aeneas Aeneas.Std Result ControlFlow
open MachoLink (Export)
open MachoLink.Tables (readUleb)
open MachoLink.Tables.Trie (children visit walk)
open LinkBytes (bytes raw)
namespace MachoExportFind
set_option linter.unusedSimpArgs false

/-- The labels and children of a node whose edges start at `q`, as the reference reads them. Each label comes with
the path before it. -/
def below (b : ByteArray) (path : List UInt8) (q : Nat) : Option (List (List UInt8 × Nat)) :=
  (CoreLink.field b q 1).toOption.bind fun k => (children b path k (q+1)).toOption

/-- Follow `whole` from the node at `p`, which `path` leads to. The answer is the export at its end, or that there is
none. No answer means that a node on the way cannot be read. No other node matters. -/
def seek (b : ByteArray) (whole : List UInt8) : Nat → List UInt8 → Nat → Option (Option Export)
  | 0, _, _ => none
  | fuel+1, path, p => (start b path p).bind fun (here,q) =>
    if path = whole then some here
    else (below b path q).bind fun kids => match pick (whole.drop path.length) path kids with
      | none => some none
      | some (next,c) => seek b whole fuel next c

theorem below_read (wide : Wide) (d rest : Slice Std.U8) (path : List UInt8) (q : Std.Usize) :
    ∃ r, bald_macho_incr_exports.matching_edge d q rest = ok r ∧ match below (bytes d.val) path q.val with
      | none => r = none
      | some kids => ∃ o, r = some o ∧
          o.map (fun (l,c) => (path.length + l.val,c.val)) = (pick (rest.val.map raw) path kids).map fun (w,c) => (w.length,c) := by
  unfold bald_macho_incr_exports.matching_edge below
  by_cases h : q.val < d.val.length
  · have one : CoreLink.field (bytes d.val) q.val 1 = .ok d.val[q.val].val := by
      rw [LinkFields.field_unsigned _ _ _ (by omega),Stub.single _ _ h]; simp [Stub.unsigned]
    have cap := d.property
    obtain ⟨p,add,wadd,pv⟩ := Straight.plusSize q 1#usize (by change _ + 1 ≤ _; omega)
    have pv : p.val = q.val + 1 := pv
    obtain ⟨r,run,is⟩ := edges_read wide d rest path d.val[q.val].val d.val[q.val] p none rfl
    rw [pv] at is
    refine ⟨r,?_,?_⟩
    · simp [core.slice.Slice.get,core.slice.index.Usize.get,h,core.option.Try.branch,add,wadd,run,lift]
    · rw [one]; exact is
  · refine ⟨none,?_,?_⟩
    · simp [core.slice.Slice.get,core.slice.index.Usize.get,h,core.option.Try.branch,core.option.FromResidual.from_residual]
    · have : ¬ q.val + 1 ≤ d.val.length := by omega
      simp [CoreLink.field,this,Except.toOption]

theorem seek_read (wide : Wide) (d sought : Slice Std.U8) : ∀ (fuel : Nat) (p at_ : Std.Usize), at_.val ≤ sought.val.length →
    sought.val.length - at_.val < fuel →
    ∃ r, bald_macho_incr_exports.lookup_loop d sought p at_ = ok r ∧
      r.map (Option.map (exported (sought.val.map raw))) = seek (bytes d.val) (sought.val.map raw) fuel ((sought.val.map raw).take at_.val) p.val
  | 0, _, _, _, small => by omega
  | fuel+1, p, at_, within, small => by
    generalize whole_ : sought.val.map raw = whole
    have len : whole.length = sought.val.length := by rw [← whole_]; simp
    obtain ⟨r,run,is⟩ := node_read wide d p (whole.take at_.val)
    unfold bald_macho_incr_exports.lookup_loop seek
    rw [loop.eq_def,← is]
    simp only [bald_macho_incr_exports.lookup_loop.body,run,bind_ok]
    cases r with
    | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
    | some e =>
      obtain ⟨here,q⟩ := e
      simp only [core.option.Try.branch,bind_ok,uncurry,Option.map_some,Option.bind_some]
      by_cases ends : at_.val = sought.val.length
      · have there : at_ = Slice.len sought := by rw [UScalar.eq_equiv]; simpa using ends
        have full : whole.take at_.val = whole := List.take_of_length_le (by omega)
        refine ⟨some here,by simp [there],?_⟩
        rw [ite_eq_left full,full]; rfl
      · have there : ¬ at_ = Slice.len sought := by rw [UScalar.eq_equiv]; simpa using ends
        have part : ¬ whole.take at_.val = whole := fun e => by
          have := congrArg List.length e
          rw [List.length_take] at this
          omega
        have plen : (whole.take at_.val).length = at_.val := by rw [List.length_take]; omega
        obtain ⟨rest,cut,rv⟩ := Stub.tail sought at_ within
        have rv : rest.val.map raw = whole.drop at_.val := by rw [rv,← whole_,List.map_drop]
        obtain ⟨o,go,is⟩ := below_read wide d rest (whole.take at_.val) q
        rw [rv,plen] at is
        have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sought {start := at_} = ok rest := cut
        rw [ite_eq_right part,plen]
        simp only [there,ite_false,cut,bind_ok,go]
        cases b : below (bytes d.val) (whole.take at_.val) q.val with
        | none =>
          rw [b] at is
          subst is
          exact ⟨none,by simp [core.option.FromResidual.from_residual],rfl⟩
        | some kids =>
          rw [b] at is
          obtain ⟨o,rfl,is⟩ := is
          simp only [bind_ok,Option.bind_some]
          cases o with
          | none =>
            have : pick (whole.drop at_.val) (whole.take at_.val) kids = none := by simpa using is.symm
            rw [this]
            exact ⟨some none,by simp,rfl⟩
          | some e =>
            obtain ⟨l,c⟩ := e
            cases picked : pick (whole.drop at_.val) (whole.take at_.val) kids with
            | none => rw [picked] at is; simp at is
            | some e =>
              obtain ⟨w,c'⟩ := e
              rw [picked] at is
              simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at is
              obtain ⟨wl,rfl⟩ := is
              have fits := List.find?_some picked
              simp only [decide_eq_true_eq,List.take_append_drop] at fits
              obtain ⟨moved,starts⟩ := fits
              have wv : w = whole.take (at_.val + l.val) := by
                rw [wl]; exact List.prefix_iff_eq_take.mp starts
              have short := starts.length_le
              have some_ : l.val ≠ 0 := fun z => moved (by rw [wv,z,Nat.add_zero])
              have cap := sought.property
              obtain ⟨n,add,wadd,nv⟩ := Straight.plusSize at_ l (by omega)
              obtain ⟨r,run,is⟩ := seek_read wide d sought fuel c n (by omega) (by omega)
              refine ⟨r,?_,?_⟩
              · unfold bald_macho_incr_exports.lookup_loop bald_macho_incr_exports.lookup_loop.body at run
                simp only [bind_ok,lift] at run
                simp only [add,wadd,bind_ok,lift]
                exact run
              · rw [← whole_,is,whole_,nv,wv]

/-- The lookup answers what the walk by the reference's readers answers. -/
theorem lookup_seeks (wide : Wide) (d sought : Slice Std.U8) (some_ : d.val ≠ []) : ∃ r, bald_macho_incr_exports.lookup d sought = ok r ∧
    r.map (Option.map (exported (sought.val.map raw))) = seek (bytes d.val) (sought.val.map raw) (sought.val.length+1) [] 0 := by
  obtain ⟨r,run,is⟩ := seek_read wide d sought (sought.val.length+1) 0#usize 0#usize (by simp) (by simp)
  refine ⟨r,?_,is⟩
  unfold bald_macho_incr_exports.lookup
  have : ¬ d.val.length = 0 := by simpa using some_
  simp [core.slice.Slice.is_empty,this,run]

/-- One node leads to another. -/
inductive Reach (b : ByteArray) : List UInt8 × Nat → List UInt8 × Nat → Prop
  | refl (n) : Reach b n n
  | step {n k m here kids} : visit b n.1 n.2 = .ok (here,kids) → k ∈ kids → Reach b k m → Reach b n m

theorem Reach.trans {b : ByteArray} {n m k : List UInt8 × Nat} (h : Reach b n m) (g : Reach b m k) : Reach b n k := by
  induction h with
  | refl => exact g
  | step v i _ ih => exact .step v i (ih g)

/-- A finished walk has read every node that its stack leads to, and found their exports. -/
theorem walked {b : ByteArray} : ∀ (fuel : Nat) (stack : List (List UInt8 × Nat)) (found result : List (List UInt8 × ByteArray)),
    walk b fuel stack found = .ok result →
    (∀ n ∈ stack, ∀ m, Reach b n m → ∃ r, visit b m.1 m.2 = .ok r) ∧
    ∀ x, x ∈ result ↔ x ∈ found ∨ ∃ n ∈ stack, ∃ m, Reach b n m ∧ ∃ kids, visit b m.1 m.2 = .ok (some x,kids)
  | fuel, [], found, result, h => by
    have : result = found.reverse := by cases fuel <;> exact (Except.ok.inj h).symm
    simp [this]
  | 0, _ :: _, _, _, h => by simp [walk] at h
  | fuel+1, (path,p) :: rest, found, result, h => by
    simp only [walk,CoreLink.bind_ok] at h
    obtain ⟨⟨here,kids⟩,read,h⟩ := h
    obtain ⟨all,is⟩ := walked fuel (kids ++ rest) (here.toList ++ found) result h
    refine ⟨fun n i m via => ?_,fun x => ?_⟩
    · rcases List.mem_cons.mp i with rfl | i
      · cases via with
        | refl => exact ⟨_,read⟩
        | step v k via =>
          cases read.symm.trans v
          exact all _ (List.mem_append_left _ k) m via
      · exact all n (List.mem_append_right _ i) m via
    · rw [is]
      constructor
      · rintro (i | ⟨n,i,m,via,out⟩)
        · rcases List.mem_append.mp i with i | i
          · refine .inr ⟨_,List.mem_cons_self ..,_,.refl _,kids,?_⟩
            rw [read]; simpa using i
          · exact .inl i
        · rcases List.mem_append.mp i with i | i
          · exact .inr ⟨_,List.mem_cons_self ..,m,.step read i via,out⟩
          · exact .inr ⟨n,List.mem_cons_of_mem _ i,m,via,out⟩
      · rintro (i | ⟨n,i,m,via,kids',out⟩)
        · exact .inl (List.mem_append_right _ i)
        · rcases List.mem_cons.mp i with rfl | i
          · cases via with
            | refl =>
              cases read.symm.trans out
              exact .inl (by simp)
            | step v k via =>
              cases read.symm.trans v
              exact .inr ⟨_,List.mem_append_left _ k,m,via,kids',out⟩
          · exact .inr ⟨n,List.mem_append_right _ i,m,via,kids',out⟩

/-- Below `root`, no edge is empty, and no two edges of a node start with the same byte. -/
def Clear (b : ByteArray) (root : List UInt8 × Nat) : Prop := ∀ n here kids, Reach b root n → visit b n.1 n.2 = .ok (here,kids) →
  (∀ k ∈ kids, n.1.length < k.1.length) ∧ kids.Pairwise fun a c => a.1[n.1.length]? ≠ c.1[n.1.length]?

theorem children_longer {b : ByteArray} {path : List UInt8} : ∀ (k q : Nat) (kids : List (List UInt8 × Nat)),
    children b path k q = .ok kids → ∀ x ∈ kids, path <+: x.1
  | 0, _, _, h => by cases h; simp
  | k+1, q, kids, h => by
    simp only [children,CoreLink.bind_ok,MachoLink.Tables.pure_ok] at h
    obtain ⟨⟨l,q⟩,-,⟨c,q⟩,-,rest,h,rfl⟩ := h
    intro x i
    rcases List.mem_cons.mp i with rfl | i
    · exact List.prefix_append ..
    · exact children_longer k q rest h x i

theorem visit_longer {b : ByteArray} {path : List UInt8} {p : Nat} {here kids} (h : visit b path p = .ok (here,kids)) :
    ∀ x ∈ kids, path <+: x.1 := by
  simp only [visit,CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq] at h
  obtain ⟨_,-,_,-,k,-,kids',read,-,rfl⟩ := h
  exact children_longer _ _ _ read

theorem Reach.longer {b : ByteArray} {n m : List UInt8 × Nat} (h : Reach b n m) : n.1 <+: m.1 := by
  induction h with
  | refl => exact List.prefix_refl _
  | step v i _ ih => exact (visit_longer v _ i).trans ih

/-- What `seek` reads of a node that the reference has visited. -/
theorem visit_start {b : ByteArray} {path : List UInt8} {p : Nat} {here kids} (h : visit b path p = .ok (here,kids))
    (plain : ∀ x, here = some x → leafOf x.1 x.2 ≠ none) :
    ∃ q, start b path p = some (here.bind fun x => leafOf x.1 x.2,q) ∧ below b path q = some kids ∧ ∀ x, here = some x → x.1 = path := by
  simp only [visit,CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq] at h
  obtain ⟨⟨n,q⟩,size,leaf,cut,k,count,kids',read,rfl,rfl⟩ := h
  refine ⟨q+n,?_,by simp [below,count,Except.toOption,read],fun x e => ?_⟩
  · simp only [start,size,Except.toOption,Option.bind_some]
    by_cases zero : n = 0
    · simp [zero]
    · have := plain (path,leaf) (by simp [zero])
      simp only [zero,ite_false,cut,Option.bind_some]
      cases l : leafOf path leaf with
      | none => exact absurd l this
      | some _ => rfl
  · split at e
    · cases e
    · cases e; rfl

theorem seek_found {b : ByteArray} (whole : List UInt8) (root : List UInt8 × Nat) (clear : Clear b root)
    (all : ∀ m, Reach b root m → ∃ r, visit b m.1 m.2 = .ok r)
    (plain : ∀ m x kids, Reach b root m → visit b m.1 m.2 = .ok (some x,kids) → leafOf x.1 x.2 ≠ none) :
    ∀ (fuel : Nat) (n : List UInt8 × Nat), Reach b root n → n.1 <+: whole → whole.length - n.1.length < fuel →
    ∃ o, seek b whole fuel n.1 n.2 = some o ∧
      (∀ m leaf kids, Reach b n m → visit b m.1 m.2 = .ok (some (whole,leaf),kids) → o = leafOf whole leaf) ∧
      ((∀ m leaf kids, Reach b n m → visit b m.1 m.2 ≠ .ok (some (whole,leaf),kids)) → o = none)
  | 0, _, _, _, small => by omega
  | fuel+1, n, via, starts, small => by
    obtain ⟨⟨here,kids⟩,read⟩ := all n via
    obtain ⟨q,first,rest,named⟩ := visit_start read fun x e => plain n x kids via (e ▸ read)
    obtain ⟨long,differ⟩ := clear _ _ _ via read
    simp only [seek,first,Option.bind_some]
    by_cases ends : n.1 = whole
    · rw [ite_eq_left ends]
      have last (m leaf kids') (r : Reach b n m) (v : visit b m.1 m.2 = .ok (some (whole,leaf),kids')) : m = n := by
        cases r with
        | refl => rfl
        | step v' i r =>
          cases read.symm.trans v'
          have := long _ i
          have := r.longer.length_le
          obtain ⟨_,_,_,same⟩ := visit_start v fun x e => plain m x kids' (via.trans (.step read i r)) (e ▸ v)
          have := congrArg List.length (same _ rfl)
          simp only [ends] at *
          omega
      refine ⟨_,rfl,fun m leaf kids' r v => ?_,fun no => ?_⟩
      · obtain rfl := last m leaf kids' r v
        cases read.symm.trans v
        rfl
      · cases here with
        | none => rfl
        | some x =>
          obtain ⟨w,leaf⟩ := x
          have : w = whole := (named _ rfl).trans ends
          exact absurd (this ▸ read) (no n leaf kids (.refl _))
    · rw [ite_eq_right ends,rest]
      simp only [Option.bind_some]
      have cut : n.1 ++ whole.drop n.1.length = whole := by
        obtain ⟨t,rfl⟩ := starts; simp
      -- An export further on is behind the one edge that the name follows.
      have through (m leaf kids') (r : Reach b n m) (v : visit b m.1 m.2 = .ok (some (whole,leaf),kids')) :
          ∃ k ∈ kids, k.1 <+: whole ∧ Reach b k m := by
        obtain ⟨_,_,_,same⟩ := visit_start v fun x e => plain m x kids' (via.trans r) (e ▸ v)
        have same : whole = m.1 := same _ rfl
        cases r with
        | refl => exact absurd same.symm ends
        | step v' i r =>
          cases read.symm.trans v'
          exact ⟨_,i,same ▸ r.longer,r⟩
      cases picked : pick (whole.drop n.1.length) n.1 kids with
      | none =>
        have never := List.find?_eq_none.mp picked
        simp only [cut,decide_eq_true_eq,not_and] at never
        refine ⟨none,rfl,fun m leaf kids' r v => ?_,fun _ => rfl⟩
        obtain ⟨k,i,s,_⟩ := through m leaf kids' r v
        exact absurd s (never k i fun e => by have := long k i; rw [e] at this; omega)
      | some k =>
        have i := List.mem_of_find?_eq_some picked
        have fits := List.find?_some picked
        simp only [cut,decide_eq_true_eq] at fits
        have := long k i
        have := fits.2.length_le
        obtain ⟨o,run,yes,no⟩ := seek_found whole root clear all plain fuel k (via.trans (.step read i (.refl _))) fits.2 (by omega)
        have sole (j) (h : j ∈ kids) (s : j.1 <+: whole) : j = k := by
          obtain ⟨u,hu,rfl⟩ := List.getElem_of_mem h
          obtain ⟨v,hv,rfl⟩ := List.getElem_of_mem i
          have byte (w : List UInt8) (l : n.1.length < w.length) (p : w <+: whole) : w[n.1.length]? = whole[n.1.length]? := by
            rw [List.prefix_iff_getElem?.mp p _ l,List.getElem?_eq_getElem l]
          have same := (byte _ (long _ h) s).trans (byte _ (long _ i) fits.2).symm
          have unlike := List.pairwise_iff_getElem.mp differ
          rcases Nat.lt_trichotomy u v with l | rfl | l
          · exact absurd same (unlike u v hu hv l)
          · rfl
          · exact absurd same.symm (unlike v u hv hu l)
        refine ⟨o,run,fun m leaf kids' r v => ?_,fun none_ => no fun m leaf kids' r => none_ m leaf kids' (.step read i r)⟩
        obtain ⟨j,h,s,r⟩ := through m leaf kids' r v
        exact yes m leaf kids' (sole j h s ▸ r) v

/-- If the reference can read a trie whose exports are plain and whose edges are distinct, the lookup succeeds for every
name. It gives the export that the reference lists under that name, and none if the reference lists none. -/
theorem lookup_reads (wide : Wide) (d sought : Slice Std.U8) (some_ : d.val ≠ []) {entries : List (List UInt8 × ByteArray)}
    (read : MachoLink.Tables.Trie.read (bytes d.val) = .ok entries) (clear : Clear (bytes d.val) ([],0))
    (plain : ∀ x ∈ entries, leafOf x.1 x.2 ≠ none) :
    ∃ o, bald_macho_incr_exports.lookup d sought = ok (some o) ∧
      (∀ leaf, (sought.val.map raw,leaf) ∈ entries → o.map (exported (sought.val.map raw)) = leafOf (sought.val.map raw) leaf) ∧
      ((∀ leaf, (sought.val.map raw,leaf) ∉ entries) → o = none) := by
  obtain ⟨all,found⟩ := walked _ _ _ _ read
  have found (x) : x ∈ entries ↔ ∃ m, Reach (bytes d.val) ([],0) m ∧ ∃ kids, visit (bytes d.val) m.1 m.2 = .ok (some x,kids) := by
    simpa using found x
  obtain ⟨o,run,yes,no⟩ := seek_found (sought.val.map raw) ([],0) clear (all _ (by simp))
    (fun m x kids r v => plain x ((found x).mpr ⟨m,r,kids,v⟩)) (sought.val.length+1) ([],0) (.refl _) (List.nil_prefix) (by simp)
  obtain ⟨r,go,is⟩ := lookup_seeks wide d sought some_
  rw [run] at is
  cases r with
  | none => simp at is
  | some r =>
    simp only [Option.map_some,Option.some.injEq] at is
    refine ⟨r,go,fun leaf i => ?_,fun none_ => ?_⟩
    · obtain ⟨m,r,kids,v⟩ := (found _).mp i
      rw [is]; exact yes m leaf kids r v
    · have := no fun m leaf kids r v => none_ leaf ((found _).mpr ⟨m,r,kids,v⟩)
      rw [this] at is
      simpa using is

#print axioms lookup_seeks
#print axioms lookup_reads
end MachoExportFind
