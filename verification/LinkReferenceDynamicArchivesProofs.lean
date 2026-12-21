import LinkReferenceDynamicArchives
import LinkReferenceArchive
import LinkResolveArchive

/-! Relate each selected position to an actual GNU member, including
the ELF symbol declarations which caused extraction. -/
namespace LinkReference.Dynamic.Archives
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

theorem indexed {b base ms} (ok : members b base = .ok ms) :
    ∃ index names start,
      Ar.directory b = .ok (index,names,start) ∧
      Ar.Chain b .runtime names decode base start ms ∧ index = Ar.expected ms ∧
      ∀ (pool : Nat → Bool) k,
        (index.find? (fun e => pool e.offset && e.name == k)).map Ar.Entry.offset =
          (ms.find? (fun m => pool m.offset && provides k m.object)).map Ar.Member.offset := by
  unfold members at ok
  obtain ⟨⟨entries,ms'⟩,ar,ok⟩ := bind_read ok
  obtain ⟨_,same,ok⟩ := bind_read ok
  cases ok
  have eq := of_decide_eq_true (checked same)
  obtain ⟨⟨index,names,start⟩,head,ar⟩ := bind_read ar
  obtain ⟨_,_,ar⟩ := bind_read ar
  obtain ⟨ms,scan,ar⟩ := bind_read ar
  cases ar
  refine ⟨_,_,_,head,Ar.chain scan,eq,?_⟩
  rw [eq]
  exact Ar.first_provider ms

theorem physical {b base ms i m} (ok : members b base = .ok ms) (atSlot : ms[i]? = some m) :
    ∃ names next f, Ar.Span b m.offset (.member names) m.data next m.name ∧
      readInfoAs 8 1 m.data = .ok f ∧
      m.object = Ar.published .runtime (declarations (base+i) f) ∧
      m.object.fileSlot = some (base+i) := by
  obtain ⟨_,_,_,_,chain,_⟩ := indexed ok
  obtain ⟨_,_,_,span,d,eq⟩ := chain.member atSlot
  obtain ⟨f,read,d⟩ := bind_read d
  obtain ⟨_,_,d⟩ := bind_read d
  cases d
  exact ⟨_,_,f,span,read,eq,by rw [eq]; rfl⟩

def FromMember (ms : List Ar.Member) (o : Object) (b : ByteArray) : Prop :=
  ∃ i m, o.fileSlot = some i ∧ ms[i]? = some m ∧ m.object = o ∧ m.data = b

theorem slot {ms o b} (ok : materialize ms o = .ok b) : FromMember ms o b := by
  unfold materialize at ok
  split at ok
  · rename_i i hi
    split at ok
    · rename_i m hm
      obtain ⟨_,same,ok⟩ := bind_read ok
      cases ok
      exact ⟨i,m,hi,hm,of_decide_eq_true (checked same),rfl⟩
    · cases ok
  · cases ok

inductive Ordered (ms : List Ar.Member) : List Object → List ByteArray → Prop where
  | nil : Ordered ms [] []
  | cons {o b os bs} : FromMember ms o b → Ordered ms os bs → Ordered ms (o::os) (b::bs)

private theorem rows {ms os bs} (ok : List.mapM (materialize ms) os = .ok bs) :
    Ordered ms os bs := by
  induction os generalizing bs with
  | nil => cases ok; exact .nil
  | cons a rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,first,ok⟩ := bind_read ok
    obtain ⟨_,more,ok⟩ := bind_read ok
    cases ok
    exact .cons (slot first) (ih more)

private theorem prefix_live {mode live pool result} (t : Trace mode live pool result) :
    result = live ++ result.drop live.length := by
  induction t with
  | stop => simp
  | step _ _ ih =>
    conv => lhs; rw [ih]
    conv => rhs; arg 2; rw [ih]
    simp

theorem test_eq (mode live) : indexedTest mode live (known live) = eligible mode live := by
  funext ⟨d,o⟩
  cases hu : d.upgrade
  · apply Bool.eq_iff_iff.mpr
    simp [indexedTest,known,eligible_iff,Eligible,Served,Offers,Answers,hu,provides]
    grind
  · simp [indexedTest,hu]

theorem drain_eq (mode n live pool) :
    Archives.drain mode n live pool = LinkResolve.drain mode n live pool := by
  have eq (xs ys) : Archives.choose mode xs ys = LinkResolve.choose mode xs ys := by
    unfold Archives.choose LinkResolve.choose
    rw [test_eq]
  induction n generalizing live pool with
  | zero => rfl
  | succ n ih =>
    rw [Archives.drain,LinkResolve.drain,eq,LinkResolve.next]
    cases (LinkResolve.choose mode live pool).map Prod.snd <;> simp only [ih]

theorem extracted {mode live ms files} (ok : pull mode live ms = .ok files) :
    ∃ added, Trace mode live (ms.map Ar.Member.object) (live ++ added) ∧
      Closed (live ++ added) (live ++ ms.map Ar.Member.object) ∧
      Ordered ms added files ∧
      ∀ other, Trace mode live (ms.map Ar.Member.object) (live ++ other) → other = added := by
  unfold pull at ok
  rw [drain_eq] at ok
  let x := extraction mode live ms
  have t := (select_exact x _).mp rfl
  have eq : select x = live ++ (select x).drop live.length := prefix_live t
  have h : Trace mode live (ms.map Ar.Member.object)
      (live ++ (select x).drop live.length) := eq ▸ t
  have material := rows ok
  rw [← List.length_map (f := Ar.Member.object) (as := ms)] at material
  refine ⟨_,h,h.closed,material,fun other otherTrace => ?_⟩
  exact List.append_cancel_left (otherTrace.unique.trans h.unique.symm)

end LinkReference.Dynamic.Archives
