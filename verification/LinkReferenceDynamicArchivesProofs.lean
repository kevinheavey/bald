import LinkReferenceDynamicArchives
import LinkReferenceArchive
import LinkResolveArchive

/-! Relate each selected position to a physical archive member, including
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

private theorem position {a base ms i m} (ok : indexedMembers a base = .ok ms)
    (atSlot : ms[i]? = some m) :
    a.Physical false i m.data ∧ ∃ u, decode (base+i) m.data .runtime = .ok u ∧
      m.object = Ar.published .runtime u.object := by
  cases a with
  | regular b =>
    obtain ⟨entries,names,start,head,chain,_⟩ := indexed ok
    obtain ⟨lo,next,u,span,dec,eq⟩ := chain.member atSlot
    exact ⟨⟨names,start,m.offset,next,m.name,.inl ⟨entries,head⟩,lo,span⟩,u,dec,eq⟩
  | thin b fs =>
    obtain ⟨_,_,_,_,rows⟩ := Thin.table ok
    exact (rows i m atSlot).2
  | bsd b =>
    obtain ⟨⟨hs,slots⟩,read,last⟩ := bind_read ok
    cases last
    obtain ⟨d,head,chain,scan,_⟩ := Bsd.table read
    obtain ⟨len,rows⟩ := read_slots scan
    have lt := (List.getElem?_eq_some_iff.mp atSlot).choose
    have h : i < hs.length := by simpa [len] using lt
    have row := List.getElem?_eq_getElem h
    obtain ⟨_,pos,step⟩ := rows i (i,hs[i]) (by simp [List.indexed,List.getElem?_indexedFrom,row])
    rw [atSlot] at pos
    cases pos
    obtain ⟨u,dec,eq⟩ := bind_read step
    cases eq
    exact ⟨⟨d,hs,hs[i],head,chain,row,rfl⟩,u,dec,rfl⟩

/-- Every slot in a runtime archive has a physical witness, even if
the member lives in a separate file or in a nested GNU archive. -/
theorem memberInput {a base ms i m} (ok : indexedMembers a base = .ok ms)
    (atSlot : ms[i]? = some m) :
    a.Physical false i m.data ∧ ∃ f, readInfoAs 8 1 m.data = .ok f ∧
      m.object = Ar.published .runtime (declarations (base+i) f) ∧
      m.object.fileSlot = some (base+i) := by
  obtain ⟨source,u,dec,eq⟩ := position ok atSlot
  obtain ⟨f,read,dec⟩ := bind_read dec
  obtain ⟨_,_,dec⟩ := bind_read dec
  cases dec
  exact ⟨source,f,read,eq,by rw [eq]; rfl⟩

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

/-- Pooling earlier and later archives for LLD keeps each selected
member tied to the original ELF declarations and file snapshot. -/
theorem selectedInput {a ms pre post o b i} (read : indexedMembers a pre.length = .ok ms)
    (source : FromMember (pre ++ ms ++ post) o b)
    (selected : o.fileSlot = some (pre.length+i)) (inside : i < ms.length) :
    a.Physical false i b ∧ ∃ f, readInfoAs 8 1 b = .ok f ∧
      o = Ar.published .runtime (declarations (pre.length+i) f) := by
  obtain ⟨j,m,pos,found,rfl,rfl⟩ := source
  have eq := Option.some.inj (pos.symm.trans selected)
  rw [eq,List.getElem?_append_left (by simp [inside]),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left] at found
  obtain ⟨phys,f,file,obj,_⟩ := memberInput read found
  exact ⟨phys,f,file,obj⟩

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

private theorem restore (xs : Name) (small : ∀ x ∈ xs, x < 256) (tail : Name) :
    spellingOf (key xs) tail = xs ++ tail := by
  rw [← List.reverse_reverse xs] at small ⊢
  generalize xs.reverse = ys at *
  induction ys generalizing tail with
  | nil => rw [List.reverse_nil,spellingOf]; simp [key]
  | cons x ys ih =>
    rw [List.reverse_cons] at small ⊢
    let xs := ys.reverse
    have byte := small x (by simp)
    have smaller : ∀ b ∈ xs, b < 256 := fun b hb => small b (List.mem_append_left _ hb)
    have step : key (xs ++ [x]) = key xs * 257 + x + 1 := by simp [key]
    rw [step,spellingOf,ite_eq_right (by omega)]
    rw [show (key xs * 257 + x + 1) / 257 = key xs by omega,
        show (key xs * 257 + x + 1) % 257 - 1 = x by omega,ih _ smaller]
    simp

theorem spelling {xs : Name} (small : ∀ x ∈ xs, x < 256) : spellingOf (key xs) = xs := by
  simpa using restore xs small []

/-- Relate lookup keys to the exact armap entry, including GNU's
stop at the qualified spelling and LLD's lazy default. -/
theorem defaultKeys {xs n v : Name} (small : ∀ x ∈ xs, x < 256)
    (parts : xs.splitOn 64 = [n,[],v]) {d : Defn} (raw : d.key = key xs)
    (prior : Std.HashSet Nat) :
    let k := symbolKey (n,some v)
    (aliases .gnu prior d).map Defn.key =
      (if prior.contains k then [k] else [k,key n]) ∧
    (aliases .lld prior d).map Defn.key = [key n] := by
  dsimp only
  simp only [aliases,raw,spelling small,parts]
  split <;> simp_all

theorem liftedSlot {order prior ms o b}
    (source : FromMember (ms.map (indexedView order prior)) o b) :
    ∃ original, FromMember ms original b ∧ o = lookupView order prior original ∧
      o.fileSlot = original.fileSlot := by
  obtain ⟨i,m,pos,row,rfl,rfl⟩ := source
  simp only [List.getElem?_map,Option.map_eq_some_iff] at row
  obtain ⟨orig,atSlot,rfl⟩ := row
  exact ⟨orig.object,⟨i,orig,pos,atSlot,rfl,rfl⟩,rfl,rfl⟩

theorem environmentKeys (main abi libs k) :
    provides k (environment main abi libs) = true ↔
      (∃ d ∈ libs, ∃ n ∈ d.provides, symbolKey n = k) ∨
      ∃ i ∈ abi, ∃ n ∈ Selection.provided i, symbolKey n = k := by
  simp [provides,environment]

end LinkReference.Dynamic.Archives
