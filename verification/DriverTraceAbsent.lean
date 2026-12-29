import DriverReadPages
import DriverTraceOwes

/-! Static GNU program headers. Count the LOADs with multiplicity, leaving
just the stack row. Follow the locator and every p_type through the writer
and a possible change to the section directory before opening the file. -/
namespace LinkReference.Equivalence.DriverTraceAbsent
open SystemLink SystemLink.Meaning DriverReadPages Relr.Elf

/-- The count and the stack witness concern the writer's list. Neither
the location of the stack nor distinctness of LOADs is required. -/
structure Plan (ss : List SystemLink.Segment) : Prop where
  small : ss.length < 65536
  fit : ∀ s ∈ ss, Fits s
  count : ss.length = (ss.filter (·.kind == 1)).length + 1
  stack : ∃ s ∈ ss, s.kind = 0x6474e551

variable {ss : List SystemLink.Segment} {b out : ByteArray} {f : File}

theorem Plan.kinds (h : Plan ss) {s} (mem : s ∈ ss) :
    s.kind = 1 ∨ s.kind = 0x6474e551 := by
  have split : (ss.filter (·.kind == 1)).length + (ss.filter (·.kind != 1)).length =
      ss.length := by
    clear mem h
    induction ss with
    | nil => rfl
    | cons r rs ih =>
      by_cases one : r.kind = 1 <;> simp [one] <;> omega
  have := h.count
  obtain ⟨r,only⟩ := List.length_eq_one_iff.mp
    (show (ss.filter (·.kind != 1)).length = 1 by omega)
  have unique (t) (m : t ∈ ss) (ne : t.kind ≠ 1) : t = r := by
    have hit : t ∈ ss.filter (·.kind != 1) := List.mem_filter.mpr
      ⟨m,by simp [ne]⟩
    rwa [only,List.mem_singleton] at hit
  obtain ⟨t,m,k⟩ := h.stack
  by_cases one : s.kind = 1
  · exact .inl one
  · exact .inr (by rw [unique s mem one,← unique t m (by omega),k])

/-- Only bytes needed to recover program types. The directory and even
the other fields of each row may differ. -/
def Kept (b out : ByteArray) (n : Nat) : Prop :=
  ∀ i, (32 ≤ i ∧ i < 40) ∨ (56 ≤ i ∧ i < 58) ∨
    (∃ j < n, 64 + 56*j ≤ i ∧ i < 64 + 56*j + 4) → out.data[i]? = b.data[i]?

theorem field {p n : Nat} (same : ∀ i < n, out.data[p+i]? = b.data[p+i]?) :
    number out p n = number b p n := by
  have byte (a : ByteArray) (i : Nat) : bytes a i = (a.data[i]?.getD 0).toNat := by
    unfold bytes
    split
    · rename_i lt
      rw [Array.getElem?_eq_getElem (show i < a.data.size from lt)]
      rfl
    · rename_i ge
      rw [Array.getElem?_eq_none (show a.data.size ≤ i from Nat.le_of_not_lt ge)]
      rfl
  unfold number Relr.Store.read
  refine congrArg _ (List.map_congr_left fun i m => ?_)
  rw [byte,byte,same i (List.mem_range.mp m)]

theorem tags (plan : Plan ss) (written : Serialized b ss) (same : Kept b out ss.length) :
    (parsed out).map (·.kind) = ss.map (·.kind) := by
  have decoded : parsed b = ss.map program := decode written plan.small plan.fit
  obtain ⟨a,d,e,rest,first,middle,_,eq⟩ := written
  obtain ⟨start,_,count⟩ := DriverNoUnwindHeader.locator (b := b) a d
    (e ++ ss.flatMap encoded ++ rest) first middle
    (by simpa only [List.append_assoc] using eq) plan.small
  have pos : number out 32 8 = number b 32 8 :=
    field fun i hi => same _ (.inl (by omega))
  have len : number out 56 2 = number b 56 2 :=
    field fun i hi => same _ (.inr (.inl (by omega)))
  refine Eq.trans ?_ (congrArg (List.map (·.kind)) decoded |>.trans List.map_map)
  change ((List.range (number out 56 2)).map
    (fun i => Format.readProgram {} out (number out 32 8 + 56*i))).map _ =
    ((List.range (number b 56 2)).map
    (fun i => Format.readProgram {} b (number b 32 8 + 56*i))).map _
  rw [pos,len,start,count,List.map_map,List.map_map]
  apply List.map_congr_left
  intro j m
  exact field (p := 64 + 56*j) (n := 4) fun i hi =>
    same _ (.inr (.inr ⟨j,List.mem_range.mp m,by omega,by omega⟩))

theorem missing (plan : Plan ss) (written : Serialized b ss) (same : Kept b out ss.length) :
    DriverTraceOwes.noHeader out = true := by
  change ((parsed out).map (fun p => (seg p,p.flags,p.align))).all _ = true
  rw [List.all_map]
  have all := congrArg (fun xs : List Nat => xs.all (· != 0x6474e554)) (tags plan written same)
  rw [List.all_map,List.all_map] at all
  refine all.trans (List.all_eq_true.mpr ?_)
  intro s m
  rcases plan.kinds m with k | k <;> simp [k]

theorem bare {startup} (plan : Plan ss) (written : Serialized b ss)
    (same : Kept b out ss.length) (read : File.open out startup = .ok f) :
    TraceCoverage.bare f.view = true := by
  rw [TraceCoverage.bare,(DriverReadPages.opened read).1,List.all_map]
  have h := missing plan written same
  unfold DriverTraceOwes.noHeader DriverLoadAlign.rows at h
  rw [List.all_map] at h
  exact h

/-- Reduce the whole owner to a serialized table and preservation of
its tag bytes. No startup interval or successful trace parser is needed. -/
theorem owes {σ τ υ : Type} {s : Pipeline σ τ υ} {m : Meanings σ τ υ}
    (gnu : m.invocation = DriverGnuDomain.inv)
    (regular : ∀ disk argv p, Linked m disk argv p → DriverFramesPair.RegularInputs p)
    (writer : ∀ disk argv p extra kept x t l out,
      Ready s m disk argv p extra kept x t l → s.write x t l = some out →
      ∃ ss b, Plan ss ∧ Serialized b ss ∧ Kept b out ss.length) :
    Owes s m .traces := by
  intro disk argv p extra kept x t l out f ready wrote _ read
  have linked := ready.chose.linked
  have ask := linked.2.1
  rw [gnu] at ask
  obtain ⟨_,_,plan,written,same⟩ := writer _ _ _ _ _ _ _ _ _ ready wrote
  exact TraceCoverage.delivers ((TraceCoverage.quiet_iff _).mpr
    (DriverTraceOwes.inputs ask (regular _ _ _ linked) extra _ _)) (bare plan written same read)

#print axioms Plan.kinds
#print axioms tags
#print axioms missing
#print axioms bare
#print axioms owes
end LinkReference.Equivalence.DriverTraceAbsent
