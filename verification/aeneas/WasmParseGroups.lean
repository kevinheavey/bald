import WasmParseSections

/-! COMDAT groups. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Numbered Part)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

abbrev Member := bald_wasm_object.object.ComdatKind × Std.U32

/-- A member of a group. Bald names a custom section by its number among all sections. -/
def Belongs (n : Numbered) (e : Member) : WasmLink.Part → Prop
  | .data i => e.1 = .Data ∧ e.2.val = i
  | .func i => e.1 = .Function ∧ e.2.val = i
  | .custom i => e.1 = .Custom ∧ n.customs[e.2.val]? = some (some i)

def partOf (n : Numbered) (c : UInt8) (i : Nat) : Get WasmLink.Part :=
  if c = 0 then Pure.pure (.data i) else if c = 1 then Pure.pure (.func i) else if c = 5 then (do return .custom (← n.custom i))
  else .fail "unknown COMDAT item"

/-- One member, in one line. -/
def flatPart (n : Numbered) : Get WasmLink.Part := do
  let c ← Get.byte
  let i ← Codec.u32.get
  partOf n c i

theorem has_total (d : bald_wasm_object_sections.Defined) (i : Std.Usize) : Returns (bald_wasm_object_sections.Defined.has d i) := by
  unfold bald_wasm_object_sections.Defined.has
  by_cases h : d.imports.val ≤ i.val
  · obtain ⟨j,sub,wsub,-⟩ := Straight.minusSize i d.imports h
    refine Returns.as ?_ (ite_eq_left h)
    first
      | exact Returns.as (.ok _) (Straight.pass sub _)
      | exact Returns.as (.ok _) (Straight.pass (congrArg Result.ok wsub) _)
  · exact Returns.as (.ok _) (ite_eq_right h)

macro "each_member" : tactic => `(tactic| (
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> first | rfl | exact absurd h (by decide)))

/-- A member that Bald accepts has the kind that its byte says. -/
theorem member_is (k : Std.U8) (i : Std.Usize) (t : bald_wasm_object_sections.Members) : ∃ o, bald_wasm_object_sections.member k i t = ok o ∧
    ∀ m, o = some m → (k = 0#u8 → m = .Data) ∧ (k = 1#u8 → m = .Function) ∧ (k = 5#u8 → m = .Custom) := by
  have try_ (d : bald_wasm_object_sections.Defined) (m : bald_wasm_object.object.ComdatKind) :
      ∃ b : Bool, (do let b ← bald_wasm_object_sections.Defined.has d i; if b then ok (some m) else ok none : Result (Option bald_wasm_object.object.ComdatKind)) =
        ok (if b then some m else none) := by
    obtain ⟨b,run⟩ := has_total d i
    exact ⟨b,(Straight.pass run _).trans (by cases b <;> rfl)⟩
  unfold bald_wasm_object_sections.member
  split
  · split
    · exact ⟨_,rfl,by rintro m ⟨⟩; each_member⟩
    · exact ⟨_,rfl,by rintro m ⟨⟩⟩
  · obtain ⟨b,run⟩ := try_ t.functions .Function
    refine ⟨_,run,?_⟩
    cases b <;> rintro m ⟨⟩; each_member
  · obtain ⟨b,run⟩ := try_ t.globals .Global
    refine ⟨_,run,?_⟩
    cases b <;> rintro m ⟨⟩; each_member
  · obtain ⟨b,run⟩ := try_ t.tags .Tag
    refine ⟨_,run,?_⟩
    cases b <;> rintro m ⟨⟩; each_member
  · by_cases lt : i.val < t.sections.val.length
    · have get : Slice.index_usize t.sections i = ok t.sections.val[i.val] := by
        simp only [Slice.index_usize]
        rw [show t.sections[i]? = some t.sections.val[i.val] from List.getElem?_eq_getElem lt]
      refine ⟨if t.sections.val[i.val] = 0#u8 then some .Custom else none,?_,?_⟩
      · refine (ite_eq_left (by simpa using lt)).trans ((Straight.pass get _).trans ?_)
        split <;> rfl
      · split <;> rintro m ⟨⟩; each_member
    · exact ⟨none,ite_eq_right (by simpa using lt),by rintro m ⟨⟩⟩
  · exact ⟨_,rfl,by rintro m ⟨⟩⟩

theorem many_same {α : Type} {g g' : Get α} (h : ∀ b p x q, g b p = .ok (x,q) → g' b p = .ok (x,q)) {n : Nat} {found : Array α} {b : ByteArray}
    {p q : Nat} {xs : Array α} (k : g.many n found b p = .ok (xs,q)) : g'.many n found b p = .ok (xs,q) := by
  induction n generalizing found p with
  | zero => exact k
  | succ n ih =>
    obtain ⟨x,q1,a,c⟩ := WasmLink.Parse.get_bind.1 k
    exact WasmLink.Parse.get_bind.2 ⟨x,q1,h _ _ _ _ a,ih c⟩

theorem vec_same {α : Type} {g g' : Get α} (h : ∀ b p x q, g b p = .ok (x,q) → g' b p = .ok (x,q)) {b : ByteArray}
    {p q : Nat} {xs : Array α} (k : WasmLink.vec g b p = .ok (xs,q)) : WasmLink.vec g' b p = .ok (xs,q) := by
  obtain ⟨n,q1,a,c⟩ := WasmLink.Parse.get_bind.1 k
  exact WasmLink.Parse.get_bind.2 ⟨n,q1,a,many_same h c⟩

theorem part_flat {n : Numbered} {b : ByteArray} {p q : Nat} {x : WasmLink.Part} (h : (do
      match ← Get.byte with
      | 0 => return .data (← Codec.u32.get)
      | 1 => return .func (← Codec.u32.get)
      | 5 => return .custom (← n.custom (← Codec.u32.get))
      | c => .fail s!"unknown COMDAT item {c}" : Get WasmLink.Part) b p = .ok (x,q)) : flatPart n b p = .ok (x,q) := by
  obtain ⟨c,q1,h1,h⟩ := WasmLink.Parse.get_bind.1 h
  refine WasmLink.Parse.get_bind.2 ⟨c,q1,h1,?_⟩
  split at h
  · exact h
  · exact h
  · obtain ⟨i,q2,h2,h3⟩ := WasmLink.Parse.get_bind.1 h
    exact WasmLink.Parse.get_bind.2 ⟨i,q2,h2,h3⟩
  · exact absurd h WasmLink.Parse.get_fail

/-- What Bald holds of a member that both accept. -/
theorem member_held {n : Numbered} {c : Std.U8} {i : Std.U32} {m : bald_wasm_object.object.ComdatKind}
    (is : (c = 0#u8 → m = .Data) ∧ (c = 1#u8 → m = .Function) ∧ (c = 5#u8 → m = .Custom)) {b : ByteArray} {p q : Nat} {x : WasmLink.Part}
    (h : partOf n (raw c) i.val b p = .ok (x,q)) : q = p ∧ Belongs n (m,i) x := by
  unfold partOf at h
  split at h
  · rename_i e
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
    exact ⟨rfl,is.1 (raw_inj (b := 0#u8) e),rfl⟩
  split at h
  · rename_i e
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
    exact ⟨rfl,is.2.1 (raw_inj (b := 1#u8) e),rfl⟩
  split at h
  · rename_i e
    obtain ⟨j,q1,h1,h⟩ := WasmLink.Parse.get_bind.1 h
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
    unfold Numbered.custom at h1
    cases found : n.customs[i.val]? with
    | none => rw [found] at h1; exact absurd h1 WasmLink.Parse.get_fail
    | some o =>
      rw [found] at h1
      cases o with
      | none => exact absurd h1 WasmLink.Parse.get_fail
      | some j' =>
        obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h1
        exact ⟨rfl,is.2.2 (raw_inj (b := 5#u8) e),found⟩
  · exact absurd h WasmLink.Parse.get_fail

theorem members_read (r : Reader) (t : bald_wasm_object_sections.Members) (n : Numbered) : Meets r (WasmLink.vec (flatPart n))
    (Gives fun v (ws : Array WasmLink.Part) => List.Forall₂ (Belongs n) v.val ws.toList) Fails (bald_wasm_object_sections.members r t) := by
  unfold bald_wasm_object_sections.members
  refine Meets.bind (g := Codec.u32.get) (f := fun k => (flatPart n).many k #[]) (u32_reads r).meets ?_ (by quits)
  intro k r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  refine vec_meets (fun x : Std.U32 => x.val) (small32 k) r1 ?_ ?_ 0#u32 rfl _ (by simp)
  · intro lo r v lt room _
    obtain ⟨j,next,jv⟩ := next32_some lo k lt
    unfold bald_wasm_object_sections.members_loop.body flatPart
    refine Meets.as ?_ (Straight.pass next _)
    gets (byte_reads r).meets with c r1 wc same1 isc
    subst isc
    gets (u32_reads r1).meets with i r2 wi same2 isi
    subst isi
    refine Meets.as ?_ (Straight.pass rfl _)
    obtain ⟨o,run,is⟩ := member_is c (UScalar.cast .Usize i) t
    refine Meets.as ?_ (Straight.pass run _)
    refine Meets.as ?_ (Straight.pass rfl _)
    cases o with
    | none => exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed ()) _).trans rfl),_,rfl,_,_,rfl⟩
    | some m =>
      refine Meets.as ?_ (Straight.pass rfl _)
      obtain ⟨v',push,pv⟩ := pushes v (m,i) room
      intro w q read
      obtain ⟨rfl,held⟩ := member_held (is m rfl) read
      exact ⟨_,Straight.pass push _,.inl ⟨r2,rfl,rfl,j,v',_,rfl,jv,pv,held⟩⟩
  · intro lo r v h
    unfold bald_wasm_object_sections.members_loop.body
    exact Straight.pass (next32_none lo k h) _

/-- What Bald holds of a group. -/
def GroupHeld (n : Numbered) (c : bald_wasm_object.object.Comdat) (w : WasmLink.Comdat) : Prop :=
  named c.name = w.name ∧ List.Forall₂ (Belongs n) c.entries.val w.parts

/-- **The COMDAT groups.** -/
theorem comdats_read (r : Reader) (t : bald_wasm_object_sections.Members) (n : Numbered) : Meets r (WasmLink.vec (WasmLink.comdatEntry n))
    (Gives fun v (ws : Array WasmLink.Comdat) => List.Forall₂ (GroupHeld n) v.val ws.toList) Fails (bald_wasm_object_sections.comdats r t) := by
  unfold bald_wasm_object_sections.comdats
  refine Meets.bind (g := Codec.u32.get) (f := fun k => (WasmLink.comdatEntry n).many k #[]) (u32_reads r).meets ?_ (by quits)
  intro k r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  refine vec_meets (fun x : Std.U32 => x.val) (small32 k) r1 ?_ ?_ 0#u32 rfl _ (by simp)
  · intro lo r v lt room _
    obtain ⟨j,next,jv⟩ := next32_some lo k lt
    unfold bald_wasm_object_sections.comdats_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    refine Meets.weaken (g := do
      let s ← Codec.name.get
      let f ← Codec.u32.get
      let ps ← WasmLink.vec (flatPart n)
      return (⟨s,ps.toList⟩ : WasmLink.Comdat)) ?_ (fun w q h => ⟨w,?_,fun _ _ h => h⟩)
    · gets (name_meets r) with s r1 ws same1 iss
      gets (u32_reads r1).meets with f r2 wf same2 isf
      refine Meets.as ?_ (Straight.pass (not_ok _) _)
      split
      · exact Meets.stop ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,rfl,_,_,rfl⟩
      gets (members_read r2 _ n) with ps r3 wp same3 isp
      obtain ⟨v',push,pv⟩ := pushes v ⟨s,ps,false⟩ room
      exact (Meets.pure ⟨j,v',_,rfl,jv,pv,iss,isp⟩).as (Straight.pass push _)
    · obtain ⟨s,_,h1,h⟩ := WasmLink.Parse.get_bind.1 h
      obtain ⟨f,_,h2,h⟩ := WasmLink.Parse.get_bind.1 h
      obtain ⟨_,h⟩ := WasmLink.Parse.get_check.1 h
      obtain ⟨ps,_,h3,h⟩ := WasmLink.Parse.get_bind.1 h
      exact WasmLink.Parse.get_bind.2 ⟨s,_,h1,WasmLink.Parse.get_bind.2 ⟨f,_,h2,WasmLink.Parse.get_bind.2 ⟨ps,_,vec_same (fun _ _ _ _ => part_flat) h3,h⟩⟩⟩
  · intro lo r v h
    unfold bald_wasm_object_sections.comdats_loop.body
    exact Straight.pass (next32_none lo k h) _

#print axioms comdats_read
end WasmParse
