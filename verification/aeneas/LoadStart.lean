import SectionStep

/-! Where a LOAD of the default layout starts: on pages that no earlier LOAD
uses, at an address and a file offset that agree modulo the page size. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted SectionStep
namespace LoadStart
set_option linter.unusedSimpArgs false

theorem nests {a b : Nat} (ha : valid a) (hb : valid b) (le : a ≤ b) : a ∣ b := by
  have ea := eq_of_beq (Bool.and_eq_true _ _ |>.mp ha).1
  have eb := eq_of_beq (Bool.and_eq_true _ _ |>.mp hb).1
  rw [ea,eb] at le ⊢
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide)).mp le)

theorem coarser {a b x y : Nat} (d : a ∣ b) (h : x % b = y % b) : x % a = y % a := by
  rw [← Nat.mod_mod_of_dvd x d,h,Nat.mod_mod_of_dvd y d]

theorem raised (x a : Std.U64) (h : valid a.val) :
    (∃ z, bald_arithmetic.checked_align_up_pow2 x a = ok (some z) ∧ z.val = Mir.up x.val a.val) ∨
      bald_arithmetic.checked_align_up_pow2 x a = ok none := by
  rw [bald_arithmetic.checked_align_up_pow2,validated]
  simp only [bind_ok,ite_eq_left h]
  rcases alignUp a x h with ⟨z,run,is,_⟩|⟨run,_⟩
  · exact .inl ⟨z,run,is⟩
  · exact .inr run

theorem skewed (p : Std.U64) (h : valid p.val) :
    ∃ m, p - 1#u64 = ok m ∧ Std.U64.wrapping_sub p 1#u64 = m ∧
      ∀ f v : Std.U64, f.val + (core.num.U64.wrapping_sub v f &&& m).val = Mir.skew f.val v.val p.val := by
  obtain ⟨m,sub,wrap,is⟩ := less p h
  exact ⟨m,sub,wrap,fun f v => delta f v p m h is⟩

/-- The next LOAD starts at or above the next page. With separate loadable segments it starts on a page. -/
theorem following (mode : bald_layout_control.SeparateCode) (before flags : Std.U32) (v f p : Std.U64) (h : valid p.val) :
    ∃ r, bald_layout_user_placement.next_segment_start mode before flags v f p = ok r ∧
      ∀ a b, r = some (a,b) → Mir.up v.val p.val ≤ a.val ∧ f.val ≤ b.val ∧ a.val % p.val = b.val % p.val ∧
        (mode = .Loadable → a.val % p.val = 0) ∧ a.val ≤ v.val + p.val := by
  have code : bald_elf_types.PF_X = ok 1#u32 := by
    rw [bald_elf_types.PF_X]
    exact Straight.shl _ _ (by decide)
  obtain ⟨pad,which,when_⟩ : ∃ pad, bald_layout_user_placement.pads_between mode before flags = ok pad ∧ (mode = .Loadable → pad = true) := by
    cases mode <;> simp [bald_layout_user_placement.pads_between,code,lift]
  have start := segment_start v.val f.val p.val pad (valid_pos h)
  rw [bald_layout_user_placement.next_segment_start,which]
  simp only [bind_ok]
  cases pad
  · obtain ⟨m,sub,wrap,step⟩ := skewed p h
    simp only [Bool.false_eq_true,ite_false,core.num.U64.is_multiple_of,UScalar.is_multiple_of,lift,bind_ok]
    simp only [Mir.segment,Bool.false_eq_true,ite_false] at start
    have land (x : Std.U64) (is : x.val = if (v.val % p.val == 0) = true then v.val else v.val + p.val) :
        ∃ r, (do
          let i1 ← p - 1#u64
          let cf ← core.option.Try.branch (U64.checked_add f (core.num.U64.wrapping_sub x f &&& i1))
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val => ok (some (x,val))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.FromResidual.from_residual (Std.U64 × Std.U64) residual) = ok r ∧
        ∀ a b, r = some (a,b) → Mir.up v.val p.val ≤ a.val ∧ f.val ≤ b.val ∧ a.val % p.val = b.val % p.val ∧
          (mode = .Loadable → a.val % p.val = 0) ∧ a.val ≤ v.val + p.val := by
      rcases sum f (core.num.U64.wrapping_sub x f &&& m) with ⟨g,add,gv,_⟩|⟨add,_⟩
      · refine ⟨some (x,g),by simp only [sub,bind_ok,add,goes],?_⟩
        rintro _ _ ⟨⟩
        rw [step f x,is] at gv
        rw [gv,is]
        exact ⟨start.2.2.2.1,start.2.1,start.2.2.1,fun h => absurd (when_ h) Bool.false_ne_true,by split <;> omega⟩
      · exact ⟨none,by simp only [sub,bind_ok,add,halts,quits],by simp⟩
    simp only [sub,wrap,bind_ok] at land ⊢
    by_cases on : (v.val % p.val == 0) = true
    · simp only [on,ite_true] at land ⊢
      exact land v rfl
    · rcases sum v p with ⟨w,add,wv,_⟩|⟨add,_⟩
      · simp only [on,ite_false,add,goes,bind_ok] at land ⊢
        exact land w wv
      · simp only [on,ite_false,add,halts,quits,bind_ok]
        exact ⟨_,rfl,by simp⟩
  · rcases raised v p h with ⟨a,up₁,av⟩|up₁ <;> rcases raised f p h with ⟨b,up₂,bv⟩|up₂ <;>
      simp only [up₁,up₂,ite_true,bind_ok,goes,halts,quits]
    · refine ⟨_,rfl,?_⟩
      rintro _ _ ⟨⟩
      simp only [Mir.segment,ite_true] at start
      rw [av,bv]
      exact ⟨le_rfl,start.2.1,start.2.2.1,fun _ => (aligned _ _ (valid_pos h)).2.1,(skew_min v.val 0 p.val (valid_pos h)).2.2.1.le⟩
    all_goals exact ⟨_,rfl,by simp⟩

/-- The first section is aligned. Whatever its LOAD needs, address and offset
still agree modulo the page size. -/
theorem settled (a o first widest page : Std.U64) (hf : valid first.val) (hw : valid widest.val) (hp : valid page.val)
    (among : first.val ≤ widest.val) (line : a.val % page.val = o.val % page.val) :
    ∃ r, plain.settle (a,o) (first,widest) page = ok r ∧
      ∀ v f, r = some (v,f) → a.val ≤ v.val ∧ o.val ≤ f.val ∧ v.val % first.val = 0 ∧ v.val % page.val = f.val % page.val ∧
        (page.val < widest.val → v.val % widest.val = f.val % widest.val) ∧ (a.val % page.val = 0 → v.val % page.val = 0) ∧
        v.val = Mir.up a.val first.val := by
  simp only [plain.settle,uncurry_apply_pair]
  rcases raised a first hf with ⟨v,up₁,vv⟩|up₁
  swap
  · simp only [up₁,bind_ok,halts,quits]
    exact ⟨_,rfl,by simp⟩
  have al := aligned a.val first.val (valid_pos hf)
  rw [← vv] at al
  have rests : a.val % page.val = 0 → v.val % page.val = 0 := by
    intro on
    by_cases le : first.val ≤ page.val
    · have : v.val ≤ a.val := al.2.2 _ le_rfl
        (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (nests hf hp le) (Nat.dvd_of_mod_eq_zero on)))
      rw [show v.val = a.val by have := al.1; omega]; exact on
    · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (nests hp hf (by omega)) (Nat.dvd_of_mod_eq_zero al.2.1))
  obtain ⟨d,sub,wrap,dv⟩ := Straight.minus64 v a al.1
  simp only [up₁,bind_ok,goes,sub,wrap,lift]
  obtain ⟨s,skip,sv⟩ : ∃ s : Std.U64, (if first ≤ page then ok d else ok 0#u64 : Result Std.U64) = ok s ∧
      s.val = if first.val ≤ page.val then d.val else 0 := by
    by_cases le : first.val ≤ page.val
    · exact ⟨d,ite_eq_left (by scalar_tac),(ite_eq_left le).symm⟩
    · exact ⟨0#u64,ite_eq_right (by scalar_tac),(ite_eq_right le).symm⟩
  simp only [skip,bind_ok]
  rcases sum o s with ⟨g,add,gv,_⟩|⟨add,_⟩
  swap
  · simp only [add,bind_ok,halts,quits]
    exact ⟨_,rfl,by simp⟩
  obtain ⟨m,sub₂,wrap₂,mv⟩ := skewed widest hw
  simp only [add,bind_ok,goes,sub₂,wrap₂]
  obtain ⟨k,move,kv⟩ : ∃ k : Std.U64, (if widest > page then ok (core.num.U64.wrapping_sub v g &&& m) else ok 0#u64 : Result Std.U64) = ok k ∧
      g.val + k.val = if page.val < widest.val then Mir.skew g.val v.val widest.val else g.val := by
    by_cases lt : page.val < widest.val
    · exact ⟨_,ite_eq_left (by scalar_tac),by rw [ite_eq_left lt]; exact mv g v⟩
    · exact ⟨0#u64,ite_eq_right (by scalar_tac),by rw [ite_eq_right lt]; rfl⟩
  simp only [move,bind_ok]
  rcases sum g k with ⟨f,add₂,fv,_⟩|⟨add₂,_⟩
  swap
  · simp only [add₂,bind_ok,halts,quits]
    exact ⟨_,rfl,by simp⟩
  simp only [add₂,bind_ok,goes]
  refine ⟨_,rfl,?_⟩
  rintro _ _ ⟨⟩
  have sk := skew_min g.val v.val widest.val (valid_pos hw)
  rw [kv] at fv
  by_cases lt : page.val < widest.val
  · rw [ite_eq_left lt] at fv
    have eq : v.val % widest.val = f.val % widest.val := by rw [fv]; exact sk.2.1.symm
    exact ⟨al.1,by rw [fv]; exact le_trans (by omega) sk.1,al.2.1,coarser (nests hp hw (by omega)) eq,fun _ => eq,rests,vv⟩
  · rw [ite_eq_right lt] at fv
    rw [ite_eq_left (by omega)] at sv
    refine ⟨al.1,by omega,al.2.1,?_,fun h => absurd h lt,rests,vv⟩
    rw [fv,gv,sv,dv,show v.val = a.val + (v.val - a.val) by omega,Nat.add_mod,line,← Nat.add_mod]
    congr 2; omega

/-- The first pages after what is placed so far. -/
theorem followed («at» : plain.Cursor) (previous : Option Std.U32) (flags : Std.U32) (rules : plain.Rules)
    (h : valid rules.pages.load.val) :
    ∃ r, plain.follow «at» previous flags rules = ok r ∧
      ∀ a b, r = some (a,b) → Mir.up «at».address.val rules.pages.load.val ≤ a.val ∧ «at».offset.val ≤ b.val ∧
        a.val % rules.pages.load.val = b.val % rules.pages.load.val ∧ (rules.separate = .Loadable → a.val % rules.pages.load.val = 0) ∧
        a.val ≤ «at».address.val + rules.pages.load.val := by
  unfold plain.follow
  cases previous with
  | some p =>
    simp only [bald_arithmetic.Pow2Alignment.get,bind_ok]
    exact following rules.separate p flags «at».address «at».offset rules.pages.load h
  | none =>
    simp only
    have al := aligned «at».address.val rules.pages.load.val (valid_pos h)
    have ao := aligned «at».offset.val rules.pages.load.val (valid_pos h)
    rcases alignUp rules.pages.load «at».address h with ⟨a,up₁,av,_⟩|⟨up₁,_⟩ <;>
      rcases alignUp rules.pages.load «at».offset h with ⟨b,up₂,bv,_⟩|⟨up₂,_⟩ <;>
      simp only [up₁,up₂,bind_ok,goes,halts,quits]
    · refine ⟨_,rfl,?_⟩
      rintro _ _ ⟨⟩
      rw [av,bv]
      exact ⟨le_rfl,ao.1,al.2.1.trans ao.2.1.symm,fun _ => al.2.1,(skew_min _ 0 _ (valid_pos h)).2.2.1.le⟩
    all_goals exact ⟨_,rfl,by simp⟩

/-- The start of a LOAD. The one that maps the headers starts at the image
base and leaves the cursors alone. Every other one starts at the cursors. -/
structure Opened (rules : plain.Rules) (base : Std.U64) (first widest : Nat) (previous : Option Std.U32)
    (from_ to_ : plain.Cursor) (v f : Std.U64) : Prop where
  relro : to_.relro_start = from_.relro_start ∧ to_.relro_end = from_.relro_end
  headers : previous = none → rules.apart = false → v = base ∧ f = 0#u64 ∧ to_ = from_
  fresh : ¬(previous = none ∧ rules.apart = false) → v = to_.address ∧ f = to_.offset ∧
    Mir.up from_.address.val rules.pages.load.val ≤ v.val ∧ from_.offset.val ≤ f.val ∧ v.val % first = 0 ∧
    v.val % rules.pages.load.val = f.val % rules.pages.load.val ∧
    (rules.pages.load.val < widest → v.val % widest = f.val % widest) ∧
    (rules.separate = .Loadable → v.val % rules.pages.load.val = 0)
  /-- It starts no later than the next page, aligned for its first section. -/
  near : ¬(previous = none ∧ rules.apart = false) → ∃ x ≤ from_.address.val + rules.pages.load.val, v.val = Mir.up x first

theorem opened («at» : plain.Cursor) (base : Std.U64) (previous : Option Std.U32) (flags : Std.U32) (first widest : Std.U64)
    (rules : plain.Rules) (hf : valid first.val) (hw : valid widest.val) (hp : valid rules.pages.load.val)
    (among : first.val ≤ widest.val) :
    ∃ r to_, plain.open «at» (base,previous) flags (first,widest) rules = ok (r,to_) ∧
      ∀ v f, r = some (v,f) → Opened rules base first.val widest.val previous «at» to_ v f := by
  simp only [plain.open,uncurry_apply_pair]
  by_cases lead : previous = none ∧ rules.apart = false
  · obtain ⟨rfl,apart⟩ := lead
    simp only [core.option.Option.is_none,Option.isNone,apart,ite_true,Bool.false_eq_true,ite_false]
    refine ⟨_,_,rfl,?_⟩
    rintro _ _ ⟨⟩
    exact ⟨⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl,rfl⟩,fun no => absurd ⟨rfl,apart⟩ no,fun no => absurd ⟨rfl,apart⟩ no⟩
  obtain ⟨r,run,spec⟩ := followed «at» previous flags rules hp
  have found : ∃ r to_, plain.open «at» (base,previous) flags (first,widest) rules = ok (r,to_) ∧
      ∀ v f, r = some (v,f) → Opened rules base first.val widest.val previous «at» to_ v f := by
    cases r with
    | none =>
      refine ⟨none,«at»,?_,by simp⟩
      cases previous <;> cases apart : rules.apart <;>
        simp_all [plain.open,core.option.Option.is_none,goes,halts,quits]
    | some s =>
      obtain ⟨a,b⟩ := s
      obtain ⟨high,later,line,whole,most⟩ := spec a b rfl
      obtain ⟨r,moved,spec⟩ := settled a b first widest rules.pages.load hf hw hp among line
      cases r with
      | none =>
        refine ⟨none,«at»,?_,by simp⟩
        cases previous <;> cases apart : rules.apart <;>
          simp_all [plain.open,core.option.Option.is_none,goes,halts,quits,bald_arithmetic.Pow2Alignment.get]
      | some s =>
        obtain ⟨v,f⟩ := s
        obtain ⟨p,q,x,y,z,w,up_⟩ := spec v f rfl
        refine ⟨some (v,f),{ «at» with address := v, offset := f },?_,?_⟩
        · cases previous <;> cases apart : rules.apart <;>
            simp_all [plain.open,core.option.Option.is_none,goes,halts,quits,bald_arithmetic.Pow2Alignment.get]
        · rintro _ _ ⟨⟩
          exact ⟨⟨rfl,rfl⟩,fun a b => absurd ⟨a,b⟩ lead,fun _ => ⟨rfl,rfl,by omega,by omega,x,y,z,fun h => w (whole h)⟩,fun _ => ⟨a.val,most,up_⟩⟩
  simpa only [plain.open,uncurry_apply_pair] using found

#print axioms opened

end LoadStart
