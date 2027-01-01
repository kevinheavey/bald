import DriverPcWritableStep

/-! Run both translated loops. The section loop spends at most two
pages per step. The segment loop budgets two more pages for opening
each LOAD. These conservative bounds suffice even for short files
whose LOADs all have different permissions. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted
namespace DriverPcWritable
open SectionStep LoadStart LoadPlace LoadBody LoadLayout
set_option linter.unusedSimpArgs false

variable {r : plain.Rules} {xs : Slice Section} {ss : List Section} {order : Slice Id}
    {F : Type} {inst : core.ops.function.Fn F Section plain.Traits} {f : F}
    {T : Section → plain.Traits} {c : plain.Cursor}

structure Pending (T : Section → plain.Traits) (ss : List Section) (n : Nat) : Prop where
  small : ∀ x ∈ ss, Small x
  free : ∀ i s, n ≤ i → ss[i]? = some s → T s = ⟨false,false⟩

theorem Pending.next {n : Nat} {y : Section} (p : Pending T ss n) (d : Small y) :
    Pending T (ss.set n y) (n+1) := by
  constructor
  · intro t m
    rcases List.mem_or_eq_of_mem_set m with a|a
    · exact p.small _ a
    · subst t; exact d
  · intro i t lt e
    rw [List.getElem?_set_ne (by omega)] at e
    exact p.free i t (by omega) e

theorem sectionsSmall (tests : Tests inst f T) (h : Settings r)
    (row : Ordered xs order ss) (first last : Std.Usize) (low : first.val ≤ last.val)
    (high : last.val < ss.length) (few : ss.length ≤ 8) (p : Pending T ss first.val)
    (v : c.address.val ≤ 2^46 + 8192) (file : c.offset.val ≤ 2^46 + 8192) (start : c.relro_start = none) :
    ∃ ys w d ts, plain.sections inst xs order (first,last)
        ⟨c.address,c.offset,false,false,none⟩ c r f = ok (.Ok (),ys,w,d) ∧
      Ordered ys order ts ∧ Pending T ts (last.val+1) ∧
      w.address = c.address ∧ w.offset = c.offset ∧ Line w d ∧ w.relro = false ∧
      d.relro_start = none ∧ c.offset.val ≤ d.offset.val ∧ d.address.val ≤ c.address.val + 65536 := by
  have fits := row.fits
  let I (n : Nat) (a : Slice Section × plain.Within × plain.Cursor × Std.Usize) :=
    a.2.2.2.val = n ∧ n ≤ last.val + 1 ∧ ∃ ts, Ordered a.1 order ts ∧ Pending T ts n ∧
    a.2.1.address = c.address ∧ a.2.1.offset = c.offset ∧ Line a.2.1 a.2.2.1 ∧
    a.2.1.relro = false ∧ a.2.2.1.relro_start = none ∧ c.offset.val ≤ a.2.2.1.offset.val ∧
    a.2.2.1.address.val ≤ c.address.val + 8192 * n
  simp only [plain.sections,plain.sections_loop,uncurry_apply_pair]
  have goal := LoopRun.run
    (fun (a : Slice Section × plain.Within × plain.Cursor × Std.Usize) =>
      plain.sections_loop.body inst order r f last a.1 a.2.1 a.2.2.1 a.2.2.2) (last.val + 1) I
    (fun b => b.1 = .Ok () ∧ ∃ ts, Ordered b.2.1 order ts ∧ Pending T ts (last.val+1) ∧
      b.2.2.1.address = c.address ∧ b.2.2.1.offset = c.offset ∧ Line b.2.2.1 b.2.2.2 ∧ b.2.2.1.relro = false ∧
      b.2.2.2.relro_start = none ∧ c.offset.val ≤ b.2.2.2.offset.val ∧ b.2.2.2.address.val ≤ c.address.val + 65536)
    ?_ first.val (xs,⟨c.address,c.offset,false,false,none⟩,c,first)
    ⟨rfl,by omega,ss,row,p,rfl,rfl,⟨le_rfl,by simp [Nat.add_comm]⟩,rfl,start,le_rfl,Nat.le_add_right ..⟩
  · obtain ⟨⟨res,y,w,d⟩,run,e,ts,q⟩ := goal
    change res = _ at e
    subst res
    exact ⟨y,w,d,ts,run,q⟩
  rintro n ⟨outs,w,d,k⟩ st
  simp only [I] at st
  obtain ⟨rfl,le,ts,o,ready,va,fa,line,off,none_,later,top⟩ := st
  simp only
  unfold plain.sections_loop.body
  by_cases more : k.val ≤ last.val
  swap
  · refine .inr ⟨(.Ok (),outs,w,d),by rw [ite_eq_right (by scalar_tac)],rfl,ts,o,?_,va,fa,line,off,none_,later,?_⟩
    · rw [show last.val + 1 = k.val by omega]; exact ready
    · simp only; omega
  rw [ite_eq_left (by scalar_tac)]
  have len := o.length.symm.trans row.length
  obtain ⟨s,at_⟩ : ∃ s, ts[k.val]? = some s := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨id,j,get,is,index,jv,there⟩ := o.fetch k at_
  have d₀ := ready.small _ (List.mem_of_getElem? at_)
  have test := (tests s).1.trans (congrArg ok (ready.free _ _ le_rfl at_))
  have eq : core.option.PartialEqOption.eq core.cmp.PartialEqUsize r.bss (some j) = ok false := by
    rw [h.bss]; rfl
  obtain ⟨t,w',d',run,spec⟩ := putSmall h d₀ line off (by omega) (by rw [fa]; omega)
  obtain ⟨k',u1,u2,u3⟩ := LoopRun.up k (by omega)
  have keep : Small t := by
    have e := spec.same
    rw [spec.size.2 rfl] at e
    rw [e]
    exact ⟨d₀.validAlign,d₀.page,d₀.size,d₀.localFree⟩
  have no : d'.relro_start = none := by
    cases e : d'.relro_start with
    | none => rfl
    | some x =>
      obtain ⟨_,⟨_,g⟩,_⟩ := (spec.starts (by simp [off])).fresh none_ x e
      simp [Guarded] at g
  have reach := spec.reach
  have notls : overlay s = false := by simp [overlay,d₀.localFree]
  simp only [notls,toll,off,Bool.false_eq_true,ite_false,false_and,or_self,Nat.add_zero,spec.size.2 rfl] at reach
  have bound_ := (skew_min d.address.val 0 s.align.val (valid_pos d₀.validAlign)).2.2.1
  have := d₀.size
  have := d₀.page
  unfold Mir.up at reach
  refine .inl ⟨(outs.set j t,w',d',k'),?_,by omega,u3,by omega,_,(o.write t is jv).1,ready.next keep,
    spec.line.1.trans va,spec.line.2.1.trans fa,spec.line.2.2,?_,no,le_trans later spec.later.2,?_⟩
  · simp only [get,index,LoopRun.slot there,test,eq,run,bind_ok,uncurry_apply_pair,
      core.result.Result.is_err,Bool.false_eq_true,ite_false,u1,u2,lift]
  · exact Bool.eq_false_iff.mpr fun a => (spec.starts (by simp [off])).runs a no
  · simp only; omega

theorem closeSmall (g : Segment) (widest : Std.U64) (w : plain.Within) (d : plain.Cursor)
    (r : plain.Rules) (off : w.relro = false) (hw : valid widest.val) (line : Line w d)
    (low : w.offset.val ≤ d.offset.val) : ∃ g', plain.close g widest w d r = ok (.Ok (),g',d) := by
  obtain ⟨m,sub,wrap,_⟩ := skewed widest hw
  obtain ⟨n,sub₁,wrap₁,_⟩ := Straight.minus64 d.offset w.offset low
  obtain ⟨k,sub₂,wrap₂,_⟩ := Straight.minus64 d.address w.address line.1
  simp only [plain.close,off,Bool.false_eq_true,ite_false,bind_ok,uncurry_apply_pair,okSome,branchOk,
    sub₁,wrap₁,sub₂,wrap₂,sub,wrap,lift,bald_arithmetic.Pow2Alignment.get]
  split <;> exact ⟨_,rfl⟩

theorem loadSmall (tests : Tests inst f T) (h : Settings r) (row : Ordered xs order ss)
    (g : Segment) (lo : g.first.val ≤ g.last.val) (hi : g.last.val < ss.length)
    (few : ss.length ≤ 8) (p : Pending T ss g.first.val)
    (base : Std.U64) (prev : Option Std.U32) (v : c.address.val ≤ 2^46) (file : c.offset.val ≤ 2^46)
    (start : c.relro_start = none) :
    ∃ ys g' d ts, plain.load inst xs order g (base,prev) c r f = ok (.Ok (),ys,g',d) ∧
      Ordered ys order ts ∧ Pending T ts (g.last.val+1) ∧ d.relro_start = none ∧
      d.address.val ≤ c.address.val + 73728 ∧ d.offset.val ≤ c.offset.val + 73728 := by
  obtain ⟨s,at_⟩ : ∃ s, ss[g.first.val]? = some s := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨id,j,get,-,index,-,there⟩ := row.fetch g.first at_
  obtain ⟨W,wide,hw,most⟩ := widest_exact xs order ss row (fun t m => (p.small _ m).validAlign) g.first g.last hi
  obtain ⟨W',wide',page⟩ := widestSmall row p.small g.first g.last hi
  obtain rfl : W = W' := by simpa using wide.symm.trans wide'
  obtain ⟨a,b,opened,av,bv⟩ := openSmall h v file base prev g.flags s.align W
    (p.small _ (List.mem_of_getElem? at_)).validAlign hw (most _ _ le_rfl lo at_) page
  obtain ⟨ys,w,d,ts,run,o,q,va,fa,line,off,none_,later,top⟩ :=
    sectionsSmall tests h row g.first g.last lo hi few p
      (c := {c with address := a, offset := b}) (by simp only; omega) (by simp only; omega) start
  simp only at va fa later top
  obtain ⟨g',shut⟩ := closeSmall g W w d r off hw line (by rw [fa]; exact later)
  refine ⟨ys,g',d,ts,?_,o,q,none_,by omega,?_⟩
  · simp only [plain.load,get,index,LoopRun.peek there,wide,opened,bind_ok,uncurry_apply_pair,
      found,fine,core.result.Result.map_err,run,shut]
  · unfold Line at line; rw [va,fa] at line; omega

#print axioms Pending.next
#print axioms sectionsSmall
#print axioms closeSmall
#print axioms loadSmall
end DriverPcWritable
