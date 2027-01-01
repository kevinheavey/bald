import LoadLayout

/-! Sufficient bounds for successful placement, including empty non-TLS
NOBITS. The protection switch may be on. Neither a lazy GOT nor a
protected section occurs in this part of the layout. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted
namespace DriverPcWritable
open SectionStep LoadStart LoadPlace LoadBody LoadLayout
-- Checked and wrapping builds use different increment and subtraction equations.
set_option linter.unusedSimpArgs false

structure Small (s : Section) : Prop where
  validAlign : valid s.align.val
  page : s.align.val ≤ 4096
  size : s.size.val ≤ 4096
  localFree : s.flags.val.testBit 10 = false

structure Settings (r : plain.Rules) : Prop where
  fit : Fit r
  load : r.pages.load = 4096#u64
  split : r.separate = .Loadable
  apart : r.apart = true
  bss : r.bss = none

variable {r : plain.Rules} {s : Section} {w : plain.Within} {c : plain.Cursor}

theorem acceptsSmall (h : Settings r) (d : Small s) (line : Line w c)
    (off : w.relro = false) (v : c.address.val ≤ 2^47) (f : w.offset.val ≤ 2^47) :
    let g := Step.mk s .Normal r.pages.relro false w.address w.offset c.address c.offset
      c.relro_start c.relro_end w.relro w.wrote w.tbss
    checked (config g) (cursors g) (input g false) = true := by
  intro g
  have free : extra (config g) (cursors g) (input g false) = 0 := by
    simp [g,extra,Mir.gap,config,unpaged]
  have loc : addr (config g) (cursors g) (input g false) = Mir.up c.address.val s.align.val := by
    unfold addr initial
    rw [free]
    simp [g,cursors,off,Mir.exitRun,input,Place.Input.tb,tls_both,d.localFree]
  have up := aligned c.address.val s.align.val (valid_pos d.validAlign)
  have top := (skew_min c.address.val 0 s.align.val (valid_pos d.validAlign)).2.2.1
  have := d.page
  have := d.size
  unfold Line at line
  refine accepts.mpr ⟨d.validAlign,h.fit.relro,?_,?_,.inr ⟨?_,?_⟩⟩
  · rw [free]; change c.address.val + 0 < 2^64; omega
  · rw [loc]; change Mir.up _ _ + s.size.val < 2^64; unfold Mir.up; omega
  · rw [loc]; exact le_trans line.1 up.1
  · unfold Place.pos
    rw [loc]
    simp only [g,cursors,config,input,Mir.file,bound,Mir.up]
    by_cases eq : decide (s.sh_type = 8#u32) = true <;> simp only [eq,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Eliminate both optional failures in place: the checked label
and the extra alignment of a TLS overlay. -/
theorem putSmall (h : Settings r) (d : Small s) (line : Line w c)
    (off : w.relro = false) (v : c.address.val ≤ 2^47) (f : w.offset.val ≤ 2^47) :
    ∃ t w' c', plain.place s false ⟨false,false⟩ w c r = ok (.Ok (),t,w',c') ∧
      Put r false ⟨false,false⟩ s t w w' c c' := by
  let g := Step.mk s .Normal r.pages.relro false w.address w.offset c.address c.offset
    c.relro_start c.relro_end w.relro w.wrote w.tbss
  obtain ⟨o,t,ran,out⟩ := placed_exactly g false h.fit.relro
  rw [ite_eq_left (acceptsSmall h d line off v f)] at out
  obtain ⟨rfl,_,_,same,_⟩ := out
  have next : plain.past_tbss t.section t.address = ok (some t.address) := by
    have tls : (t.section.flags &&& 1024#u64 != 0#u64) = false := by
      rw [flag _ _ 10 rfl,same]; exact d.localFree
    simp only [plain.past_tbss,tlsBit,lift,bind_ok,tls,Bool.false_eq_true,ite_false]
  have own : (if r.relro = true then ok (plain.Traits.mk false false,false)
      else ok (plain.Traits.mk false false,false) : Result (plain.Traits × Bool)) =
      ok (plain.Traits.mk false false,false) := by simp
  have reserve : plain.reserve 0#u64 w c r = ok (some false,w,c) := by
    simp [plain.reserve]
  obtain ⟨res,y,w',c',call,spec⟩ := put s false ⟨false,false⟩ w c r h.fit d.validAlign line (by simp)
  have yes : res = .Ok () := by
    unfold g at ran
    simp only [plain.place,own,ite_self,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false,
      reserve,okSome,branchOk,ran,next] at call
    split_ifs at call <;> simp only [bind_ok,Result.ok.injEq,Prod.mk.injEq] at call
    all_goals exact call.1.symm
  exact ⟨y,w',c',by rw [← yes]; exact call,spec yes⟩

/-- The widest alignment is still at most a page. -/
theorem widestSmall {xs : Slice Section} {order : Slice Id} {ss : List Section}
    (o : Ordered xs order ss) (small : ∀ x ∈ ss, Small x)
    (first last : Std.Usize) (high : last.val < ss.length) :
    ∃ a, plain.widest xs order first last = ok a ∧ a.val ≤ 4096 := by
  have fits := o.fits
  simp only [plain.widest,plain.widest_loop]
  refine LoopRun.run (fun (a : Std.U64 × Std.Usize) => plain.widest_loop.body xs order last a.1 a.2)
    (last.val + 1) (fun n a => a.2.val = n ∧ a.1.val ≤ 4096) _ ?_ first.val (1#u64,first) ⟨rfl,by show (1#u64 : Std.U64).val ≤ 4096; decide⟩
  rintro n ⟨a,k⟩ ⟨rfl,good⟩
  simp only at good ⊢
  unfold plain.widest_loop.body
  by_cases more : k.val ≤ last.val
  swap
  · exact .inr ⟨a,by rw [ite_eq_right (by scalar_tac)],good⟩
  rw [ite_eq_left (by scalar_tac)]
  obtain ⟨s,at_⟩ : ∃ s, ss[k.val]? = some s := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨id,j,get,-,index,-,there⟩ := o.fetch k at_
  obtain ⟨k',u1,u2,u3⟩ := LoopRun.up k (by omega)
  refine .inl ⟨(core.cmp.impls.OrdU64.max a s.align,k'),
    by simp only [get,index,LoopRun.peek there,lift,u1,u2,bind_ok],by omega,u3,?_⟩
  have := (small s (List.mem_of_getElem? at_)).page
  simp only [core.cmp.impls.OrdU64.max]
  split <;> scalar_tac

theorem rounded (x p : Std.U64) (valid_ : valid p.val) (le : p.val ≤ 4096) (low : x.val ≤ 2^48) :
    ∃ y, bald_arithmetic.Pow2Alignment.checked_align_up p x = ok (some y) ∧
      bald_arithmetic.checked_align_up_pow2 x p = ok (some y) ∧
      x.val ≤ y.val ∧ y.val ≤ x.val + 4096 := by
  have top := (skew_min x.val 0 p.val (valid_pos valid_)).2.2.1
  rcases alignUp p x valid_ with ⟨y,run,e,_⟩|⟨_,bad⟩
  · refine ⟨y,run,?_,by rw [e]; exact (aligned _ _ (valid_pos valid_)).1,by rw [e]; unfold Mir.up; omega⟩
    simp only [bald_arithmetic.checked_align_up_pow2,validated,bind_ok,ite_eq_left valid_,run]
  · unfold bound Mir.up at bad; omega

theorem openSmall (h : Settings r) (v : c.address.val ≤ 2^46) (f : c.offset.val ≤ 2^46)
    (base : Std.U64) (prev : Option Std.U32) (flags : Std.U32) (first widest : Std.U64)
    (good : valid first.val) (hw : valid widest.val) (le : first.val ≤ widest.val) (page : widest.val ≤ 4096) :
    ∃ a b, plain.open c (base,prev) flags (first,widest) r =
        ok (some (a,b),{c with address := a, offset := b}) ∧
      a.val ≤ c.address.val + 8192 ∧ b.val ≤ c.offset.val + 8192 := by
  have p : r.pages.load.val = 4096 := by rw [h.load]; rfl
  obtain ⟨x,x1,x2,_,xv⟩ := rounded c.address r.pages.load h.fit.load p.le (by omega)
  obtain ⟨y,y1,y2,_,yv⟩ := rounded c.offset r.pages.load h.fit.load p.le (by omega)
  have pf : bald_elf_types.PF_X = ok 1#u32 := by
    rw [bald_elf_types.PF_X]
    exact Straight.shl _ _ (by decide)
  have follow : plain.follow c prev flags r = ok (some (x,y)) := by
    cases prev <;> simp [plain.follow,h.split,bald_arithmetic.Pow2Alignment.get,
      bald_layout_user_placement.next_segment_start,bald_layout_user_placement.pads_between,
      x1,x2,y1,y2,goes,pf,lift]
  obtain ⟨a,_,up,lo,av⟩ := rounded x first good (by omega) (by omega)
  obtain ⟨d,sub,wrap,dv⟩ := Straight.minus64 a x lo
  rcases sum y d with ⟨b,add,bv,_⟩|⟨_,bad⟩
  swap
  · unfold bound at bad; omega
  have one : first ≤ r.pages.load := by scalar_tac
  have two : ¬widest > r.pages.load := by scalar_tac
  have z : U64.checked_add b 0#u64 = some b := by
    rcases sum b 0#u64 with ⟨t,e,tv,_⟩|⟨_,bad⟩
    · rw [e]; exact congrArg some (UScalar.eq_of_val_eq (by simpa using tv))
    · have := limit b; simp at bad; omega
  obtain ⟨m,dec,wr,_⟩ := skewed widest hw
  have settle : plain.settle (x,y) (first,widest) r.pages.load = ok (some (a,b)) := by
    simp only [plain.settle,uncurry_apply_pair,up,bind_ok,goes,one,ite_true,sub,wrap,lift,add,dec,wr,two,ite_false,z]
  refine ⟨a,b,?_,by omega,by omega⟩
  cases prev <;> simp_all only [plain.open,uncurry_apply_pair,core.option.Option.is_none,Option.isNone,
    h.apart,ite_true,Bool.false_eq_true,ite_false,follow,bind_ok,goes,bald_arithmetic.Pow2Alignment.get,settle]

#print axioms acceptsSmall
#print axioms putSmall
#print axioms widestSmall
#print axioms rounded
#print axioms openSmall
end DriverPcWritable
