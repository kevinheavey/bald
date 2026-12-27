import DriverPcWritableLoop
import DriverPcWritableGroups

/-! Discharge the overflow branch of the translated page loop, then
apply the existing layout specification to that same execution. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverPcWritable
open LoadPlace LoadBody LoadLayout
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000

variable {r : plain.Rules} {xs : Slice Section} {ss : List Section} {order : Slice Id}
    {F : Type} {inst : core.ops.function.Fn F Section plain.Traits} {f : F}
    {T : Section → plain.Traits} {c : plain.Cursor}

theorem layoutSmall (tests : Tests inst f T) (h : Settings r) (row : Ordered xs order ss)
    (p : Pending T ss 0) (few : ss.length ≤ 8) (gs : Slice Segment)
    (each : ∀ g ∈ gs.val, g.first.val ≤ g.last.val ∧ g.last.val < ss.length)
    (sorted : gs.val.Pairwise fun a b => a.last.val < b.first.val)
    (len : gs.val.length ≤ 8) (base : Std.U64)
    (v : c.address.val ≤ 2^45) (file : c.offset.val ≤ 4096) (start : c.relro_start = none) :
    ∃ ys zs d, plain.layout inst xs order gs base c r f = ok (.Ok (),ys,zs,d) ∧
      d.relro_start = none ∧ d.address.val < 2^47 ∧ d.offset.val ≤ 593920 := by
  have fits := gs.property
  simp only [plain.layout,plain.layout_loop]
  have goal := LoopRun.run
    (fun (a : Slice Section × Slice Segment × plain.Cursor × Option Std.U32 × Std.Usize) =>
      plain.layout_loop.body inst order base r f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) gs.val.length
    (fun n a => a.2.2.2.2.val = n ∧ n ≤ gs.val.length ∧ a.2.1.val.length = gs.val.length ∧
      (∀ i, n ≤ i → a.2.1.val[i]? = gs.val[i]?) ∧
      a.2.2.1.relro_start = none ∧ a.2.2.1.address.val ≤ c.address.val + 73728 * n ∧
      a.2.2.1.offset.val ≤ c.offset.val + 73728 * n ∧
      ∃ ts, Ordered a.1 order ts ∧ ∀ (j : Nat) g, n ≤ j → gs.val[j]? = some g → Pending T ts g.first.val)
    (fun b => b.1 = .Ok () ∧ b.2.2.2.relro_start = none ∧
      b.2.2.2.address.val < 2^47 ∧ b.2.2.2.offset.val ≤ 593920)
    ?_ 0 (xs,gs,c,none,0#usize)
    ⟨rfl,Nat.zero_le _,rfl,fun _ _ => rfl,start,by simp,by simp,ss,row,
      fun _ _ _ _ => ⟨p.small,fun i s _ e => p.free i s (Nat.zero_le _) e⟩⟩
  · obtain ⟨⟨res,y,z,d⟩,run,e,q⟩ := goal
    change res = _ at e
    subst res
    exact ⟨y,z,d,run,q⟩
  rintro n ⟨outs,segs,d,previous,k⟩ ⟨rfl,le,size,rest,none_,addr_,off,ts,o,next⟩
  simp only at le size rest none_ addr_ off o next ⊢
  have length : (Slice.len segs).val = gs.val.length := by simpa using size
  unfold plain.layout_loop.body
  by_cases more : k.val < gs.val.length
  swap
  · refine .inr ⟨(.Ok (),outs,segs,d),?_,rfl,none_,by simp only; omega,by simp only; omega⟩
    simp only
    rw [ite_eq_right (by rw [UScalar.lt_equiv,length]; exact more)]
  have at_ := List.getElem?_eq_getElem more
  have here := (rest k.val le_rfl).trans at_
  obtain ⟨low,high⟩ := each _ (List.getElem_mem more)
  have eq := o.length.symm.trans row.length
  obtain ⟨ys,g',d',us,run,o',p',no,top,end_⟩ := loadSmall tests h o _ low (by omega)
    (by omega) (next _ _ le_rfl at_) base previous (c := d) (by omega) (by omega) none_
  have lt : k < Slice.len segs := by rw [UScalar.lt_equiv,length]; exact more
  obtain ⟨k',u1,u2,u3⟩ := LoopRun.up k (by omega)
  refine .inl ⟨(ys,segs.set k g',d',some g'.flags,k'),?_,more,u3,more,?_,?_,no,
    by simp only [Nat.mul_succ,← Nat.add_assoc]; exact le_trans top (Nat.add_le_add_right addr_ _),
    by simp only [Nat.mul_succ,← Nat.add_assoc]; exact le_trans end_ (Nat.add_le_add_right off _),us,o',?_⟩
  · simp only [lt,ite_true,LoopRun.slot here,run,bind_ok,uncurry_apply_pair,fine,u1,u2,lift]
  · simp [size]
  · intro i hi
    simp only [Slice.set_val_eq,List.getElem?_set_ne (show k.val ≠ i by omega)]
    exact rest i (by omega)
  · intro j g hj e
    have lt := (List.getElem?_eq_some_iff.mp e).1
    have sep := List.pairwise_iff_getElem.mp sorted _ _ more lt hj
    rw [(List.getElem?_eq_some_iff.mp e).2] at sep
    exact ⟨p'.small,fun i s le f => p'.free i s (le_trans sep le) f⟩

open LoadStage
open DriverRoutePages (Groups inside)

def leading (base headers : Std.U64) : Step.Segment :=
  ⟨4#u32,1#usize,0#usize,base,base,0#u64,headers,headers,0#u64⟩

/-- The header is inserted before the two (or more generally, at
most eight) ordinary LOADs. Keep the full ordered layout relation. -/
theorem headers {v : alloc.vec.Vec Seg.Segment} (l : Groups ss v)
    (h : Settings r) (row : Ordered xs order ss) (few : ss.length ≤ 8)
    (now : Bool) (small : ∀ s ∈ ss, Small s)
    (free : ∀ s ∈ ss, relro.in_relro_for s now false = ok false ∧ relro.has_lazy_header s = ok false)
    (base : Std.U64) (page : base.val % 4096 = 0) (mem : c.address.val ≤ 2^45)
    (file : c.offset.val ≤ 4096) (start : c.relro_start = none)
    (input : alloc.vec.Vec Step.Segment) (list : input.val = v.val.map opened) :
    ∃ ys zs d ts gs T, plain.layout_with_headers xs order input base c r now = ok (.Ok (),ys,zs,base,d) ∧
      d.relro_start = none ∧ d.address.val < 2^47 ∧ d.offset.val ≤ 593920 ∧
      zs.val = leading base c.offset :: gs ∧ Ordered ys order ts ∧ Others order xs ys ∧
      LoadLayout.Laid r T order (v.val.map opened).length (v.val.map opened) gs c d ss ts := by
  obtain ⟨T,tests,isT⟩ := RelroTests.tests now
  have p : Pending T ss 0 := by
    refine ⟨small,fun i s _ e => ?_⟩
    obtain ⟨a,b⟩ := free s (List.mem_of_getElem? e)
    have x := (isT s).1.symm.trans a
    have y := (isT s).2.symm.trans b
    cases eq : T s
    simp_all only [Result.ok.injEq]
  have each : ∀ g ∈ input.slice.val, g.first.val ≤ g.last.val ∧ g.last.val < ss.length := by
    change ∀ g ∈ input.val, _
    rw [list]
    exact List.forall_mem_map.mpr (inside l)
  have ord : input.slice.val.Pairwise (fun a b => a.last.val < b.first.val) := by
    change input.val.Pairwise _
    rw [list]
    exact List.pairwise_map.mpr (l.order.imp fun a => a)
  have len : input.slice.val.length ≤ 8 := by
    change input.val.length ≤ 8
    rw [list,List.length_map]
    exact le_trans (HeadStage.count (inside l) l.order) few
  obtain ⟨ys,gs,d,lay,no,low,last⟩ := layoutSmall tests h row p few input.slice each ord len base mem file start
  obtain ⟨res,ys',gs',d',call,spec⟩ := LoadLayout.laid _ now T tests xs order ss row r h.fit
    (fun s m => (small s m).validAlign) input.slice each ord base c (by simp [h.apart])
  obtain ⟨er,ey,eg,ed⟩ : res = .Ok () ∧ ys' = ys ∧ gs' = gs ∧ d' = d := by simpa using call.symm.trans lay
  subst res ys' gs' d'
  obtain ⟨ts,o,other,laid,_⟩ := spec rfl
  have short : gs.val.length < Std.Usize.max := by rw [laid.length]; scalar_tac
  have e : input.slice.val = v.val.map opened := list
  rw [e] at laid
  obtain ⟨skew,within,sv⟩ := SectionStep.within r.pages.load base h.fit.load
  have zero : skew = 0#u64 := UScalar.eq_of_val_eq (by rw [sv,h.load]; exact page)
  subst skew
  obtain ⟨b,sub,wrap,bv⟩ := Straight.minus64 base 0#u64 (Nat.zero_le _)
  have eb : b = base := UScalar.eq_of_val_eq (by simpa using bv)
  rw [eb] at sub wrap
  obtain ⟨size,add,more,sz⟩ := Straight.plus64 c.offset 0#u64 (by change c.offset.val + 0 ≤ _; rw [Std.U64.max_eq]; omega)
  obtain rfl : size = c.offset := UScalar.eq_of_val_eq (by simpa using sz)
  obtain ⟨out,put,is⟩ := Straight.result (alloc.vec.Vec.insert_spec ⟨gs⟩ 0#usize
    (leading base c.offset) (by simp) short)
  refine ⟨ys,out,d,ts,gs.val,T,?_,no,low,last,by rw [is]; rfl,o,other,laid⟩
  unfold plain.layout_with_headers
  unfold leading at put
  simp only [within,bind_ok,lift,sub,wrap,add,more,alloc.vec.Vec.deref_mut,uncurry_apply_pair,
    lay,fine,h.apart,ite_true,LoadStage.header,put]

#print axioms layoutSmall
#print axioms headers
end DriverPcWritable
