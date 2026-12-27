import DriverPcWritablePrune
import DriverRoutePagesAssign

/-! Actual default-address assignment with the shipped foreign callees.
Nothing here requires turning off RELRO. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverPcWritable
open LoadStage DefaultCalls DriverAddressPass
open DriverRoutePages (Groups policy Filed Safe)
open bald_layout_default_addresses (Options Addresses assign)

structure Batch (xs : Slice Step.Section) (order : Slice LoadBody.Id) (ss : List Step.Section)
    (now : Bool) : Prop where
  row : LoadBody.Ordered xs order ss
  whole : ∀ (k : Nat) s, xs.val[k]? = some s → k ∈ order.val.map LoadBody.number
  ne : ss ≠ []
  few : ss.length ≤ 8
  rows : ∀ s ∈ ss, Row s
  page : ∀ s ∈ ss, s.align.val ≤ 4096
  small : ∀ s ∈ ss, s.size.val ≤ 4096
  pad : ∀ s ∈ ss, ¬ PaddedBss.Bss s
  free : ∀ s ∈ ss, bald_layout_builtin_step.relro.in_relro_for s now false = ok false ∧
    bald_layout_builtin_step.relro.has_lazy_header s = ok false

structure Image (o : Options) : Prop where
  rules : Settings (DefaultStage.ruled o none)
  page : o.base.val % 4096 = 0
  low : 598016 < o.base.val
  high : o.base.val + o.headers.val ≤ 2^45
  positive : 0 < o.headers.val
  room : o.headers.val ≤ 4096

variable {ss : List Step.Section} {xs ys : Slice Step.Section} {order : Slice LoadBody.Id}
    {v : alloc.vec.Vec Seg.Segment} {o : Options} {a : Addresses} {now : Bool}

theorem Batch.mem (b : Batch xs order ss now) (s) (m : s ∈ xs.val) : s ∈ ss := by
  obtain ⟨k,e⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨_,_,f⟩ := LayoutStage.position b.row (b.whole k s e)
  exact List.mem_of_getElem? (f.trans e)

theorem Batch.tiny (b : Batch xs order ss now) (s) (m : s ∈ ss) : Small s := by
  refine ⟨(b.rows s m).aligned,b.page s m,b.small s m,?_⟩
  rcases (b.rows s m).flags with f|f <;> rw [f] <;> decide

theorem Batch.ready (b : Batch xs order ss o.now) (i : Image o) :
    DefaultStage.Ready xs order ss o policy := by
  have load : UScalar.val (ty := .U64) o.pages.load = 4096 := congrArg UScalar.val i.rules.load
  have := b.few
  exact ⟨b.row,usual b.rows,fun k s e _ => b.whole k s e,b.ne,by scalar_tac,⟨rfl,rfl⟩,
    ⟨i.rules.fit.load,i.rules.fit.relro,i.rules.fit.word⟩,by rw [load]⟩

/-- In particular, the reserved header LOAD is not one of the two
permission runs counted by mapped_load_count. -/
structure Assigned (xs ys : Slice Step.Section) (order : Slice LoadBody.Id)
    (v : alloc.vec.Vec Seg.Segment) (o : Options) (a : Addresses) : Prop where
  run : assign (σ := Unit) (over given xs) order (vec back v) o = ok (.Ok a,over given ys)
  base : a.base = o.base
  low : a.memory.val < 2^47
  file : a.file.val ≤ 593920
  empty : a.relro.size = 0#u64
  shape : a.segments.val.map (fun g => span (mapped g)) = (1,0,4) :: v.val.map span
  each : ∀ g ∈ a.segments.val, Filed (mapped g)

set_option maxHeartbeats 1200000 in
theorem succeeds (b : Batch xs order ss o.now) (i : Image o) (l : Groups ss v)
    (pay : ∀ g ∈ v.val, Payload ss g) :
    ∃ ys a, Assigned xs ys order v o a := by
  rcases SectionStep.sum o.base o.headers with ⟨address,add,av,_⟩|⟨_,bad⟩
  swap
  · have := i.high; unfold bound at bad; omega
  obtain ⟨bss,runB,choice,_⟩ := PaddedBss.found xs o.word
  have no : bss = none := by
    rcases choice with e|c
    · exact e
    cases bss with
    | none => rfl
    | some k =>
      obtain ⟨s,e,h,_⟩ := c.1 k rfl
      exact absurd h (b.pad s (b.mem _ (List.mem_of_getElem? e)))
  subst bss
  let input := vec (fun g => opened (mapped g)) (vec back v)
  obtain ⟨out,zs,d,ts,gs,T,lay,start,low,last,list,row,other,laid⟩ :=
    headers l i.rules b.row b.few o.now b.tiny b.free o.base i.page
      (c := ⟨address,o.headers,none,0#u64⟩) (av.trans_le i.high) i.room rfl input
      (by simp only [input,DefaultStage.vec_val,List.map_map]; rfl)
  let w := vec mapped (vec (fun g => back (closed g)) zs)
  obtain ⟨z,file,filtered,le,shape,each⟩ := prune l pay laid row b.ne o.base i.positive (w := w)
    (by simp only [w,DefaultStage.vec_val,List.map_map,list,List.map_cons]; rfl)
  obtain ⟨spot,final_,find,go⟩ := tailCalls l b.rows laid row b.whole other o.base file
  let a : Addresses :=
    { base := o.base, segments := vec back z, memory := d.address, file
      relro := ⟨0#u64,spot,0#u64⟩ }
  refine ⟨over unfiled final_,a,?_,rfl,low,le_trans le last,rfl,?_,?_⟩
  · unfold assign
    simp only [lift,bind_ok,add]
    refine (Straight.pass (x := none) ?_ _).trans ?_
    · change bald_layout_builtin_step.plain.padded_bss (over taken (over given xs)) o.word = _
      rwa [DefaultStage.taken_given]
    refine (Straight.pass (x := (core.result.Result.Ok (),over given out,
      vec (fun g => back (closed g)) zs,o.base,uncursor d)) ?_ _).trans ?_
    · change (do
        let (res,ys',gs',base',c') ← bald_layout_builtin_step.plain.layout_with_headers (over taken (over given xs))
          order input o.base ⟨address,o.headers,none,0#u64⟩ (DefaultStage.ruled o none) o.now
        ok (result res,over given ys',vec (fun g => back (closed g)) gs',base',uncursor c')) = _
      rw [DefaultStage.taken_given]
      exact Straight.pass lay (fun p => ok (result p.1,over given p.2.1,
        vec (fun g => back (closed g)) p.2.2.1,p.2.2.2.1,uncursor p.2.2.2.2))
    simp only [uncurry_apply_pair]
    refine (Straight.pass (x := (vec back z,file)) ?_ _).trans ?_
    · change (bald_layout_segments.omit_empty_loads w (over (fun s => grouped (taken s)) (over given out))
        order d.offset o.headers >>= fun p => ok (vec back p.1,p.2)) = _
      rw [DefaultStage.over_comp]
      exact Straight.pass filtered (fun p => ok (vec back p.1,p.2))
    simp only [uncurry_apply_pair,bald_layout_default_addresses.protected,uncursor,start,bind_ok]
    refine (Straight.pass (x := spot) ?_ _).trans ?_
    · change bald_layout_builtin_step.relro.file_offset (over taken (over given out)) 0#u64 o.base = _
      rwa [DefaultStage.taken_given]
    simp only [bald_layout_default_addresses.bald_address_domains.FileOffset.get,bind_ok]
    refine (Straight.pass (x := (core.result.Result.Ok (),over given (over unfiled final_),file)) ?_ _).trans rfl
    change (bald_layout_unloaded.place (over (fun s => filed (taken s)) (over given out)) order file >>=
      fun p => ok (p.1,over (fun s => given (unfiled s)) p.2.1,p.2.2)) = _
    rw [DefaultStage.over_comp,DefaultStage.over_comp]
    exact Straight.pass go (fun p => ok (p.1,over (fun s => given (unfiled s)) p.2.1,p.2.2))
  · simp only [a,DefaultStage.vec_val,List.map_map]; exact shape
  · simp only [a,DefaultStage.vec_val]; exact List.forall_mem_map.mpr each

def placedAt (seed : BaldStage.Addresses) (o : Options) (ys : Slice Step.Section) (a : Addresses)
    (finish : Nat) : BaldStage.Addresses :=
  addresses {seed with finish, headers := o.headers.val} ys a

theorem Assigned.coverage (call : Assigned xs ys order v o a) (b : Batch xs order ss o.now) (i : Image o)
    (group : bald_layout_segments.default_segments (over grouped xs) order policy = ok v)
    (seed : BaldStage.Addresses) :
    ∃ finish ≤ a.file.val, ∃ ts start, let data := placedAt seed o ys a finish
      LayoutStage.Sited (xs.val.map staged) data ∧ LayoutStage.Alone data ∧
      DefaultStage.Covers order ts data ∧ Laid (ss.map staged) (ts.map staged) data start ∧
      ∀ g ∈ data.segments, Safe g := by
  obtain ⟨T,_,tests⟩ := RelroTests.tests o.now
  obtain ⟨_,out,finish,_,ts,eq,_,_,_,files,more⟩ :=
    DefaultStage.assigned (b.ready i) T tests group (DefaultStage.vec_val back v) call.run call.low
  have same := congrArg (over taken) eq
  rw [DefaultStage.taken_given,DefaultStage.taken_given] at same
  subst out
  let data := placedAt seed o ys a finish.val
  have page : UScalar.val (ty := .U64) o.pages.load = 4096 := congrArg UScalar.val i.rules.load
  have paged : Paged data (UScalar.val (ty := .U64) o.pages.load) := by
    rw [page]
    exact ⟨Nat.dvd_refl _,Nat.dvd_refl _,by change valid 4096 = true; decide⟩
  obtain ⟨site,⟨start,laid⟩,cover,alone,_,_,_,_,_,base,_,near,held⟩ := more data rfl rfl rfl paged le_rfl
  have lt : data.finish < base := by
    rw [page] at near
    change finish.val < base
    have := files.grows
    have := call.file
    have := i.low
    omega
  refine ⟨finish.val,files.grows,ts,start,site,alone,cover,laid,?_⟩
  intro g m
  change g ∈ a.segments.val.map (fun x => final (mapped x)) at m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  exact DriverRoutePages.safe site alone held lt _ (List.mem_map_of_mem mx) (call.each x mx).1 (call.each x mx).2

#print axioms Batch.mem
#print axioms Batch.tiny
#print axioms Batch.ready
#print axioms succeeds
#print axioms Assigned.coverage
end DriverPcWritable
