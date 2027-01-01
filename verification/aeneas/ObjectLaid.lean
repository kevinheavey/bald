import ObjectPlaces

/-! What is around the loop over the sections of one object: it starts with the object's own records, and what it finds is the result. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_plan ReplacedRooms
open PartialLoop (Gives)
open ObjectPlaces
namespace ObjectLaid
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] [Calls σ] {T : Type} (inst : core.ops.function.Fn T (Std.U64 × Std.U64) Bool)

abbrev Image := bald_elf_replace_image.Image (σ := σ)
abbrev Object := bald_elf_replace_object.Object (σ := σ)
/-- The places without a name are looked for once, when a section needs one. -/
abbrev once := lay_out.closure_1.Insts.CoreOpsFunctionFnOnceTupleOwn (σ := σ) inst
/-- Whether a place is one that the object or an object laid out with it had. -/
abbrev had := lay_out.closure_4.Insts.CoreOpsFunctionFnPairU64U64Bool (σ := σ) inst

/-- The loop is about this object: its sections, what the last link recorded of it, its number, its names and where the image has its
initializers. -/
structure Of (o : Object (σ := σ)) (old : Old) (image : Image (σ := σ)) (definitions : bald_elf_replace_plan_definitions.Definitions)
    (k : Nat) (site : Site (σ := σ)) : Prop where
  object : site.object = o
  was : site.old = old
  k : site.k.val = k
  pinned : site.pinned_in.val = definitions.pinned_in.val
  thunk : bald_elf_replace_image.Image.thunk_size image = ok site.thunk
  arrays : ∃ elf ranges first kept v, Old.replaced old = ok ranges ∧
    bald_elf_replace_own.initializers elf o (ranges,first) kept = ok v ∧ site.arrays.val = v.val

/-- What tells whether a place is in the old ranges of the object. -/
def ranges (old : Old) : Result bald_elf_replace_spans.holding_index.closure_2 := do
  let i ← core.slice.Slice.iter (alloc.vec.Vec.deref old.ranges)
  let m ← core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.U64 × Bool))
    (lay_out.closure_3.Insts.CoreOpsFunctionFnMutTupleShared13TupleU64U64BoolPairU64U64 inst) i ()
  bald_elf_replace_spans.holding (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.U64 × Bool))
    (lay_out.closure_3.Insts.CoreOpsFunctionFnMutTupleShared13TupleU64U64BoolPairU64U64 inst)) m

theorem lay_out_runs (par : bald_par.Par) (o : Object (σ := σ)) (old : Old) (pinned) (definitions : bald_elf_replace_plan_definitions.Definitions)
    (live : alloc.vec.Vec Bool) (eh) (areas : Areas) (plan : Plan (σ := σ)) (taken : bald_elf_replace_spans.Taken) (image : Image (σ := σ)) (elf) (options)
    (released : T) : Gives (lay_out inst par (o,old) pinned definitions live eh areas plan taken (image,elf,options,released)) fun r => ∀ laid, r.1 = .Ok laid →
      ∃ (site : Site (σ := σ)) (d done_ : Placed) (plan0 plan1 : Plan (σ := σ)) (own own' : core.cell.lazy.LazyCell _ _) (held : lay_out.closure_4 T),
        Of o old image definitions plan.objects.val.length site ∧ ranges inst old = ok held.1 ∧ held.2 = released ∧ (∃ e, core.cell.lazy.LazyCell.new (once inst) (e,old) = ok own) ∧ d.live = live ∧ Keeps plan0 plan ∧ Keeps r.2.2.1 plan1 ∧
        place_all (once inst) (had inst) par site d areas plan0 taken (own,held) = ok (.Ok (),done_,r.2.1,plan1,r.2.2.2,own') ∧
        laid.live = done_.live ∧ laid.address = done_.address ∧ laid.verify = done_.verify := by
  unfold lay_out
  dsimp only
  refine Gives.step fun s _ => Gives.step fun eh_section _ => Gives.step fun it _ => Gives.step fun ⟨b,_⟩ _ => ?_
  show Gives (if b = true then _ else _) _
  split
  · exact Gives.step fun _ _ => Gives.ret fun laid h => by cases h
  refine Gives.step fun pi _ => Gives.step fun identity _ => Gives.step fun again _ => Gives.step fun own lazy => Gives.step fun s2 was =>
    Gives.step fun o2 _ => Gives.step fun arrays put => Gives.step fun address _ => Gives.step fun it2 h2 => Gives.step fun m h3 =>
    Gives.step fun owns h4 => Gives.step fun align _ => Gives.step fun moved _ => Gives.step fun left _ => Gives.step fun movable _ =>
    Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _unfolding _ =>
    Gives.step fun thunk size => Gives.step fun ⟨r,done1,areas1,plan1,taken1,own1⟩ ran => Gives.step fun cf b => ?_
  cases r with
  | Err e =>
    obtain rfl := ParseRun.same b
    refine Gives.step fun r1 h => Gives.ret fun laid is => ?_
    obtain ⟨_,_,h⟩ := PartialLoop.bound ((show r1 = core.result.Result.Ok laid from is) ▸ h)
    cases ParseRun.same h
  | Ok v =>
  cases v
  obtain rfl := ParseRun.same b
  refine Gives.step fun plan2 told => Gives.step fun ⟨names,v⟩ _ => Gives.step fun v1 _ => Gives.step fun o3 _ => ?_
  have arrays2 : Keeps plan2 plan1 := by
    cases is : old.present with
    | none => rw [is] at told; obtain rfl := ParseRun.same told; exact ⟨rfl,rfl⟩
    | some present =>
      rw [is] at told
      obtain ⟨_,_,h⟩ := PartialLoop.bound told
      obtain rfl := ParseRun.same h; exact ⟨rfl,rfl⟩
  have result (eh1) (laid : Laid) (is : (⟨done1.live,done1.address,alloc.vec.Vec.new _,eh1,done1.verify⟩ : Laid) = laid) :
      laid.live = done1.live ∧ laid.address = done1.address ∧ laid.verify = done1.verify := by subst is; exact ⟨rfl,rfl,rfl⟩
  have k_ : (alloc.vec.Vec.len plan.objects).val = plan.objects.val.length := by simp
  have pins : (alloc.vec.Vec.deref definitions.pinned_in).val = definitions.pinned_in.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have arrays_ : (alloc.vec.Vec.deref arrays).val = arrays.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have held : ranges inst old = ok owns := (Straight.pass h2 _).trans ((Straight.pass h3 _).trans h4)
  cases o3 with
  | none =>
    refine Gives.step fun eh1 _ => Gives.ret fun laid is => ?_
    exact ⟨_,_,done1,{ plan with retemplate := again },plan1,own,own1,(owns,released),⟨rfl,rfl,k_,pins,size,_,_,_,_,_,was,put,arrays_⟩,held,rfl,⟨_,lazy⟩,rfl,⟨rfl,rfl⟩,arrays2,ran,result eh1 laid (core.result.Result.Ok.inj is)⟩
  | some index =>
    refine Gives.step fun r1 _ => Gives.step fun cf b => ?_
    cases r1 with
    | Err e =>
      obtain rfl := ParseRun.same b
      refine Gives.step fun r2 h => Gives.ret fun laid is => ?_
      obtain ⟨_,_,h⟩ := PartialLoop.bound ((show r2 = core.result.Result.Ok laid from is) ▸ h)
      cases ParseRun.same h
    | Ok val =>
      obtain rfl := ParseRun.same b
      refine Gives.step fun eh1 _ => Gives.ret fun laid is => ?_
      exact ⟨_,_,done1,{ plan with retemplate := again },plan1,own,own1,(owns,released),⟨rfl,rfl,k_,pins,size,_,_,_,_,_,was,put,arrays_⟩,held,rfl,⟨_,lazy⟩,rfl,⟨rfl,rfl⟩,arrays2,ran,result eh1 laid (core.result.Result.Ok.inj is)⟩

/-- What is known when a patch starts to lay out object `k`: `l` are the places that it has taken and `s` the claims. -/
structure Ready {land : Land} (R : ∀ held, Rests (σ := σ) (once inst) (had inst) held land) (arrays : Slice (Relaid σ)) (k : Nat)
    (l : List (Std.U64 × Std.U64)) (s : State) (areas : Areas) (plan : Plan (σ := σ)) (taken : bald_elf_replace_spans.Taken) : Prop where
  core : Core land k l s
  next : s.next = 0
  free : s.free = land.plain k
  has : ∀ held, (R held).has taken l
  unused : s.unused = ends areas
  valid : Valid areas
  arrays : alloc.vec.Vec.deref plan.arrays = arrays
  count : plan.objects.val.length = k

/-- What the loop over the sections needs to know of object `k`: where the last link had it, and the places among those that have no name
(`bald_elf_replace_own::places`). -/
structure Recorded {land : Land} (R : ∀ held, Rests (σ := σ) (once inst) (had inst) held land) (arrays : Slice (Relaid σ)) (image : Image (σ := σ))
    (released : T) (k : Nat) (o : Object (σ := σ)) (old : Old) (definitions : bald_elf_replace_plan_definitions.Definitions) : Prop where
  fits : ∀ site held, Of o old image definitions k site → ranges inst old = ok held.1 → held.2 = released → Fits (had inst) land site held arrays
  free : ∀ held e own, core.cell.lazy.LazyCell.new (once inst) (e,old) = ok own → (R held).cell own (land.plain k)

/-- Each section of the object that stays or comes has an address with all of its bytes among the claims, or is where the last link folded
other sections into it, or is thread-local. -/
def Placed_ (arrays : Slice (Relaid σ)) (image : Image (σ := σ)) (claimed : List Span) (k : Nat) (o : Object (σ := σ)) (old : Old)
    (definitions : bald_elf_replace_plan_definitions.Definitions) (laid : Laid) : Prop :=
  ∃ (site : Site (σ := σ)) (d : Placed), Of o old image definitions k site ∧ laid.live = d.live ∧ laid.address = d.address ∧ laid.verify = d.verify ∧
    ∀ i < o.elf.sections.val.length, Known site (Claimed site arrays claimed i) d i

/-- **One object.** If the patch lays the object out, it has only made more free claims, one after the other, and all sections of the
object have their places. -/
theorem laid_known {land : Land} {R : ∀ held, Rests (σ := σ) (once inst) (had inst) held land} {arrays : Slice (Relaid σ)} (par : bald_par.Par)
    (o : Object (σ := σ)) (old : Old) (pinned) (definitions : bald_elf_replace_plan_definitions.Definitions) (live : alloc.vec.Vec Bool) (eh)
    (areas : Areas) (plan : Plan (σ := σ)) (taken : bald_elf_replace_spans.Taken) (image : Image (σ := σ)) (elf) (options) (released : T) {k l s}
    (ready : Ready inst R arrays k l s areas plan taken) (recorded : Recorded inst R arrays image released k o old definitions) :
    Gives (lay_out inst par (o,old) pinned definitions live eh areas plan taken (image,elf,options,released)) fun r => ∀ laid, r.1 = .Ok laid →
      ∃ held l' s', Core land k l' s' ∧ (R held).has r.2.2.2 l' ∧ s'.unused = ends r.2.1 ∧ Valid r.2.1 ∧
        alloc.vec.Vec.deref r.2.2.1.arrays = arrays ∧ r.2.2.1.objects.val.length = k ∧ (∀ u ∈ s.claimed, u ∈ s'.claimed) ∧
        Placed_ arrays image s'.claimed k o old definitions laid := by
  obtain ⟨core_,new,free,has,unused,valid,rfl,rfl⟩ := ready
  refine (lay_out_runs inst par o old pinned definitions live eh areas plan taken image elf options released).imp fun r runs laid is => ?_
  obtain ⟨site,d,done_,plan0,plan1,own,own',held,of_,mine,theirs,⟨f,lazy⟩,_,keeps0,keeps1,ran,same⟩ := runs laid is
  have now : Now (once inst) (had inst) (R held) site (alloc.vec.Vec.deref plan0.arrays) l s areas plan0 taken own :=
    ⟨by rw [of_.k]; exact core_,has held,by rw [free]; exact recorded.free held f own lazy,unused,valid,rfl,by rw [of_.k,keeps0.2]⟩
  obtain ⟨l',s',now',more,each⟩ := place_all_known (once inst) (had inst) (R held) par site d areas plan0 taken own
    (by rw [keeps0.1]; exact recorded.fits site held of_ mine theirs) now new _ ran rfl
  refine ⟨held,l',s',of_.k ▸ now'.core,now'.has,now'.unused,now'.valid,?_,?_,more,site,done_,of_,same.1,same.2.1,same.2.2,?_⟩
  · rw [keeps1.1,← keeps0.1]; exact now'.arrays
  · rw [keeps1.2]; exact now'.count.trans of_.k
  · rw [← keeps0.1,← of_.object]; exact each

/-- `left` is what is left of `c` when the `n` bytes at `p` at its end are taken. -/
def Tail (c left : Cursor) (p n : Std.U64) : Prop := left.next = c.next ∧ left.end = p ∧ c.next ≤ p ∧ p.val + n.val ≤ c.end.val

/-- What `Cursor::reserve_template` promises, proved of the shipped Rust in `LinkAllocation.Extracted.route`: the thread-local
block gets the last bytes of one segment, and the other stays. -/
def Reserves : Prop := ∀ (relro data : Cursor) (n align : Std.U64), relro.next ≤ relro.end → data.next ≤ data.end →
  Gives (bald_elf_replace_spans.cursor.Cursor.reserve_template relro data n align) fun r => ∀ p, r.1 = .Ok p →
    (r.2.1 = relro ∧ Tail data r.2.2 p n) ∨ (r.2.2 = data ∧ Tail relro r.2.1 p n)

private theorem thread_locals (start) (it) (plan : Plan (σ := σ)) : Gives (template_loop0_loop0 it plan start) fun after => Keeps after plan := by
  refine Gives.loops (fun s => Keeps s.2 plan) ?_ ⟨rfl,rfl⟩
  rintro ⟨it,now⟩ keeps
  unfold template_loop0_loop0.body
  refine Gives.step fun ⟨o,it⟩ _ => ?_
  cases o with
  | none => exact Gives.ret keeps
  | some p =>
    obtain ⟨⟨⟨_,i⟩,k,_⟩,offset⟩ := p
    exact Gives.step fun _ _ => Gives.step fun ⟨_,_⟩ _ => Gives.ret keeps

private theorem no_ok (it order lives sections k data header segments sections' extended symtab symbols relocations group_of groups identity) :
    Gives (template_loop0_loop1 (σ := σ) it order lives sections k data header segments sections' extended symtab symbols relocations group_of groups
      identity) fun r => r.2.1 ≠ some (.Ok ()) := by
  refine Gives.loops (fun _ => True) ?_ trivial
  rintro ⟨it,sections⟩ _
  unfold template_loop0_loop1.body
  refine Gives.step fun ⟨o,it⟩ _ => ?_
  cases o with
  | none => exact Gives.ret (by simp)
  | some p =>
    refine Gives.step fun _ _ => Gives.step fun _ _ => ?_
    split
    · exact Gives.ret trivial
    refine Gives.step fun ⟨_,_⟩ _ => Gives.step fun _ _ => ?_
    split
    case isFalse => exact Gives.ret trivial
    refine Gives.step fun _ _ => ?_
    split
    · exact Gives.ret trivial
    refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => ?_
    split
    case isFalse => exact Gives.ret (by simp)
    refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun r _ => Gives.step fun cf is => ?_
    cases r with
    | Ok v => obtain rfl := ParseRun.same is; exact Gives.step fun _ _ => Gives.ret trivial
    | Err e =>
      obtain rfl := ParseRun.same is
      refine Gives.step fun r1 h => Gives.ret fun e => ?_
      obtain ⟨_,_,h⟩ := PartialLoop.bound (Option.some.inj e ▸ h)
      cases ParseRun.same h

/-- **The thread-local block.** Laid out afresh, it has the last bytes of one of the patch's own segments, free as every other claim. The
objects are laid out after it. -/
theorem template_known {land : Land} (reserves : Reserves) (image : Image (σ := σ)) (objects) (order) (lives) (areas : Areas) (plan : Plan (σ := σ)) (lld)
    {s : State} (lays : Lays land s) (unused : s.unused = ends areas) (valid : Valid areas) :
    Gives (template image objects order lives areas plan lld) fun r => r.1 = .Ok () → ∃ (p n : Std.U64) (t : State), Lays land t ∧ Valid r.2.1 ∧ Keeps r.2.2 plan ∧
      t.unused = ends r.2.1 ∧ t.claimed = span p n :: s.claimed ∧ (∃ x ∈ s.unused, Within (span p n) x) ∧ t.object = s.object ∧ t.free = s.free ∧ t.next = s.next ∧
      ∃ laid block, bald_elf_replace_tls.Rebuilt.placed laid p lld = ok block ∧ laid.initialized = n ∧ r.2.2.template = some block := by
  unfold template
  refine Gives.step fun pi _ => ?_
  dsimp only
  split
  · exact Gives.step fun _ _ => Gives.ret fun h => by cases h
  refine Gives.step fun it _ => Gives.step fun it _ => ?_
  refine Gives.loops (fun _ => True) ?_ trivial
  rintro ⟨it,sections⟩ _
  unfold template_loop0.body
  refine Gives.step fun ⟨o,it⟩ _ => ?_
  cases o with
  | some p =>
    obtain ⟨k,o1,_⟩ := p
    refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun ⟨_,o2,b⟩ inner => ?_
    cases o2 with
    | some r => exact Gives.ret fun h => (no_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inner (congrArg some h)).elim
    | none =>
      cases b with
      | true => exact Gives.ret trivial
      | false => exact Gives.step fun _ _ => Gives.ret fun h => by cases h
  | none =>
    refine Gives.step fun ⟨_,_⟩ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun shapes _ => Gives.step fun b _ => ?_
    split
    · exact Gives.step fun _ _ => Gives.ret fun h => by cases h
    refine Gives.step fun ⟨offsets,laid⟩ _ => Gives.step fun ⟨r,relro,data⟩ got => Gives.step fun cf is => ?_
    have got := reserves _ _ _ _ valid.2.2.2 valid.2.2.1 _ got
    cases r with
    | Err e =>
      obtain rfl := ParseRun.same is
      refine Gives.step fun r1 h => Gives.ret fun e => ?_
      obtain ⟨_,_,h⟩ := PartialLoop.bound ((show r1 = core.result.Result.Ok () from e) ▸ h)
      cases ParseRun.same h
    | Ok p =>
      obtain rfl := ParseRun.same is
      refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun plan1 told => Gives.step fun block placed => Gives.ret fun _ => ?_
      have keeps := thread_locals _ _ _ _ told
      have claim (before after : List Span) (c left : Cursor) (is : s.unused = before ++ rest c :: after) (tail : Tail c left p laid.initialized) :
          Lays land { s with claimed := span p laid.initialized :: s.claimed, unused := before ++ rest left :: after } ∧
            ∃ x ∈ s.unused, Within (span p laid.initialized) x := by
        obtain ⟨n,e,low,fit⟩ := tail
        have low : c.next.val ≤ p.val := low
        have within : Within (span p laid.initialized) (rest c) := ⟨low,fit⟩
        exact ⟨.claim lays (.fresh _ _ before after (rest c) (rest left) is within ⟨by simp [rest,n],by simp only [rest,e]; omega⟩
          (.inl (by simp [rest,span,e]))),_,by rw [is]; simp,within⟩
      have fine {c left : Cursor} (tail : Tail c left p laid.initialized) : left.next ≤ left.end := by rw [tail.1,tail.2.1]; exact tail.2.2.1
      rcases got p rfl with ⟨rfl,tail⟩ | ⟨rfl,tail⟩
      · obtain ⟨lays,home⟩ := claim [rest areas.code,rest areas.rodata] [rest areas.relro] areas.data data unused tail
        exact ⟨p,_,_,lays,⟨valid.1,valid.2.1,fine tail,valid.2.2.2⟩,keeps,rfl,rfl,home,rfl,rfl,rfl,laid,block,placed,rfl,rfl⟩
      · obtain ⟨lays,home⟩ := claim [rest areas.code,rest areas.rodata,rest areas.data] [] areas.relro relro unused tail
        exact ⟨p,_,_,lays,⟨valid.1,valid.2.1,valid.2.2.1,fine tail⟩,keeps,rfl,rfl,home,rfl,rfl,rfl,laid,block,placed,rfl,rfl⟩

/-- **The start.** Before the first object, the patch has claimed nothing but the thread-local block, if it lays that out afresh. -/
theorem started {land : Land} {R : ∀ held, Rests (σ := σ) (once inst) (had inst) held land} (reserves : Reserves) (areas : Areas) (plan : Plan (σ := σ))
    (taken : bald_elf_replace_spans.Taken) (spare : land.spare = ends areas) (valid : Valid areas) (first : plan.objects.val = [])
    (none_ : ∀ held, (R held).has taken []) :
    Ready inst R (alloc.vec.Vec.deref plan.arrays) 0 [] ⟨0,[],land.plain 0,land.spare,0⟩ areas plan taken ∧
    ∀ image objects order lives lld, Gives (template image objects order lives areas plan lld) fun r => r.1 = .Ok () → ∃ (p n : Std.U64) (t : State),
      Ready inst R (alloc.vec.Vec.deref plan.arrays) 0 [] t r.2.1 r.2.2 taken ∧ t.claimed = [span p n] ∧
      ∃ laid block, bald_elf_replace_tls.Rebuilt.placed laid p lld = ok block ∧ laid.initialized = n ∧ r.2.2.template = some block := by
  have core : Core land 0 [] ⟨0,[],land.plain 0,land.spare,0⟩ := ⟨.start,rfl,by simp⟩
  refine ⟨⟨core,rfl,rfl,none_,spare,valid,rfl,by rw [first]; rfl⟩,fun image objects order lives lld => ?_⟩
  refine (template_known reserves image objects order lives areas plan lld core.lays spare valid).imp fun r known is => ?_
  obtain ⟨p,n,t,lays,valid,keeps,unused,claimed,⟨x,hx,within⟩,object,free,next,block⟩ := known is
  exact ⟨p,n,t,⟨⟨lays,object,fun u hu => by
    rw [claimed] at hu; obtain rfl := List.mem_singleton.mp hu; exact .inr ⟨x,hx,within⟩⟩,next,free,none_,unused,valid,by rw [keeps.1],by
    rw [keeps.2,first]; rfl⟩,claimed,block⟩

/-- An object with what the last link recorded, its names, and which of its sections live. -/
abbrev Input := Object (σ := σ) × Old × bald_elf_replace_plan_definitions.Definitions × alloc.vec.Vec Bool × Option bald_elf_replace_eh.Selected

/-- The loop of `plan`: it lays out one object after the other and keeps each result, or stops with an error. -/
inductive Loop (par : bald_par.Par) (pinned) (image : Image (σ := σ)) (elf) (options) (released : T) : Areas → Plan (σ := σ) → bald_elf_replace_spans.Taken →
    List (Input (σ := σ)) → List Laid → Areas → Plan (σ := σ) → bald_elf_replace_spans.Taken → Prop
  | nil {areas plan taken} : Loop par pinned image elf options released areas plan taken [] [] areas plan taken
  | cons {areas plan taken areas1 plan1 taken1 areas2 plan2 taken2} {o old definitions live eh laid objects rest laids}
      (run : lay_out inst par (o,old) pinned definitions live eh areas plan taken (image,elf,options,released) = ok (.Ok laid,areas1,plan1,taken1))
      (push : alloc.vec.Vec.push plan1.objects laid = ok objects)
      (more : Loop par pinned image elf options released areas1 { plan1 with objects } taken1 rest laids areas2 plan2 taken2) :
      Loop par pinned image elf options released areas plan taken ((o,old,definitions,live,eh) :: rest) (laid :: laids) areas2 plan2 taken2

/-- **All objects.** The patch lays them out one after the other. No two of its claims share a byte (`claimed_free`), and all sections of
all objects have their places among them. -/
theorem all_known {land : Land} {R : ∀ held, Rests (σ := σ) (once inst) (had inst) held land} (same : ∀ h h', (R h).has = (R h').has)
    {arrays : Slice (Relaid σ)} {par : bald_par.Par} {pinned} {image : Image (σ := σ)} {elf options} {released : T} {areas plan taken inputs laids areas' plan' taken'}
    (loop : Loop inst par pinned image elf options released areas plan taken inputs laids areas' plan' taken') : ∀ {k l s},
    Ready inst R arrays k l s areas plan taken → (∀ j o old d live eh, inputs[j]? = some (o,old,d,live,eh) → Recorded inst R arrays image released (k + j) o old d) →
    ∃ s', Lays land s' ∧ (s'.claimed.Pairwise Apart) ∧ (∀ u ∈ s.claimed, u ∈ s'.claimed) ∧ ∀ j o old d live eh laid, inputs[j]? = some (o,old,d,live,eh) → laids[j]? = some laid →
      Placed_ arrays image s'.claimed (k + j) o old d laid := by
  induction loop with
  | nil => exact fun {k l s} ready _ => ⟨s,ready.core.lays,(claimed_free ready.core.lays).1,fun _ h => h,fun j _ _ _ _ _ _ h => by simp at h⟩
  | cons run push _ ih =>
    intro k l s ready recorded
    obtain ⟨held,l1,s1,core1,has1,unused1,valid1,arrays1,count1,more1,placed1⟩ :=
      laid_known inst _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready (recorded 0 _ _ _ _ _ rfl) _ run _ rfl
    have push := PartialLoop.pushed _ push
    obtain ⟨s2,lays,apart,more2,all_⟩ := ih (k := k + 1) (l := l1) (s := { s1 with object := s1.object + 1, free := land.plain (s1.object + 1), next := 0 })
      ⟨⟨.next core1.lays,by rw [core1.object],core1.known⟩,rfl,by rw [core1.object],fun h => same held h ▸ has1,unused1,valid1,arrays1,by
        show List.length _ = _; rw [push,List.length_append,count1]; rfl⟩
      (fun j o old d live eh h => by have := recorded (j + 1) o old d live eh h; rwa [show k + (j + 1) = k + 1 + j by omega] at this)
    refine ⟨s2,lays,apart,fun u h => more2 u (more1 u h),fun j o old d live eh laid h g => ?_⟩
    cases j with
    | zero =>
      have h := Option.some.inj h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
      obtain rfl := Option.some.inj g
      obtain ⟨site,e,a,b,c,v,known⟩ := placed1
      exact ⟨site,e,a,b,c,v,fun i lt => (known i lt).same rfl rfl rfl fun _ _ h => ⟨more2 _ h.1,h.2⟩⟩
    | succ j =>
      have := all_ j o old d live eh laid h g
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

#print axioms lay_out_runs
#print axioms laid_known
#print axioms template_known
#print axioms started
#print axioms all_known
end ObjectLaid
