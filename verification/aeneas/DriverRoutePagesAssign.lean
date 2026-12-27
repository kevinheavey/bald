import DriverRoutePagesLayout
import DriverAddressPassRoute

/-! Recover the actual segment vector of a successful assignment using
the shipped interpretations of the layout and pruning calls. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverRoutePages
open LoadStage DefaultCalls bald_layout_default_addresses DriverAddressPass

variable {ss : List Step.Section} {xs ys : Slice Step.Section} {order : Slice LoadBody.Id}
    {v : alloc.vec.Vec Seg.Segment} {o : Options} {a : Addresses}

theorem assigned (R : DefaultStage.Ready xs order ss o policy) (d : ∀ s ∈ ss, Direct s)
    (l : Groups ss v) (positive : 0 < o.headers.val)
    (run : assign (σ := Unit) (over given xs) order (vec back v) o = ok (.Ok a,over given ys)) :
    a.segments.val.length = v.val.length + o.apart.toNat ∧
      ∀ g ∈ a.segments.val, Filed (mapped g) := by
  unfold assign at run
  simp only [lift,bind_ok] at run
  have sumSpec := U64.checked_add_bv_spec o.base o.headers
  cases sum : U64.checked_add o.base o.headers with
  | none => rw [sum] at run; simp at run
  | some address =>
    rw [sum] at run sumSpec
    obtain ⟨_,av,_⟩ := sumSpec
    simp only at run
    obtain ⟨bss,_,run⟩ := DefaultStage.bound run
    have fit : LoadPlace.Fit (DefaultStage.ruled o bss) := ⟨R.pages.1,R.pages.2.1,R.pages.2.2⟩
    obtain ⟨res,outs,gs,base,c,lay,spec⟩ := pages R.row d R.some_ l R.room fit positive
      (base := o.base) (c := ⟨address,o.headers,none,0#u64⟩) (by simp only; omega) rfl
      (input := vec (fun g => opened (mapped g)) (vec back v))
      (by rw [DefaultStage.vec_val,DefaultStage.vec_val,List.map_map]; rfl) o.now
    obtain ⟨p,call,run⟩ := DefaultStage.bound run
    have eq : ok (result res,over given outs,vec (fun g => back (closed g)) gs,base,uncursor c) = ok p := by
      rw [← call]
      change _ = (do
        let (r,xs',gs',b,c') ← bald_layout_builtin_step.plain.layout_with_headers (over taken (over given xs))
          order (vec (fun g => opened (mapped g)) (vec back v)) o.base
          ⟨address,o.headers,none,0#u64⟩ (DefaultStage.ruled o bss) o.now
        ok (result r,over given xs',vec (fun g => back (closed g)) gs',b,uncursor c'))
      rw [DefaultStage.taken_given]
      exact (Straight.pass lay (fun t => ok (result t.1,over given t.2.1,
        vec (fun g => back (closed g)) t.2.2.1,t.2.2.2.1,uncursor t.2.2.2.2))).symm
    obtain rfl := DefaultStage.inj eq
    cases res with
    | Err e => simp [result] at run
    | Ok u =>
      simp only [uncurry_apply_pair,result] at run
      obtain ⟨⟨_,_⟩,pruned,run⟩ := DefaultStage.bound run
      obtain ⟨⟨w,file⟩,filtered,same⟩ := DefaultStage.bound (show
        (bald_layout_segments.omit_empty_loads (vec mapped (vec (fun g => back (closed g)) gs))
          (over (fun s => grouped (taken s)) (over given outs)) order c.offset o.headers >>=
          fun p => ok (vec back p.1,p.2)) = _ from pruned)
      simp only [Result.ok.injEq,Prod.mk.injEq] at same
      obtain ⟨rfl,rfl⟩ := same
      rw [DefaultStage.over_comp] at filtered
      obtain ⟨len,each⟩ := spec rfl _ w file
        (by rw [DefaultStage.vec_val,DefaultStage.vec_val,List.map_map]; rfl) filtered
      simp only [uncurry_apply_pair] at run
      obtain ⟨range,_,run⟩ := DefaultStage.bound run
      cases range with
      | none => simp at run
      | some range =>
        obtain ⟨_,_⟩ := range
        simp only [uncurry_apply_pair] at run
        obtain ⟨_,_,run⟩ := DefaultStage.bound run
        simp only [bald_address_domains.FileOffset.get,bind_ok] at run
        obtain ⟨⟨r,_,_⟩,_,run⟩ := DefaultStage.bound run
        cases r with
        | Err e => simp at run
        | Ok u =>
          simp only [uncurry_apply_pair,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
          rw [← run.1]
          change (vec back w).val.length = _ ∧ ∀ g ∈ (vec back w).val, _
          rw [DefaultStage.vec_val,List.length_map]
          exact ⟨len,List.forall_mem_map.mpr each⟩

/-- Facts about the raw segment fields used by the header writer. -/
def Safe (g : Out.Segment) : Prop :=
  g.paddr = g.vaddr ∧ g.vaddr.val + g.memsz.val < 2 ^ 47 ∧
  g.filesz.val ≤ g.memsz.val ∧ g.offset.val < 2 ^ 47 ∧ ∃ k < 47, g.align.val = 0 ∨ g.align.val = 2 ^ k

/-- In a small fixed-address executable the file ends before the image
base. Congruence then rules out a huge segment alignment. -/
theorem safe {b : BaldStage.Addresses} {low top extra : Nat}
    (site : LayoutStage.Sited (xs.val.map staged) b) (alone : LayoutStage.Alone b)
    (held : LayoutStage.Held low top extra b) (gap : b.finish < low)
    (g : Out.Segment) (m : g ∈ b.segments) (file : 0 < g.filesz.val)
    (align : g.align.val = 0 ∨ valid g.align.val) : Safe g := by
  have mem : b.program g ∈ b.loads := List.mem_map_of_mem m
  have sound := site.segments _ mem
  have lo : low ≤ g.vaddr.val := (held.loads _ mem).1
  have hi : g.vaddr.val + g.memsz.val < 2 ^ 47 := sound.low
  have start : b.start g = g.offset.val := kept_start (Nat.ne_of_gt file)
  have end_ : b.start g + g.filesz.val ≤ b.finish := alone.extent _ mem (Nat.ne_of_gt file)
  rw [start] at end_
  refine ⟨UScalar.eq_of_val_eq sound.physical,hi,sound.room,by omega,?_⟩
  rcases align with zero|power
  · exact ⟨0,by decide,.inl zero⟩
  obtain ⟨k,e⟩ := two power
  refine ⟨k,?_,.inr e⟩
  by_contra! huge
  have big : 2^47 ≤ g.align.val := by rw [e]; exact Nat.pow_le_pow_right (by decide) huge
  have wide : g.align.val ≤ b.step g := by
    unfold BaldStage.Addresses.step
    split_ifs <;> omega
  have congr : b.start g % max 1 (b.step g) = g.vaddr.val % max 1 (b.step g) := sound.align
  rw [start,Nat.mod_eq_of_lt (show g.offset.val < max 1 (b.step g) by omega),
    Nat.mod_eq_of_lt (show g.vaddr.val < max 1 (b.step g) by omega)] at congr
  omega

/-- Replay the layout proof on the same vector to get the actual page
separation and the writer's bounds. The file may have a further trailer. -/
theorem placed (R : DefaultStage.Ready xs order ss o policy) (d : ∀ s ∈ ss, Direct s)
    (l : Groups ss v) (positive : 0 < o.headers.val)
    (group : bald_layout_segments.default_segments (over grouped xs) order policy = ok v)
    (run : assign (σ := Unit) (over given xs) order (vec back v) o = ok (.Ok a,over given ys))
    (page : UScalar.val (ty := .U64) o.pages.load = 4096)
    (low : a.memory.val < 2^47) (gap : a.file.val + 4096 ≤ o.base.val)
    (seed : BaldStage.Addresses) (file : a.file.val ≤ seed.finish) (headers : seed.headers = o.headers.val) :
    a.segments.val.length = v.val.length + o.apart.toNat ∧
    ys.val.map (·.flags) = xs.val.map (·.flags) ∧ LayoutStage.Alone (addresses seed ys a) ∧
    ∀ g ∈ (addresses seed ys a).segments, Safe g := by
  obtain ⟨len,each⟩ := assigned R d l positive run
  obtain ⟨T,_,tests⟩ := RelroTests.tests o.now
  obtain ⟨_,out,finish,_,_,eq,_,_,_,files,more⟩ :=
    DefaultStage.assigned R T tests group (DefaultStage.vec_val back v) run low
  have same := congrArg (over taken) eq
  rw [DefaultStage.taken_given,DefaultStage.taken_given] at same
  subst out
  let b := addresses {seed with finish := finish.val} ys a
  have paged : Paged b (UScalar.val (ty := .U64) o.pages.load) := by
    rw [page]
    exact ⟨Nat.dvd_refl _,Nat.dvd_refl _,by change valid 4096 = true; decide⟩
  obtain ⟨site,_,_,alone,_,_,_,_,_,base,_,near,held⟩ := more b rfl rfl rfl paged (Nat.le_of_eq headers)
  have lt : b.finish < base := by
    rw [page] at near
    change finish.val < base
    have := files.grows
    omega
  refine ⟨len,placedFlags rfl site rfl,?_,?_⟩
  · exact ⟨alone.pages,fun h m nz => le_trans (alone.extent h m nz) (le_trans files.grows file),
      alone.front,alone.level,alone.wide⟩
  · intro g m
    change g ∈ a.segments.val.map (fun x => final (mapped x)) at m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact safe site alone held lt _ (List.mem_map_of_mem mx) (each x mx).1 (each x mx).2

#print axioms placed
#print axioms assigned
#print axioms safe
end DriverRoutePages
