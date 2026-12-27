import DriverPcWritableInputs
import DriverPcWritableRoute
import DriverPcWritableOrder

/-! The fixed-address pair, starting at the output of merging. The
storage order is arbitrary. The ordering and address calls are proved,
not required of the caller. -/
open Aeneas Aeneas.Std Result
namespace DriverPcWritable
open LoadStage DriverAddressPass DriverAddressPass.Route
open LinkReference.Equivalence.DriverPositiveExample SystemLink.Meaning
open bald_layout_assign_addresses (AddressInputs)
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def host (s : Step.Section) (size : Nat) : Step.Section :=
  {s with size := ⟨BitVec.ofNat 64 size⟩, align := 1#u64}

def hosts (p : Selection) :=
  [host LayoutExample.text (total p ".text" 1 6),host LayoutExample.data (total p ".data" 1 3),
   host LayoutExample.bss (total p ".bss" 8 3)]

def code := host LayoutExample.text 9
def datum := host LayoutExample.data 2
def tail := host LayoutExample.bss 0
def raw : Slice Step.Section := .from [code,datum,tail] (by scalar_tac)

theorem concrete : hosts PC.program = [code,datum,tail] := by
  rw [hosts,sizes.1,sizes.2.1,sizes.2.2]; rfl

theorem exampleHosts : raw.val.Perm (hosts PC.program) := by
  rw [concrete,raw,Slice.from_val]

theorem writable : Row datum ∧ ¬ DriverRoutePages.Direct datum :=
  ⟨⟨.inr rfl,.inl rfl,by decide⟩,fun d => absurd d.flags (by decide)⟩

private theorem each {xs : Slice Step.Section} (h : xs.val.Perm [code,datum,tail])
    {P : Step.Section → Prop} (a : P code) (b : P datum) (c : P tail) : ∀ s ∈ xs.val, P s := by
  intro s m
  have k := h.subset m
  simp at k
  rcases k with rfl|rfl|rfl <;> assumption

theorem inputs {xs : Slice Step.Section} (h : xs.val.Perm [code,datum,tail]) : DefaultOrder.Inputs false xs := by
  refine ⟨by rw [h.length_eq]; scalar_tac,each h ?_ ?_ ?_,each h ?_ ?_ ?_,each h ?_ ?_ ?_,
    each h ?_ ?_ ?_,each h ?_ ?_ ?_,each h ?_ ?_ ?_,each h ?_ ?_ ?_⟩
  all_goals first
    | decide
    | exact fun _ h => absurd h (by decide)
    | exact ⟨fun _ => by decide,fun _ => by decide⟩
    | exact fun _ _ h => absurd (LayoutExample.short (by simp [code,host,LayoutExample.text,LayoutExample.made])) h
    | exact fun r _ => LayoutExample.plain rfl rfl false (by decide) (fun k => by
        by_cases e : k = 34
        · subst k; decide
        · simp only [RelroNames.kept,show (k == 34) = false from beq_eq_false_iff_ne.mpr e]
          decide) (by decide) r

def control : bald_layout_assign_addresses.bald_layout_control.LayoutControl :=
  { xosegment := false, gnu_rosegment := false, lrodata_after_bss := false, linker_version := false
    nmagic_relro := false, no_toc_sort := false, no_multi_toc := false, section_order := Route.nil
    section_align := Route.nil, physical_image_base := none, filler := none, keep_text_section_prefix := false
    separate_code := none, max_page_size := none, rodata_segment := none, ldata_segment := none
    short_segment_starts := Array.make 3#usize [none,none,none], ld_lld := false, dot_addresses := false }

def site (order : Slice LoadBody.Id) : AddressInputs (σ := Unit) :=
  { diagnostics := (), rosegment := true, execute_only := false, script := none, early_defined := none
    section_start := empty, control, magic := .Normal, now := false, resolution := (), order
    script_dots := empty, script_plans := empty, script_objsyms := ⟨[]⟩, base := 4194304#u64
    page := 4096#u64, common_page := 4096#u64, headers_size := 288#u64, headerless := false
    arch := .X86_64, separate := .Loadable, headers_apart := true, ld_relro := false, relro_enabled := true
    join_loads := true }

theorem site_ok (order) : SiteFields (site order) PC.program := by
  obtain ⟨_,_,_,page,now,relro,_⟩ := request
  refine ⟨⟨rfl,by simp [site,empty],rfl,rfl,rfl,rfl,rfl,rfl,rfl,page.symm,rfl,now.symm,
    ⟨false,rfl⟩,?_⟩,page,rfl,rfl,rfl,rfl,rfl⟩
  rw [relro]; rfl

def ordered := [ranked false code,ranked false datum,ranked false tail]

theorem batch {xs : Slice Step.Section} {order : Slice LoadBody.Id}
    (row : LoadBody.Ordered xs order ordered)
    (whole : ∀ k s, xs.val[k]? = some s → k ∈ order.val.map LoadBody.number) :
    Batch xs order ordered PC.program.options.now := by
  rw [request.2.2.2.2.1]
  refine ⟨row,whole,by simp [ordered],by decide,?_,?_,?_,?_,?_⟩
  all_goals
    intro s m
    simp only [ordered,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
  all_goals first
    | exact ⟨by decide,by decide,by decide⟩
    | decide
    | exact fun h => absurd h.1 (by decide)
    | exact fun h => h.2 rfl
    | exact ⟨(LayoutExample.asked rfl false).trans (congrArg ok (by decide)),LayoutExample.no_header rfl rfl⟩

/-- A real callee chain, with the handoff from merge explicit. Here
the final order retains all hosts. pc_address_pass also works for any
subsequent empty-section filter. -/
theorem pc_pair {before : Slice Step.Section} (merge : before.val.Perm (hosts PC.program)) :
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a scan last,
      bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks (over OrderCalls.given before)
        (LayoutExample.link false) 62#u16 false () = ok (ids,over OrderCalls.given xs) ∧
      Pass PC.program (site ids.slice) xs ys ordered ids.slice v n o a scan last := by
  rw [concrete] at merge
  obtain ⟨ids,xs,run,row,whole⟩ := arrange (inputs merge) merge rfl rfl rfl rfl (by decide) (by decide)
  refine ⟨ids,xs,?_⟩
  obtain ⟨ys,v,n,o,a,scan,last,pass⟩ := pc_address_pass (site_ok ids.slice)
    (x := ranked false code) (y := ranked false datum) (z := ranked false tail)
    (batch row whole) rfl rfl rfl (by decide) (by decide) ids.slice ⟨fun _ => true,by simp [site]⟩
  exact ⟨ys,v,n,o,a,scan,last,run,pass⟩

/-- The assigned vector and the ordered sections it covers, on the
original program. A caller can also use pass.route and pass.headers
with the same witnesses. -/
theorem pc_coverage (seed : BaldStage.Addresses) {before : Slice Step.Section}
    (merge : before.val.Perm (hosts PC.program)) :
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a scan last,
      bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks (over OrderCalls.given before)
        (LayoutExample.link false) 62#u16 false () = ok (ids,over OrderCalls.given xs) ∧
      Pass PC.program (site ids.slice) xs ys ordered ids.slice v n o a scan last ∧
      n.val = 2 ∧ n.val ≤ ids.slice.val.length ∧ o.relro = true ∧ a.relro.size = 0#u64 ∧
      ∃ finish ≤ a.file.val, ∃ ts start, let data := placedAt seed o ys a finish
        LayoutStage.Sited (xs.val.map staged) data ∧ LayoutStage.Alone data ∧
        DefaultStage.Covers ids.slice ts data ∧ Laid (ordered.map staged) (ts.map staged) data start ∧
        ∀ g ∈ data.segments, DriverRoutePages.Safe g := by
  obtain ⟨ids,xs,ys,v,n,o,a,scan,last,run,pass⟩ := pc_pair merge
  exact ⟨ids,xs,ys,v,n,o,a,scan,last,run,pass,pass.count,pass.bound,
    pass.asked.trans request.2.2.2.2.2.1,pass.placed.empty,
    pass.placed.coverage pass.batch pass.image pass.group seed⟩

#print axioms pc_coverage
#print axioms concrete
#print axioms exampleHosts
#print axioms writable
#print axioms inputs
#print axioms site_ok
#print axioms batch
#print axioms pc_pair
end DriverPcWritable
