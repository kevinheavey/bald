import OrdinarySections
import WritableLast

/-! `sort` on the sections of `SampleSections`, given in the reverse order and with the ranks of their names. The statement table of GNU ld's script is any
list of 94 names here. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_order
open Relr.Dynamic.Merge NameTests
set_option maxRecDepth 100000
namespace SectionSortExample
open Sample LoadStage
open OrderStage (sorted)
open bald_layout_merge_types (OutputSectionId)

inductive World : Type
instance : Foreign World where
  function0 := ok (Array.repeat 94#usize bss.name)

theorem total : SectionKeys.Total World := ⟨_,rfl⟩

/-- Pages of 4096 bytes, and RELRO. -/
def rules : bald_layout_builtin_step.plain.Rules := {pages := ⟨4096#u64,4096#u64⟩,separate := .Code,relro := true,lazy := 24#u64,bss := none,word := 8#u64,apart := false}

def ranked : List Step.Section := [{note with rank := 4#u16},{text with rank := 22#u16},{tdata with rank := 29#u16},{data with rank := 36#u16},{bss with rank := 40#u16}]
def secs : Slice OrderStage.Sorted := .from (ranked.map sorted) (by simp [ranked]; scalar_tac)
def order : Slice OutputSectionId := .from [4#u32,3#u32,2#u32,1#u32,0#u32] (by simp; scalar_tac)

/-- What holds for the five sections holds for all that the table has. -/
theorem all {P : Step.Section → Prop} (h : ∀ s ∈ ranked, P s) {i : Nat} {s : OrderStage.Sorted} (f : secs.val[i]? = some s) : ∃ t, s = sorted t ∧ P t := by
  have f : (ranked.map sorted)[i]? = some s := f
  rw [List.getElem?_map] at f
  obtain ⟨t,g,rfl⟩ := Option.map_eq_some_iff.mp f
  exact ⟨t,rfl,h t (List.mem_of_getElem? g)⟩

theorem base : ∀ s ∈ ranked, ∃ t ∈ outs.val, ∃ r : Std.U16, s = {t with rank := r} := by
  simp only [ranked,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,outs_]
  exact ⟨⟨note,by simp,_,rfl⟩,⟨text,by simp,_,rfl⟩,⟨tdata,by simp,_,rfl⟩,⟨data,by simp,_,rfl⟩,⟨bss,by simp,_,rfl⟩⟩

theorem ordinary : ∀ s ∈ ranked, RankFits.Ordinary false s := by
  have ranks : ∀ s ∈ ranked, s.rank.val = RankFits.ranking false s := by decide +kernel
  intro s m
  obtain ⟨t,mt,r,rfl⟩ := base s m
  exact ⟨plains false t mt r,ranks _ m⟩

theorem fine : ∀ s ∈ ranked, SectionKeys.Ranked (sorted s) ∧ SectionKeys.Sound (sorted s) ∧ SectionKeys.Usual (sorted s) ∧ 
    (s.flags &&& 1#u64 ≠ 0#u64 → RelroOrder.Named (sorted s)) ∧ WritableLast.Sides (sorted s) ∧ SortLevels.Ranges (sorted s) ∧ SortLevels.Fair (sorted s) := by
  obtain ⟨a,b,c,d,e⟩ := names
  have whole : ∀ t ∈ outs.val, bald_layout_default_names.plt_parts t.name = ok none :=
    each (RankFits.no_parts _ (by rw [a]; decide)) (RankFits.no_parts _ (by rw [b]; decide)) (RankFits.no_parts _ (by rw [c]; decide)) (RankFits.no_parts _ (by rw [d]; decide))
      (RankFits.no_parts _ (by rw [e]; decide))
  have tables : ∀ t ∈ outs.val, t.flags &&& 1#u64 = 0#u64 → unwind_place false t.name = ok none :=
    each (fun _ => short (by simp [note,made])) (fun _ => short (by simp [text,made])) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have parts : ∀ s ∈ ranked, bald_layout_default_names.plt_parts s.name = ok none := fun s m => by obtain ⟨t,mt,r,rfl⟩ := base s m; exact whole t mt
  have tables : ∀ s ∈ ranked, s.flags &&& 1#u64 = 0#u64 → unwind_place false s.name = ok none := fun s m => by obtain ⟨t,mt,r,rfl⟩ := base s m; exact tables t mt
  obtain ⟨T,-,tests⟩ := RelroTests.tests false
  have low : ∀ s ∈ ranked, s.flags &&& 2#u64 ≠ 0#u64 ∧ s.rank.val ≤ 46 ∧ (s.sh_type = 8#u32 → 34 ≤ s.rank.val ∧ s.flags &&& 1024#u64 = 0#u64 ∧ s.flags &&& 1#u64 ≠ 0#u64) ∧
      (s.flags &&& 1#u64 ≠ 0#u64 → s.flags &&& 4#u64 = 0#u64) := by decide +kernel
  intro s m
  have o := ordinary s m
  obtain ⟨mem,small,zero,split⟩ := low s m
  exact ⟨⟨fun no => absurd mem no,fun _ => small,fun z => (zero z.2.1).1,fun z => absurd (zero z.2.1).2.1 z.2.2⟩,⟨fun _ z => (zero z).2.2,fun _ => split⟩,fun _ => parts s m,
    (RankFits.fits (rules := rules) rfl tests s o).2,WritableLast.sides o,SortLevels.ranges o,⟨fun _ w no => absurd (tables s m w) no,fun no => absurd (parts s m) no⟩⟩

theorem here : ∀ i ∈ order.val, ∃ s ∈ ranked, secs.val[i.val]? = some (sorted s) := by
  intro i m
  have m : i ∈ [4#u32,3#u32,2#u32,1#u32,0#u32] := m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,by simp [ranked],rfl⟩

theorem ready : ∀ i ∈ order.val, ∃ s, secs.val[i.val]? = some s ∧ SectionKeys.Ranked s ∧ SectionKeys.Sound s ∧ SectionKeys.Usual s := fun i m => by
  obtain ⟨s,ms,f⟩ := here i m
  obtain ⟨a,b,c,-⟩ := fine s ms
  exact ⟨_,f,a,b,c⟩

theorem each_ {P : OrderStage.Sorted → Prop} (h : ∀ s ∈ ranked, P (sorted s)) : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → P s := fun i _ s f => by
  obtain ⟨t,rfl,g⟩ := all h f; exact g

theorem ordinary_ : ∀ (i : Nat) (s : Step.Section), secs.val[i]? = some (sorted s) → RankFits.Ordinary false s := fun i s f => by
  obtain ⟨t,same,g⟩ := all ordinary f
  obtain rfl : s = t := by cases s; cases t; simpa [sorted] using same
  exact g

/-- The sections in an order of these numbers. -/
theorem listed {out : List OutputSectionId} (perm : out.Perm order.val) :
    ∃ ss : List Step.Section, out.map (fun i => secs.val[i.val]?) = ss.map (fun s => some (sorted s)) ∧ ∀ s ∈ ss, s ∈ ranked := by
  have there : ∀ i ∈ out, ∃ s ∈ ranked, secs.val[i.val]? = some (sorted s) := fun i m => here i (perm.subset m)
  clear perm
  induction out with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨ss,h,inside⟩ := ih fun i m => there i (List.mem_cons_of_mem a m)
    obtain ⟨s,ms,f⟩ := there a List.mem_cons_self
    exact ⟨s :: ss,by rw [List.map_cons,List.map_cons,h,f],List.forall_mem_cons.mpr ⟨ms,inside⟩⟩

/-- None of them is `.got.plt`. -/
theorem one {ss : List Step.Section} (inside : ∀ s ∈ ss, s ∈ ranked) :
    ss.Pairwise fun s t => RelroOrder.place (sorted s) = 140 → RelroOrder.place (sorted t) ≠ 140 := by
  have free : ∀ s ∈ ranked, s.rank.val ≠ 35 := by decide +kernel
  refine List.pairwise_of_forall_mem_list fun s ms t _ no => ?_
  have := free s (inside s ms)
  unfold RelroOrder.place at no
  split at no
  · omega
  · exact absurd (show s.rank.val = 35 by have no : s.rank.val * 4 = 140 := no; omega) this

/-- **The sort puts the five sections in an order that addresses, permissions and RELRO can use.** -/
theorem example_sorted : open bald_layout_builtin_step in ∃ out, sort (σ := World) false secs order none 62#u16 = ok out ∧ out.val.Perm order.val ∧ RankFits.Placed secs out.val ∧
    (out.val.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → SectionKeys.memory s → SectionKeys.memory t →
      SortLevels.level s ≤ SortLevels.level t ∧ (SortLevels.level s = SortLevels.level t → SortLevels.Tail s → SortLevels.Tail t)) ∧
    (out.val.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → SectionKeys.memory s → SectionKeys.memory t →
      s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64) ∧
    ∃ ss : List Step.Section, out.val.map (fun i => secs.val[i.val]?) = ss.map (fun s => some (sorted s)) ∧ Usual ss ∧
      ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → loaded t → LoadPlace.overlay s = false → s.flags &&& 1#u64 ≠ 0#u64 →
        relro.in_relro_for t false false = ok true → relro.in_relro_for s false false = ok true := by
  have named := each_ (P := fun s => s.flags &&& 1#u64 ≠ 0#u64 → RelroOrder.Named s) fun s m => (fine s m).2.2.2.1
  obtain ⟨T,-,tests⟩ := RelroTests.tests false
  obtain ⟨out,run,perm,final⟩ := SectionOrder.sort_exact (σ := World) false secs order (fun i m => by obtain ⟨s,f,a,b,-⟩ := ready i m; exact ⟨s,f,a,b⟩)
    fun _ => ⟨total,fun i m s f => by obtain ⟨s',f',-,-,c⟩ := ready i m; obtain rfl := Option.some.inj (f.symm.trans f'); exact c⟩
  have pairs := RankFits.placed total (rules := rules) rfl tests secs order out ready ordinary_ run
  obtain ⟨ss,row,inside⟩ := listed perm
  have aligns : ∀ s ∈ ranked, Relr.Dynamic.Place.valid s.align.val := by decide +kernel
  have usual := OrderStage.usual row (fun i m => by obtain ⟨s,f,a,b,-⟩ := ready i (perm.subset m); exact ⟨s,f,a,b⟩) final fun s m => aligns s (inside s m)
  have guarded := RankFits.protected_first (rules := rules) rfl tests secs out.val ordinary_ pairs row (one inside)
  refine ⟨out,run,perm,pairs,SortLevels.by_level total secs order out ready named (each_ fun s m => (fine s m).2.2.2.2) run,
    WritableLast.written_last total secs order out ready named (each_ fun s m => (fine s m).2.2.2.2.1) run,ss,row,usual,fun i j s t lt f g live own w keeps => ?_⟩
  have : (T t).relro = true := by simpa using (tests t).1.symm.trans keeps
  rw [(tests s).1]
  exact congrArg ok (by simpa [rules] using guarded i j s t lt f g live own w (.inl (by simp [rules,this])))

/-- RELRO as LLD's order asks for it: thread-local data. -/
def asks : core.ops.function.Fn Unit OrderStage.Sorted Bool where
  FnMutInst := ⟨⟨fun _ s => ok (s.flags.val.testBit 10)⟩,fun _ s => ok (s.flags.val.testBit 10,())⟩
  call _ s := ok (s.flags.val.testBit 10)

/-- **LLD's order.** -/
theorem example_lld (headerless separate : Bool) : ∃ out, (do
    let order ← sort_lld (σ := World) asks secs order 62#u16 headerless ()
    let order ← sort_execute_only secs order
    if separate then ok order else sort_read_only_first secs order) = ok out ∧ out.val.Perm order.val ∧ SectionOrder.Final secs out.val := by
  refine SectionOrder.lld_order asks secs order headerless separate () (fun _ _ => ⟨_,rfl⟩) (fun i m => ?_) (by decide)
  obtain ⟨s,f,a,b,-⟩ := ready i m
  exact ⟨s,f,a,b⟩

#print axioms example_sorted
#print axioms example_lld
end SectionSortExample
