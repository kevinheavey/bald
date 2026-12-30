import ScanAsks
import GroupShadow

/-! Named files behind an archive that has the same name. Bald leaves a reference of a loaded member out if GNU ld reads such a file before
it comes to the archive again: `DsoShadows::hides` takes the entry away (`Hid`), or `group_shadow` answers yes. Here both are as in the replay. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open LinkResolve (Object Demand Served Offers Lazy Provides Shelf Place Due Then Early Met Answers demands)
open LinkResolve.Shadows (readFirst groupShadow)
namespace ScanLate
open DrainRun ScanAsks GroupShadow
open SeedNeeds (Table)
open ProviderPick (label)
open ScanVisits (ScanOrder Visit Placed To due)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg told : List Object} {used : Object → Prop}

/-- The command around the scan: its named files `reg`, for names without a tentative definition. A name that a file from before the command asks for
is defined early, or no archive has it. -/
structure Line (a : Archives) (start : List Object) (us : List (List Shelf)) (reg xs : List Object) (place : Object → Place) : Prop where
  distinct : (us.flatten.flatMap Shelf.rows).Nodup ∧ ∀ o ∈ start, o ∉ us.flatten.flatMap Shelf.rows
  named : ∀ o, o ∈ reg ↔ o ∈ start ∨ ∃ u ∈ us, ∃ b ∈ u, b.required = true ∧ o ∈ b.rows
  placed : ∀ (k : Nat) u (j : Nat) (b : Shelf) (r : Nat) o, us[k]? = some u → u[j]? = some b → b.rows[r]? = some o → place o = ⟨k,j,r⟩
  files : ∀ o ∈ reg ++ xs, o ∉ start → ∃ i : Std.Usize, a.file i.val = some o
  plain : ∀ o, o ∈ reg ∨ Lazy us o ∨ o ∈ xs → ∀ d ∈ demands .gnu [o], d.upgrade = false
  quiet : ∀ p ∈ start, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Early (wide a start reg us place) d → ∀ y, Lazy us y → ¬Offers .gnu d y

/-- The drain in the order of the queue asks more: each name that a named file has must have a definition before all archives with it. -/
theorem _root_.DrainRun.Command.line {xs : List Object} (c : Command a start us reg xs place) : Line a start us reg xs place :=
  ⟨c.distinct,c.named,c.placed,c.files,c.plain,fun p mp d ask hard late => c.quiet p mp d ask hard fun served =>
    late (c.early p (List.mem_append_left _ ((c.named p).mpr (.inl mp))) d ask hard served)⟩

/-- A named file and an archive have two places in a group. -/
theorem Line.differ {xs : List Object} (c : Line a start us reg xs place) {p y : Object} (mp : p ∈ reg) (out : p ∉ start) (z : Lazy us y)
    (same : (place p).unit = (place y).unit) : (place p).shelf ≠ (place y).shelf := by
  have at_ {o : Object} {P : Shelf → Prop} (h : ∃ u ∈ us, ∃ b ∈ u, P b ∧ o ∈ b.rows) : ∃ u b, P b ∧ us[(place o).unit]? = some u ∧ u[(place o).shelf]? = some b := by
    obtain ⟨u,mu,b,mb,yes,mo⟩ := h
    obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp mu
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mb
    obtain ⟨r,hr,er⟩ := List.mem_iff_getElem.mp mo
    have h1 := List.getElem?_eq_some_iff.mpr ⟨hk,ek⟩
    have h2 := List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩
    rw [c.placed k u j b r o h1 h2 (List.getElem?_eq_some_iff.mpr ⟨hr,er⟩)]
    exact ⟨u,b,yes,h1,h2⟩
  intro e
  obtain ⟨u,b,kind,h1,h2⟩ := at_ (P := fun b => b.required = true) (((c.named p).mp mp).resolve_left out)
  obtain ⟨v,d,kind',h3,h4⟩ := at_ (P := fun b => b.required = false) z
  rw [same,h3] at h1; cases h1
  rw [e,h4] at h2; cases h2
  rw [kind] at kind'; cases kind'

theorem Line.outside {xs : List Object} (c : Line a start us reg xs place) {p y : Object} (mp : p ∈ reg) (out : p ∉ start) (z : Lazy us y) :
    ¬((place y).unit = (place p).unit ∧ (place y).shelf = (place p).shelf) := fun ⟨u,v⟩ => c.differ mp out z u.symm v.symm

/-- So the replay can go by it. -/
theorem Line.ordered {xs : List Object} (c : Line a start us reg xs place) (s : Seated a us place) (base : Built a a.base) (own : ∀ y ∈ xs, Lazy us y) :
    (wide a start reg us place).Ordered xs := by
  have picks {p} (mp : p ∈ reg ++ xs) {d} (ask : d ∈ demands .gnu [p]) (hard : d.ref.weak = false) (late : ¬Early (wide a start reg us place) d) {y} (z : Lazy us y)
      (offer : Offers .gnu d y) : p ∉ start ∧ Lazy us (chosen a p d) ∧ Offers .gnu d (chosen a p d) ∧
        (y = chosen a p d ∨ LinkResolve.Ahead (some (place p)) (place (chosen a p d)) (place y)) ∧ (¬Shared a d.ref.key → y = chosen a p d) := by
    have out : p ∉ start := fun st => c.quiet p st d ask hard late y z offer
    have plain := c.plain p ((List.mem_append.mp mp).imp id .inr) d ask
    obtain ⟨i,hi⟩ := c.files p mp out
    obtain ⟨j,hj⟩ := (s.members y).mp z
    obtain ⟨x,row,hit⟩ := offer.answers
    cases e : a.entry d.ref.key with
    | none => exact (base.missing _ e j ⟨y,hj,x,row,hit.1⟩).elim
    | some n =>
      obtain ⟨m,o,r,g,run,ho,hr,chose,_,⟨g',hg',w,rw_,key⟩,_⟩ := base.leads s e hi
      cases Option.some.inj (hr.symm.trans hg')
      have outside (none_ : a.member i.val = none) (j y) (hj : a.member j = some y) : ¬((place y).unit = (place p).unit ∧ (place y).shelf = (place p).shelf) := by
        have notLazy : ¬Lazy us p := fun z => by
          obtain ⟨i',h⟩ := (s.members p).mp z
          cases s.same (base.sub _ _ h) hi
          rw [h] at none_; cases none_
        rcases List.mem_append.mp mp with mr | mx
        · exact c.outside mr out ((s.members y).mpr ⟨j,hj⟩)
        · exact (notLazy (own p mx)).elim
      have ahead := base.ahead s e hi outside hj ⟨x,row,hit.1⟩
      refine ⟨out,(s.members _).mpr ⟨r,by rw [chose]; exact hr⟩,?_,ahead,fun one => ?_⟩
      · rw [chose]; exact ⟨.inl (by decide),w,rw_,⟨key,.inl plain⟩,.inl plain⟩
      · rw [chose]
        have no (h) := one ⟨n,e,h⟩
        have flag : n.dup = ok false := by
          obtain ⟨b,hb⟩ := dup_total n
          cases b with
          | false => exact hb
          | true => exact (no (.inr hb)).elim
        cases base.single e (by cases h : ProviderPick.several n with | false => rfl | true => exact (no (.inl h)).elim) flag ⟨y,hj,x,row,hit.1⟩ ⟨g,hr,w,rw_,key⟩
        exact Option.some.inj (hj.symm.trans hr)
  refine ⟨c.distinct,c.named,c.placed,?_,?_⟩
  · intro p mp d ask hard late y z offer
    obtain ⟨out,pz,po,which,_⟩ := picks mp ask hard late z offer
    exact ⟨pz,po,which.imp id fun h => .inr ⟨out,h⟩⟩
  · intro p mp d ask hard late _ one y z offer
    exact (picks mp ask hard late z offer).2.2.2.2 one

/-- A named file has the name, and the scan reads it before it comes from member `o` to the provider. -/
def Hid (a : Archives) (start reg : List Object) (place : Object → Place) (o : Object) (d : Demand) : Prop :=
  ∃ g ∈ reg, g ∉ start ∧ (∃ x ∈ g.defs, Answers d x) ∧ readFirst (place g) (place o) (place (chosen a o d))

/-- What `note_group_shadow` has written down before the scan. It only matters for the names that the loaded members (`used`) ask for. For a name that no named file has before all archives, it is the first file that
has the name, if archives stand in a group with it. If the first one stands in no such group, nothing is written down, also if a later one does. -/
structure Shades (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (G : Shaded) (used : Object → Prop) : Prop where
  sound : ∀ k e l i, a.entry k = some e → definer G (label e) l = some i → i.val ≠ Usize.max → ∃ g, a.file i.val = some g ∧ g ∈ reg ∧ g ∉ start ∧ Provides k g
  first : ∀ o d e g, used o → d ∈ DrainRun.hard o → a.entry d.ref.key = some e → d.upgrade = false → ¬Early (wide a start reg us place) d → g ∈ reg → g ∉ start → Provides d.ref.key g →
    ∃ g0 ∈ reg, g0 ∉ start ∧ Provides d.ref.key g0 ∧ (g0 = g ∨ (place g0).Lt (place g)) ∧
      ∀ p, Lazy us p → (place p).unit = (place g0).unit → ∃ i, definer G (label e) false = some i ∧ i.val ≠ Usize.max ∧ a.file i.val = some g0

/-- Where the inputs are, as the replay sees them. -/
structure Lies (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (pl : Nat → Place) : Prop where
  placed : Placed a.base.order (wide a start reg us place).size pl
  file : ∀ i o, a.file i = some o → pl i = place o
  within : ∀ i o, a.file i = some o → i < a.base.order.rank.val.length
  gnu : a.base.order.lld = false
  found : ∀ o ∈ reg, o ∉ start → ∃ i, a.file i = some o
  differ : ∀ p ∈ reg, p ∉ start → ∀ y, Lazy us y → (place p).unit = (place y).unit → (place p).shelf ≠ (place y).shelf

theorem provides {d : Demand} (plain : d.upgrade = false) {o : Object} : (∃ x ∈ o.defs, Answers d x) ↔ Provides d.ref.key o :=
  ⟨fun ⟨x,m,h⟩ => ⟨x,m,h.1⟩,fun ⟨x,m,h⟩ => ⟨x,m,h,.inl plain⟩⟩

theorem offers_ {d : Demand} (plain : d.upgrade = false) {o : Object} : Offers .gnu d o ↔ Provides d.ref.key o :=
  ⟨fun h => let ⟨x,m,a⟩ := h.answers; ⟨x,m,a.1⟩,fun ⟨x,m,k⟩ => ⟨.inl (by decide),x,m,⟨k,.inl plain⟩,.inl plain⟩⟩

/-- The provider that Bald chooses is a member that has the name. -/
theorem chosen_lazy (seated : Seated a us place) (base : Built a a.base) {p : Object} {i : Std.Usize} (file : a.file i.val = some p) {d : Demand} (some_ : ∃ y, Lazy us y ∧ Offers .gnu d y) :
    Lazy us (chosen a p d) ∧ Provides d.ref.key (chosen a p d) := by
  obtain ⟨y,z,offer⟩ := some_
  obtain ⟨n,hn⟩ := (seated.members y).mp z
  obtain ⟨x,row,hit⟩ := offer.answers
  cases e : a.entry d.ref.key with
  | none => exact (base.missing _ e n ⟨y,hn,x,row,hit.1⟩).elim
  | some e' =>
    obtain ⟨m,o,r,g,run,ho,hr,chose,_,⟨g',hg',w,rw_,key⟩,_⟩ := base.leads seated e file
    cases Option.some.inj (hr.symm.trans hg')
    exact ⟨(seated.members _).mpr ⟨r,by rw [chose]; exact hr⟩,by rw [chose]; exact ⟨w,rw_,key⟩⟩

/-- A definition before all archives is read before each of them. -/
theorem early_hid (named : Named a start reg us place told) {o : Object} {d : Demand} (plain : d.upgrade = false) (some_ : Lazy us (chosen a o d) ∧ Offers .gnu d (chosen a o d))
    (early : Early (wide a start reg us place) d) : Served told d ∨ Hid a start reg place o d := by
  obtain ⟨g,mg,has,which⟩ := early
  by_cases out : g ∈ start
  · exact .inl (named.start_ g out d plain has)
  refine .inr ⟨g,mg,out,has,?_⟩
  have before : (place g).Lt (place (chosen a o d)) := which.resolve_left out _ some_.1 some_.2
  unfold readFirst LinkResolve.Sooner Place.group
  unfold Place.Lt at *
  dsimp only
  split <;> split <;> split <;> split <;> omega

section
variable {pl : Nat → Place} {t : Table} {c : Chosen (σ := σ)} {j : Std.Usize} {o : Object} {d : Demand} {sweep : Nat}

/-- The yes of `group_shadow`, or its no, in places. The two lanes agree if the member hides the reference. -/
theorem asked (lies : Lies a start reg us place pl) (seated : Seated a us place) (sub : ∀ i o, a.member i = some o → a.file i = some o) (shades : Shades a start reg us place c.group_shadows used)
    (scan : ∃ vs, c.order = .Scan vs) (order_ : t.order = a.base.order) (here : a.member j.val = some o) (to_ : To a.base.order c.visit j.val)
    {metadata resolved} (lanes : AppendRows.Local a metadata resolved d → ∀ e, a.entry d.ref.key = some e → definer c.group_shadows (label e) true = definer c.group_shadows (label e) false)
    {b : Bool} (told_ : AppendRows.Told a t c j metadata resolved b d) :
    ∃ e, a.entry d.ref.key = some e ∧ (b = true ↔ ∃ i g, definer c.group_shadows (label e) false = some i ∧ i.val ≠ Usize.max ∧ a.file i.val = some g ∧ g ∈ reg ∧ g ∉ start ∧ Provides d.ref.key g ∧
      groupShadow (place g) (place o) ⟨(place o).unit,c.visit.pass.val * (wide a start reg us place).size (place o).unit + (place o).shelf,0,0⟩) := by
  obtain ⟨e,found,F,inst,h,lane,run⟩ := told_
  rw [order_] at run
  have fo := sub _ _ here
  have lazy_ : Lazy us o := (seated.members o).mpr ⟨_,here⟩
  have sides l g (hd : definer c.group_shadows (label e) l = some g) (real : g.val ≠ Usize.max) := shades.sound _ e l g found hd real
  refine ⟨e,found,?_⟩
  rcases shadow_exact lies.placed lies.gnu scan (lies.within _ _ fo) to_ (fun l g hd real => by
      obtain ⟨x,hx,rx,ox,_⟩ := sides l g hd real
      refine ⟨lies.within _ _ hx,fun same => ?_,?_⟩
      · subst same
        cases Option.some.inj (hx.symm.trans fo)
        exact lies.differ _ rx ox _ lazy_ rfl rfl
      · rw [lies.file _ _ hx,lies.file _ _ fo]
        exact seated.index _ _ _ _ fo hx) run with ⟨none_,rfl⟩ | ⟨l,hl,answer⟩
  · refine ⟨fun h => (by cases h),fun ⟨i,_,hd,_⟩ => ?_⟩
    simp [definer,none_] at hd
  · have lane_ : definer c.group_shadows (label e) l = definer c.group_shadows (label e) false := by
      rcases lane with no | loc
      · cases AppendRows.ok_inj (hl.symm.trans no); rfl
      · cases l with
        | false => rfl
        | true => exact lanes loc e found
    rw [answer,lane_]
    constructor
    · rintro ⟨i,hd,real,sh⟩
      obtain ⟨g,hg,rg,og,pg⟩ := sides false i hd real
      rw [lies.file _ _ hg,lies.file _ _ fo] at sh
      exact ⟨i,g,hd,real,hg,rg,og,pg,sh⟩
    · rintro ⟨i,g,hd,real,hg,_,_,_,sh⟩
      refine ⟨i,hd,real,?_⟩
      rw [lies.file _ _ hg,lies.file _ _ fo]
      exact sh

/-- A reference that Bald keeps. No named file defines it before its turn. -/
theorem kept_unread (lies : Lies a start reg us place pl) (seated : Seated a us place) {live : List Object} {flags : Slice Bool}
    (at_ : At a t (tab told reg live) flags) (shades : Shades a start reg us place c.group_shadows used)
    (scan : ∃ vs, c.order = .Scan vs) (here : a.member j.val = some o) (use : used o) (ask : d ∈ DrainRun.hard o) (to_ : To a.base.order c.visit j.val)
    {metadata resolved} (lanes : AppendRows.Local a metadata resolved d → ∀ e, a.entry d.ref.key = some e → definer c.group_shadows (label e) true = definer c.group_shadows (label e) false)
    (plain : d.upgrade = false) (some_ : ∃ y, Lazy us y ∧ Offers .gnu d y) (chose : Lazy us (chosen a o d))
    (up : (place o).unit ≤ (place (chosen a o d)).unit)
    (late : ¬Early (wide a start reg us place) d) (shown : ¬Hid a start reg place o d) (answer : AppendRows.Unasked a t d ∨ AppendRows.Told a t c j metadata resolved false d)
    (open_ : ¬Served (tab told reg live) d) :
    ¬Met (wide a start reg us place) ((due (wide a start reg us place).size c.visit.pass.val sweep (place o)).next ((wide a start reg us place).size (place (chosen a o d)).unit) (place (chosen a o d))) reg d := by
  have lazy_ : Lazy us o := (seated.members o).mpr ⟨_,here⟩
  have small {y} (z : Lazy us y) : (place y).shelf < (wide a start reg us place).size (place y).unit := by
    obtain ⟨i,hi⟩ := (seated.members y).mp z
    have := lies.placed.small i (lies.within _ _ (at_.sub _ _ hi))
    rwa [lies.file _ _ (at_.sub _ _ hi)] at this
  rintro ⟨g,mg,is,has⟩
  have is := is mg
  have out : g ∉ start := fun h => late ⟨g,mg,has,.inl h⟩
  obtain ⟨n,hn⟩ := lies.found g mg out
  have own : (place g).shelf < (wide a start reg us place).size (place g).unit := by
    have := lies.placed.small n (lies.within _ _ hn)
    rwa [lies.file _ _ hn] at this
  have loaded := ScanVisits.due_at (pass := c.visit.pass.val) (sweep := sweep) (small lazy_)
  refine LinkResolve.Shadows.unread (t := wide a start reg us place) (g := g) loaded out (small chose) (fun u => by
      have u : (place g).unit = (place o).unit := u
      show (place g).shelf < (wide a start reg us place).size (place o).unit
      rw [← u]; exact own) up (lies.differ g mg out o lazy_) (lies.differ g mg out _ chose)
    (fun h => shown ⟨g,mg,out,has,h⟩) (fun sh => ?_) is
  have sh : groupShadow (place g) (place o) ⟨(place o).unit,c.visit.pass.val * (wide a start reg us place).size (place o).unit + (place o).shelf,0,0⟩ := sh
  rcases answer with free | told_
  · cases f : a.entry d.ref.key with
    | none =>
      obtain ⟨y,z,offer⟩ := some_
      obtain ⟨i,hi⟩ := (seated.members y).mp z
      obtain ⟨x,row,hit⟩ := offer.answers
      exact at_.missing _ f i ⟨y,hi,x,row,hit.1⟩
    | some e =>
      obtain ⟨F,inst,h,own_,test⟩ := free e f
      let q : SeedNeeds.Entry := ⟨e,none,⟨⟨1#u32,by scalar_tac⟩⟩,false,false,false,false,false,false,false,false⟩
      obtain ⟨b,test',why⟩ := DrainChoice.unmet_exact inst h (at_.bytes _ q f) plain own_
      cases AppendRows.ok_inj (test'.symm.trans test)
      cases why.mpr open_
  · obtain ⟨e,f,no⟩ := asked lies seated at_.sub shades scan at_.order here to_ lanes told_
    obtain ⟨g0,r0,o0,p0,before,noted⟩ := shades.first o d e g use ask f plain late mg out ((provides plain).mp has)
    have quiet : ¬groupShadow (place g0) (place o) ⟨(place o).unit,c.visit.pass.val * (wide a start reg us place).size (place o).unit + (place o).shelf,0,0⟩ := by
      intro sh
      have unit : (place o).unit = (place g0).unit := by
        obtain ⟨_,same,_⟩ := sh
        unfold Place.group at same
        split at same
        · rename_i u; exact u.symm
        · split at same <;> omega
      obtain ⟨i,hd,real,h0⟩ := noted o lazy_ unit
      exact absurd (no.mpr ⟨i,g0,hd,real,h0,r0,o0,p0,sh⟩) (by decide)
    rcases before with rfl | lt
    · exact quiet sh
    · rcases LinkResolve.Shadows.first_enough lt (lies.differ g0 r0 o0 o lazy_) (.inr sh) with h | h
      · exact shown ⟨g0,r0,o0,(provides plain).mpr p0,h⟩
      · exact quiet h

/-- A reference that Bald leaves out. The replay does so, too. -/
theorem cut_skips (lies : Lies a start reg us place pl) (seated : Seated a us place) {live : List Object} (keeps : ∀ o ∈ reg, o ∈ live) {flags : Slice Bool} {live' : List Object}
    (at_ : At a t live' flags) (shades : Shades a start reg us place c.group_shadows used)
    (scan : ∃ vs, c.order = .Scan vs) (here : a.member j.val = some o) (to_ : To a.base.order c.visit j.val)
    {metadata resolved} (lanes : AppendRows.Local a metadata resolved d → ∀ e, a.entry d.ref.key = some e → definer c.group_shadows (label e) true = definer c.group_shadows (label e) false)
    (plain : d.upgrade = false) (chose : (∃ y, Lazy us y ∧ Offers .gnu d y) → Lazy us (chosen a o d))
    (why : Hid a start reg place o d ∨ AppendRows.Told a t c j metadata resolved true d) :
    Then (wide a start reg us place) live (due (wide a start reg us place).size c.visit.pass.val sweep (place o)) o d [] := by
  have lazy_ : Lazy us o := (seated.members o).mpr ⟨_,here⟩
  have small {y} (z : Lazy us y) : (place y).shelf < (wide a start reg us place).size (place y).unit := by
    obtain ⟨i,hi⟩ := (seated.members y).mp z
    have := lies.placed.small i (lies.within _ _ (at_.sub _ _ hi))
    rwa [lies.file _ _ (at_.sub _ _ hi)] at this
  rcases why with ⟨g,mg,out,has,h⟩ | told_
  · by_cases some_ : ∃ y, Lazy us y ∧ Offers .gnu d y
    swap
    · exact .absent fun y z offer => some_ ⟨y,z,offer⟩
    by_cases far : (place (chosen a o d)).unit < (place o).unit
    · exact .passed far
    have chose := chose some_
    obtain ⟨n,hn⟩ := lies.found g mg out
    have own : (place g).shelf < (wide a start reg us place).size (place g).unit := by
      have := lies.placed.small n (lies.within _ _ hn)
      rwa [lies.file _ _ hn] at this
    exact LinkResolve.Shadows.hidden (t := wide a start reg us place) (g := g) (ScanVisits.due_at (small lazy_)) mg has (small chose)
      (fun u => by have u : (place g).unit = (place (chosen a o d)).unit := u; exact u ▸ own) (Nat.le_of_not_lt far) (lies.differ g mg out _ chose) h
  · obtain ⟨e,_,yes⟩ := asked lies seated at_.sub shades scan at_.order here to_ lanes told_
    obtain ⟨i,g,_,_,_,mg,_,pg,sh⟩ := yes.mp rfl
    exact LinkResolve.Shadows.grouped (t := wide a start reg us place) keeps mg ((provides plain).mpr pg) sh
#print axioms kept_unread
#print axioms cut_skips
end
#print axioms early_hid
#print axioms asked
end ScanLate
