import BaldJoinLayout
import BaldStageEntries
import SectionFields

/-! The fields of stage 87 from the contents of the sections. Relocated says what
Bald does with one section: it copies the input, and the loop of
bald-output-apply-x86-64-section takes the reference's step for each relocation
(section_written in ApplySection). Then every field of the image has its value. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open LinkLayout hiding Field
open Tls.Audit (Template)
variable {σ : Type} [Foreign σ]

/-- The fields of a section, as the reference guarantees them: they lie in the
section, do not overlap, and no number in them needs more than 64 bits. -/
structure Proper (l : Layout) (r : Resolve) (k : Block) (n : Nat) : Prop where
  owned : ∀ x ∈ k.sites, x.owner = k.id
  inside : ∀ x ∈ k.sites, x.offset + x.kind.form.width ≤ n
  apart : k.sites.Pairwise fun x y => x.offset + x.kind.form.width ≤ y.offset ∨ y.offset + y.kind.form.width ≤ x.offset
  literal : ∀ x ∈ k.sites, x.kind = .literal → x.key = none ∧ 0 ≤ x.addend ∧ x.addend < 256
  narrow : ∀ x ∈ k.sites, (place l r x).place < 2^64 ∧ (place l r x).target < 2^64 ∧ -(2^63) ≤ x.addend ∧ x.addend < 2^63

/-- Bald copied the section to its place in the file, and wrote the fields in the
order of its relocations. Each value was in range. -/
structure Relocated (l : Layout) (r : Resolve) (k : Block) (n : Nat) (rows : List Site) (old new image : ByteArray) : Prop where
  listed : rows.Perm (k.sites.filter fun x => x.kind != .literal)
  size : old.size = n
  copied : ∀ x ∈ k.sites, x.kind = .literal → Relr.Elf.bytes old x.offset = x.addend.toNat
  run : ((rows.map (place l r)).map (Apply.fieldOf (atId l k.id).file)).foldlM Apply.Field.put old = .ok new
  holds : ∀ x ∈ rows, let f := Apply.fieldOf (atId l k.id).file (place l r x); f.rule.holds f.value = true
  stored : ∀ i < n, image.data[(atId l k.id).file + i]? = new.data[i]?

theorem literal_form {l : Layout} {r : Resolve} {x : Site} (kind : x.kind = .literal) (key : x.key = none) :
    (place l r x).expression = x.addend ∧ (place l r x).width = 1 := by
  simp [place,LinkLayout.Field.expression,LinkLayout.Field.base,LinkLayout.Field.width,Kind.form,Form.width,kind,key]

/-- Every field of such a section holds its value, which fits. -/
theorem Relocated.fields {l r k n rows old new image} (proper : Proper l r k n) (h : Relocated l r k n rows old new image) :
    ∀ x ∈ k.sites, (place l r x).kind.form.admit (place l r x).expression = true ∧ LinkLayout.Holds (Relr.Elf.bytes image) (place l r x) := by
  have file {x : Site} (m : x ∈ k.sites) : (place l r x).file = (atId l k.id).file + x.offset := by
    unfold place
    rw [proper.owned x m]
  have member {x : Site} : x ∈ rows ↔ x ∈ k.sites ∧ x.kind ≠ .literal := by
    rw [h.listed.mem_iff,List.mem_filter]
    simp
  have symm {f g : LinkLayout.Field} (a : f.apart g) : g.apart f := a.symm
  have spread : (rows.map (place l r)).Pairwise LinkLayout.Field.apart := by
    rw [List.pairwise_map]
    refine (h.listed.pairwise_iff (fun a => symm a)).mpr ?_
    refine (proper.apart.sublist List.filter_sublist).imp_of_mem ?_
    intro x y mx my a
    unfold LinkLayout.Field.apart
    rw [file (List.mem_filter.mp mx).1,file (List.mem_filter.mp my).1]
    change _ + x.kind.form.width ≤ _ ∨ _ + y.kind.form.width ≤ _
    omega
  obtain ⟨size,held,rest⟩ := Apply.puts_hold (start := (atId l k.id).file) (by
    intro f m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    rw [file (member.mp mx).1]
    omega) spread h.run
  have moved {x : Site} (m : x ∈ k.sites) : Relr.Store.read (Relr.Elf.bytes image) (place l r x).file (place l r x).width =
      Relr.Store.read (Relr.Elf.bytes new) x.offset (place l r x).width := by
    have inside := proper.inside x m
    apply List.ext_getElem (by simp)
    intro i lt _
    rw [Relr.Store.read_length] at lt
    change i < x.kind.form.width at lt
    rw [Relr.Store.read_at,Relr.Store.read_at,file m,Apply.byte_at,Apply.byte_at,Nat.add_assoc,h.stored _ (by omega)]
  intro x m
  by_cases kind : x.kind = .literal
  · obtain ⟨key,low,high⟩ := proper.literal x m kind
    obtain ⟨value,width⟩ := literal_form (l := l) (r := r) kind key
    have form : (place l r x).kind.form = .byte := by simp [place,kind,Kind.form]
    refine ⟨by rw [value,form]; simpa [Form.admit] using ⟨low,high⟩,?_⟩
    unfold LinkLayout.Holds
    rw [moved m,width]
    have same : new.data[x.offset]? = old.data[x.offset]? := by
      apply rest
      intro f mf
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp mf
      obtain ⟨my,real⟩ := member.mp my
      have ne : x ≠ y := fun eq => real (eq ▸ kind)
      have a := (Entities.pair_cases proper.apart m my).resolve_left ne
      rw [file my]
      have w : x.kind.form.width = 1 := by rw [kind]; rfl
      change _ ∨ _ + y.kind.form.width ≤ _
      omega
    have bytes : (place l r x).write.bytes = [x.addend.toNat] := by
      unfold LinkLayout.Field.write Relr.FileHistory.word
      rw [value,width,form]
      simp only [Relr.octets,Relr.order,Form.bits,Form.width]
      simp
      omega
    rw [bytes]
    simp only [Relr.Store.read,List.range_one,List.map_cons,List.map_nil,Nat.add_zero]
    rw [Apply.byte_at,same,← Apply.byte_at,h.copied x m kind]
  · have here := member.mpr ⟨m,kind⟩
    refine ⟨?_,?_⟩
    · rw [← Apply.holds_admit (place l r x).kind kind]
      exact h.holds x here
    · unfold LinkLayout.Holds
      rw [moved m]
      have := (held _ (List.mem_map_of_mem here)).2
      rwa [file m,Nat.add_sub_cancel_left] at this

/-! ## An image of such sections -/

/-- Parts that keep apart in the file make a valid image. -/
theorem valid_blocks {src : Source} {l : Layout} {b : ByteArray} {ps : List Part} (blocks : src.blocks = ps.map Part.block)
    (sound : LinkResolve.Sound src.input) (all : covered src l = true)
    (proper : ∀ q ∈ ps, q.block.sites ≠ [] → Proper l (oracle src.input) q.block q.size ∧ (atId l q.block.id).file + q.size ≤ b.size)
    (clear : ps.Pairwise fun p q => p.block.sites ≠ [] → q.block.sites ≠ [] →
      (atId l p.block.id).file + p.size ≤ (atId l q.block.id).file ∨ (atId l q.block.id).file + q.size ≤ (atId l p.block.id).file)
    (fields : ∀ q ∈ ps, q.block ∈ kept src (oracle src.input) → ∀ x ∈ q.block.sites,
      (place l (oracle src.input) x).kind.form.admit (place l (oracle src.input) x).expression = true ∧
        LinkLayout.Holds (Relr.Elf.bytes b) (place l (oracle src.input) x)) : ValidAt src l b := by
  have sub : (kept src (oracle src.input)).Sublist src.blocks := List.filter_sublist.trans List.filter_sublist
  have source {x : Site} (m : x ∈ sites src (oracle src.input)) :
      ∃ q ∈ ps, q.block ∈ kept src (oracle src.input) ∧ x ∈ q.block.sites := by
    obtain ⟨k,mk,mx⟩ := List.mem_flatMap.mp m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (blocks ▸ sub.subset mk)
    exact ⟨q,mq,mk,mx⟩
  have file {q : Part} {x : Site} (mq : q ∈ ps) (m : x ∈ q.block.sites) :
      (place l (oracle src.input) x).file = (atId l q.block.id).file + x.offset := by
    unfold place
    rw [(proper q mq (List.ne_nil_of_mem m)).1.owned x m]
  refine ⟨sound,all,⟨⟨?_,?_⟩,?_⟩,rfl⟩
  · intro f m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,mq,mk,mx⟩ := source mx
    obtain ⟨ok,room⟩ := proper q mq (List.ne_nil_of_mem mx)
    have inside := ok.inside x mx
    obtain ⟨p,t,lo,hi⟩ := ok.narrow x mx
    unfold LinkLayout.Field.fits
    rw [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨?_,p,t,lo,hi,?_⟩,(fields q mq mk x mx).1⟩
    · rw [file mq mx]
      change _ + x.kind.form.width ≤ b.size
      omega
    · intro kind
      have := (ok.literal x mx kind).1
      simp [place,this]
  · change (List.map _ _).Pairwise _
    rw [List.pairwise_map]
    unfold sites
    rw [List.pairwise_flatMap]
    constructor
    · intro k mk
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (blocks ▸ sub.subset mk)
      by_cases empty : q.block.sites = []
      · simp [empty]
      refine (proper q mq empty).1.apart.imp_of_mem ?_
      intro x y mx my a
      unfold LinkLayout.Field.apart
      rw [file mq mx,file mq my]
      change _ + x.kind.form.width ≤ _ ∨ _ + y.kind.form.width ≤ _
      omega
    · refine List.Pairwise.sublist sub ?_
      rw [blocks,List.pairwise_map]
      refine clear.imp_of_mem ?_
      intro p q mp mq a x mx y my
      have := a (List.ne_nil_of_mem mx) (List.ne_nil_of_mem my)
      have := (proper p mp (List.ne_nil_of_mem mx)).1.inside x mx
      have := (proper q mq (List.ne_nil_of_mem my)).1.inside y my
      unfold LinkLayout.Field.apart
      rw [file mp mx,file mq my]
      change _ + x.kind.form.width ≤ _ ∨ _ + y.kind.form.width ≤ _
      omega
  · intro f m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,mq,mk,mx⟩ := source mx
    exact (fields q mq mk x mx).2

/-! ## Names after sections are divided -/

/-- Local names for the entries of divided sections break no rule about names. -/
theorem added_sound {j : LinkObjects.Job} {es : List Entities.Entry} (added : Entities.Added j es) (sound : LinkResolve.Sound j.source.input) :
    LinkResolve.Sound (Entities.lower j es).source.input := by
  have cases_ (k : Nat) : candidates (Entities.lower j es).source.input k = candidates j.source.input k ∨
      ∃ e ∈ es, candidates (Entities.lower j es).source.input k = [e.defn] := by
    by_cases own : ∃ e ∈ es, e.key = k
    · obtain ⟨e,me,rfl⟩ := own
      exact .inr ⟨e,me,added.new_candidates me⟩
    · exact .inl (added.old_candidates fun e me eq => own ⟨e,me,eq⟩)
  constructor
  · intro k
    rcases cases_ k with same | ⟨e,_,same⟩
    · rw [same]
      exact sound.1 k
    · rw [same]
      exact List.length_filter_le _ _
  · intro r m strong_
    rw [Entities.lower_select,List.flatMap_append] at m
    rcases List.mem_append.mp m with m | m
    · rcases cases_ r.key with same | ⟨e,_,same⟩
      · rw [same]
        exact sound.2 r m strong_
      · simp [same]
    · simp at m

theorem lowered_sound {t : Target} {g : Plan} (names : g.entries = [] ∨ Entities.Added (Named.store t.job g.stored) g.entries)
    (sound : LinkResolve.Sound t.job.source.input) : LinkResolve.Sound (g.cut t).source.input := by
  have stored : (Named.store t.job g.stored).source.input = t.job.source.input := by
    unfold Named.store
    split <;> rfl
  unfold Plan.cut Frames.Audit.cut
  split
  · rwa [stored]
  · rename_i some_
    rcases names with none_ | added
    · simp [none_] at some_
    · exact added_sound added (by rwa [stored])

/-! ## The plan of a link -/

variable {d : Demand} {raw : List ByteArray} {m : Match} {b : Binding σ} {s : Sections} {a : Addresses}
  {t : Target} {g : Plan} {sizes : List Nat}

/-- The section holds the build ID, which stage 89 writes. -/
def IsNote (m : Match) (id : Nat) : Prop := ∃ n, m.note = some n ∧ id = 1 + LinkIndex.stride * n

/-- What the writer of one section leaves in the image. -/
structure Filled (m : Match) (a : Addresses) (t : Target) (g : Plan) (r : Resolve) (q : Part) (image : ByteArray) : Prop where
  proper : Proper (g.layout a t) r q.block q.size
  stored : ∃ o, a.outputs[(g.place q.block.id).1]? = some o ∧ o.sh_type.val ≠ 8 ∧ o.flags.val &&& 2 ≠ 0
  note : IsNote m q.block.id → ∀ x ∈ q.block.sites, x.kind = .literal
  written : ¬IsNote m q.block.id → ∃ rows old new, Relocated (g.layout a t) r q.block q.size rows old new image

/-- The part's bytes lie in its output section. -/
theorem Filled.zone {r : Resolve} {q : Part} {image : ByteArray} (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {p : Part} (mem : p ∈ g.parts t) (same : SameShape p q) (live : 0 < q.size)
    (h : Filled m a t g r q image) : ∃ o, a.outputs[(g.place q.block.id).1]? = some o ∧
      (atId (g.layout a t) q.block.id).file = o.offset.val + (g.place q.block.id).2 ∧
      (∀ i < q.size, Zone a (g.place q.block.id).1 ((atId (g.layout a t) q.block.id).file + i)) ∧
      (¬IsNote m q.block.id → ∀ i < q.size, inputZone s a ((atId (g.layout a t) q.block.id).file + i)) := by
  obtain ⟨o,r⟩ := room arranged merged placed mem
  obtain ⟨o',here,bits,alloc⟩ := h.stored
  have at_ : (atId (g.layout a t) q.block.id).file = o.offset.val + (g.place q.block.id).2 := by
    rw [same.id,at_part merged mem,r.base]
    have := same.size
    simp only [coordinate]
    rw [ite_eq_right (by omega)]
  have inside := r.inside
  rw [← same.id,← same.size] at inside
  have here' := r.here
  rw [← same.id,here] at here'
  obtain rfl := Option.some.inj here'
  have zone : ∀ i < q.size, Zone a (g.place q.block.id).1 ((atId (g.layout a t) q.block.id).file + i) :=
    fun i lt => ⟨o',here,bits,alloc,by omega,by omega⟩
  refine ⟨o',here,at_,zone,fun plain i lt => ?_⟩
  obtain ⟨frames,metadata,note⟩ := arranged.generated p mem (same.size ▸ live)
  rw [← same.id] at frames metadata note
  exact ⟨_,frames,fun eq => plain (note eq),metadata,zone i lt⟩

/-- The layout keeps the places of two input sections apart in the file, so the copies do not meet. `placed_job` in
bald-output-content-validate makes sure of `inside` and `inside'`, and computes these offsets (`ContentPlaced.placed_apart`). -/
theorem places_apart (arranged : Arranged d sizes s m b t g) (placed : Addressed d raw m s a t g) {p q : Part}
    (mp : p ∈ (g.cut t).parts) (mq : q ∈ (g.cut t).parts) (ne : p.block.id ≠ q.block.id)
    (whole : ¬g.divided p.block.id) (whole' : ¬g.divided q.block.id) (live : 0 < p.size) (live' : 0 < q.size)
    {o o' : bald_layout_merge_types.OutputSection}
    (here : a.outputs[(g.place p.block.id).1]? = some o) (here' : a.outputs[(g.place q.block.id).1]? = some o')
    (held : o.sh_type.val ≠ 8 ∧ o.flags.val &&& 2 ≠ 0) (held' : o'.sh_type.val ≠ 8 ∧ o'.flags.val &&& 2 ≠ 0)
    (inside : (g.place p.block.id).2 + p.size ≤ o.size.val) (inside' : (g.place q.block.id).2 + q.size ≤ o'.size.val) :
    o.offset.val + (g.place p.block.id).2 + p.size ≤ o'.offset.val + (g.place q.block.id).2 ∨
      o'.offset.val + (g.place q.block.id).2 + q.size ≤ o.offset.val + (g.place p.block.id).2 := by
  by_cases same : (g.place p.block.id).1 = (g.place q.block.id).1
  · rw [same,here'] at here
    obtain rfl := Option.some.inj here
    have := arranged.apart p mp q mq ne whole whole' same
    omega
  · -- A common byte would lie in both output sections.
    by_cases before : o.offset.val + (g.place p.block.id).2 ≤ o'.offset.val + (g.place q.block.id).2
    · refine Classical.byContradiction fun no => ?_
      exact (placed.files _ (o'.offset.val + (g.place q.block.id).2) ⟨o,here,held.1,held.2,by omega,by omega⟩).2.2 _ (Ne.symm same)
        ⟨o',here',held'.1,held'.2,by omega,by omega⟩
    · refine Classical.byContradiction fun no => ?_
      exact (placed.files _ (o.offset.val + (g.place p.block.id).2) ⟨o,here,held.1,held.2,by omega,by omega⟩).2.2 _ (Ne.symm same)
        ⟨o',here',held'.1,held'.2,by omega,by omega⟩

/-- An image with every section in place is valid, whatever later stages do outside of them. -/
theorem valid_parts {src : Source} {ps : List Part} {new image : ByteArray} (arranged : Arranged d sizes s m b t g)
    (merged : Merged s m b t g) (placed : Addressed d raw m s a t g) (blocks : src.blocks = ps.map Part.block)
    (shaped : ∀ q ∈ ps, ∃ p ∈ g.parts t, SameShape p q)
    (clear : ps.Pairwise fun p q => p.block.sites ≠ [] → q.block.sites ≠ [] → Clear (g.place p.block.id) p.size (g.place q.block.id) q.size)
    (sound : LinkResolve.Sound src.input) (all : covered src (g.layout a t) = true)
    (each : ∀ q ∈ ps, q.block.sites ≠ [] → Filled m a t g (oracle src.input) q new) (room : a.finish ≤ new.size)
    (keeps : Keeps (inputZone s a) new image) (noted : ∀ x ∈ sites src (oracle src.input), IsNote m x.owner →
      LinkLayout.Holds (Relr.Elf.bytes image) (place (g.layout a t) (oracle src.input) x)) : ValidAt src (g.layout a t) image := by
  have live {q : Part} (mq : q ∈ ps) (some_ : q.block.sites ≠ []) : 0 < q.size := by
    obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ some_
    have := (each q mq some_).proper.inside x mx
    have : 0 < x.kind.form.width := by cases x.kind <;> decide
    omega
  have zone {q : Part} (mq : q ∈ ps) (some_ : q.block.sites ≠ []) := by
    exact (each q mq some_).zone arranged merged placed (shaped q mq).choose_spec.1 (shaped q mq).choose_spec.2 (live mq some_)
  refine valid_blocks blocks sound all ?_ ?_ ?_
  · intro q mq some_
    refine ⟨(each q mq some_).proper,?_⟩
    have pos := live mq some_
    obtain ⟨_,_,_,z,_⟩ := zone mq some_
    have := (placed.files _ _ (z (q.size - 1) (by omega))).2.1
    rw [keeps.1]
    omega
  · refine clear.imp_of_mem ?_
    intro p q mp mq free left right
    obtain ⟨o,here,at_,z,_⟩ := zone mp left
    obtain ⟨o',here',at',z',_⟩ := zone mq right
    have pos := live mp left
    have pos' := live mq right
    by_cases same : (g.place p.block.id).1 = (g.place q.block.id).1
    · obtain rfl : o = o' := Option.some.inj (here.symm.trans (same ▸ here'))
      have := free left right same
      omega
    · -- a common byte would lie in two output sections
      by_contra over
      by_cases first : (atId (g.layout a t) p.block.id).file ≤ (atId (g.layout a t) q.block.id).file
      · have one := z ((atId (g.layout a t) q.block.id).file - (atId (g.layout a t) p.block.id).file) (by omega)
        rw [Nat.add_sub_cancel' first] at one
        exact (placed.files _ _ (z' 0 pos')).2.2 _ same one
      · have one := z' ((atId (g.layout a t) p.block.id).file - (atId (g.layout a t) q.block.id).file) (by omega)
        rw [Nat.add_sub_cancel' (by omega)] at one
        exact (placed.files _ _ (z 0 pos)).2.2 _ (Ne.symm same) one
  · intro q mq mk x mx
    have some_ := List.ne_nil_of_mem mx
    have h := each q mq some_
    by_cases build : IsNote m q.block.id
    · have kind := h.note build x mx
      obtain ⟨key,low,high⟩ := h.proper.literal x mx kind
      refine ⟨?_,noted x (List.mem_flatMap.mpr ⟨_,mk,mx⟩) (by rwa [h.proper.owned x mx])⟩
      rw [(literal_form kind key).1]
      have form : (place (g.layout a t) (oracle src.input) x).kind.form = .byte := by simp [place,kind,Kind.form]
      rw [form]
      simpa [Form.admit] using ⟨low,high⟩
    · obtain ⟨rows,old,mid,done⟩ := h.written build
      obtain ⟨_,_,_,_,inner⟩ := zone mq some_
      have moved : Relocated (g.layout a t) (oracle src.input) q.block q.size rows old mid image :=
        { done with stored := fun i lt => (keeps.2 _ (inner build i lt)).trans (done.stored i lt) }
      exact moved.fields h.proper x mx

/-- **Stage 87, the fields.** Bald wrote each section as the reference writes it, so every field of the program
has its value in the finished image. -/
structure Fillings (m : Match) (a : Addresses) (t : Target) (g : Plan) (image : ByteArray) : Prop where
  names : g.entries = [] ∨ Entities.Added (Named.store t.job g.stored) g.entries
  /-- Each section of the code whose bytes the file holds. -/
  code : ∀ q ∈ (g.code t a.block).parts, (∀ x ∈ g.aliases, x.part.block.id ≠ q.block.id) → q.block.sites ≠ [] →
    Filled m a t g (oracle (g.cut t).source.input) q image
  /-- The same for thread-local data, whose fields use the thread pointer. -/
  data : ∀ x, t.runtime = some x → ∀ p ∈ g.tls t, p.block.sites ≠ [] → Filled m a t g (oracle (g.cut t).source.input)
    {p with block := LinkReference.Tls.lowerBlock (lookup (g.cut t).source.input) (Tls.Audit.pointer a.block) p.block} image
  clear : (g.tls t).Pairwise fun p q => Clear (g.place p.block.id) p.size (g.place q.block.id) q.size
  plain : ∀ p ∈ g.tls t, ¬IsNote m p.block.id

theorem covers_part {big small : Source} {l : Layout} {r : Resolve} (input : small.input = big.input)
    (sub : ∀ x ∈ sites small r, x ∈ sites big r) (h : covers big l r = true) : covers small l r = true := by
  unfold covers at h ⊢
  rw [Bool.and_eq_true,List.all_eq_true] at h ⊢
  refine ⟨h.1,fun x mx => ?_⟩
  rw [input]
  exact h.2 x (sub x mx)

theorem kept_mem {src : Source} (gc : src.gc = false) (r : Resolve) {k : Block} : k ∈ kept src r ↔ k ∈ src.blocks ∧ belongs src k = true := by
  simp [kept,LinkPlan.selected,reachable,gc]

/-- The sections of the program are the blocks of its parts. -/
theorem cut_sited (sited : Sited t) (scanned : Scanned t) (g : Plan) :
    (g.cut t).source.blocks = (g.cut t).parts.map Part.block ∧ (g.cut t).source.gc = false := by
  obtain ⟨blocks,gc,_⟩ := store_source sited (List.nodup_append.mp (job_unique (all_unique scanned.covered))).1 g.stored
  unfold Plan.cut Frames.Audit.cut
  split
  · exact ⟨blocks,gc⟩
  · exact ⟨rfl,rfl⟩

/-- Fields hold in every image that keeps the input sections. The build ID holds by assumption. -/
theorem fields_of_fillings (sited : Sited t) (scanned : Scanned t) (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {new : ByteArray} (room : a.finish ≤ new.size) (h : Fillings m a t g new) :
    ∀ image, Keeps (inputZone s a) new image → Noted m (g.code t a.block) (g.layout a t) image →
      ValidAt (Sharing.physical (g.code t a.block) g.aliases).source (g.layout a t) image ∧
        ∀ x, t.runtime = some x → ValidAt (Tls.Audit.withParts (g.cut t) (g.tls t) a.block).source (g.layout a t) image := by
  intro image keeps noted
  obtain ⟨blocks,gc⟩ := cut_sited sited scanned g
  have sound := lowered_sound h.names scanned.sound
  have everywhere : ∀ block, ∀ j ∈ [g.code t block,g.whole t block], covers j.source (g.layout a t) (oracle j.source.input) = true := by
    intro block j mj
    rw [covers_ids ((layout_ids g a t).trans (blank_ids g t).symm)]
    exact merged.covered block j mj
  have distinct := merged.distinct
  unfold Plan.parts at distinct
  rw [List.map_append,List.append_assoc] at distinct
  constructor
  · obtain ⟨_,_,_,input⟩ := code_same g t a.block
    obtain ⟨f,parts,shape⟩ := code_parts g t a.block
    obtain ⟨_,_,_,coded,still,_,excluded,_⟩ := code_source g t a.block blocks gc
    have codeBlocks : (g.code t a.block).source.blocks = (g.code t a.block).parts.map Part.block := by
      unfold Plan.code
      split
      · exact blocks
      · rfl
    have within : ∀ x ∈ sites (Sharing.physical (g.code t a.block) g.aliases).source (oracle (g.cut t).source.input),
        x ∈ sites (g.code t a.block).source (oracle (g.cut t).source.input) := by
      intro x mx
      obtain ⟨k,mk,mx⟩ := List.mem_flatMap.mp mx
      obtain ⟨mk,chosen⟩ := (kept_mem rfl _).mp mk
      refine List.mem_flatMap.mpr ⟨k,(kept_mem still _).mpr ⟨?_,chosen⟩,mx⟩
      rw [codeBlocks]
      exact (List.filter_sublist.map _).subset mk
    have physicalInput : (Sharing.physical (g.code t a.block) g.aliases).source.input = (g.cut t).source.input := input
    refine valid_parts (new := new) arranged merged placed rfl ?_ ?_ (physicalInput ▸ sound) ?_ ?_ room keeps ?_
    · intro q mq
      rw [parts] at mq
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mq).1
      exact ⟨p,List.mem_append_left _ mp,shape p⟩
    · have pair : (g.cut t).parts.Pairwise fun p q => p.block.id ≠ q.block.id := List.pairwise_map.mp (List.nodup_append.mp distinct).1
      rw [parts]
      have pair : ((g.cut t).parts.map f).Pairwise fun p q => p.block.id ≠ q.block.id := by
        rw [List.pairwise_map]
        exact pair.imp fun ne => by rwa [(shape _).id,(shape _).id]
      refine (pair.sublist List.filter_sublist).imp_of_mem ?_
      intro p q mp mq ne _ _
      obtain ⟨mp,kp⟩ := List.mem_filter.mp mp
      obtain ⟨mq,kq⟩ := List.mem_filter.mp mq
      have free {q : Part} (k : (!(g.aliases.map (·.part.block.id)).contains q.block.id) = true) : ∀ x ∈ g.aliases, x.part.block.id ≠ q.block.id := by
        intro x mx eq
        simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at k
        exact k (eq ▸ List.mem_map_of_mem mx)
      have kp := free kp
      have kq := free kq
      obtain ⟨p,left,rfl⟩ := List.mem_map.mp mp
      obtain ⟨q,right,rfl⟩ := List.mem_map.mp mq
      rw [(shape p).id] at kp ne ⊢
      rw [(shape q).id] at kq ne ⊢
      rw [(shape p).size,(shape q).size]
      by_cases both : g.divided p.block.id ∧ g.divided q.block.id
      · exact merged.hosts p left q right ne both.1 both.2 kp kq
      · exact clear arranged merged left right ne both
    · unfold covered
      rw [physicalInput]
      have := everywhere a.block (g.code t a.block) (by simp)
      rw [input] at this
      exact covers_part (physicalInput.trans input.symm) within this
    · intro q mq some_
      rw [physicalInput]
      obtain ⟨mq,k⟩ := List.mem_filter.mp mq
      refine h.code q mq ?_ some_
      intro x mx eq
      simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at k
      exact k (eq ▸ List.mem_map_of_mem mx)
    · intro x mx ⟨n,note,owner⟩
      rw [physicalInput] at mx ⊢
      have := noted n note x (by rw [input]; exact within x mx) owner
      rwa [input] at this
  · intro x runtime
    let low (p : Part) : Part := {p with block := LinkReference.Tls.lowerBlock (lookup (g.cut t).source.input) (Tls.Audit.pointer a.block) p.block}
    refine valid_parts (ps := (g.tls t).map low) (new := new) arranged merged placed ?_ ?_ ?_ sound ?_ ?_ room keeps ?_
    · simp only [Tls.Audit.withParts,List.map_map]
      rfl
    · intro q mq
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
      exact ⟨p,List.mem_append_right _ mp,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rw [List.pairwise_map]
      exact h.clear.imp fun c _ _ => c
    · have all := everywhere a.block (g.whole t a.block) (by simp)
      have whole : g.whole t a.block = Tls.Audit.withParts (g.cut t) ((g.cut t).parts ++ g.tls t) a.block := by
        unfold Plan.whole
        rw [runtime]
      rw [whole] at all
      refine covers_part (by rfl) ?_ all
      intro y my
      obtain ⟨k,mk,my⟩ := List.mem_flatMap.mp my
      obtain ⟨mk,chosen⟩ := (kept_mem rfl _).mp mk
      refine List.mem_flatMap.mpr ⟨k,(kept_mem rfl _).mpr ⟨?_,chosen⟩,my⟩
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mk
      exact List.mem_map.mpr ⟨p,List.mem_append_right _ mp,rfl⟩
    · intro q mq some_
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
      refine h.data x runtime p mp ?_
      intro none_
      exact some_ (by simp [low,LinkReference.Tls.lowerBlock,none_])
    · intro y my ⟨n,note,owner⟩
      exfalso
      obtain ⟨k,mk,my⟩ := List.mem_flatMap.mp my
      obtain ⟨mk,_⟩ := (kept_mem rfl _).mp mk
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mk
      have filled := h.data x runtime p mp (by
        intro none_
        simp [LinkReference.Tls.lowerBlock,none_] at my)
      have owned := filled.proper.owned y my
      exact h.plain p mp ⟨n,note,owned.symm.trans owner⟩

/-- Between two pieces of `.init` or `.fini` lies padding that the reference reads as no-ops
(`decodes` in CodeFill proves this of Bald's filler). -/
def Padded (a : Addresses) (t : Target) (g : Plan) (image : ByteArray) : Prop :=
  ∀ p ∈ (g.cut t).parts, ∀ q ∈ (g.cut t).parts, 0 < p.size → 0 < q.size → startup p.name p.flags = true → q.name = p.name →
    Next g (g.cut t).parts p q → let start := (g.base a p).file + p.size
      (∃ o, a.outputs[(g.place p.block.id).1]? = some o ∧ o.sh_type.val ≠ 8 ∧ o.flags.val &&& 2 ≠ 0) ∧
        StartupAudit.decode ((g.base a q).file - start) (Relr.Store.read (Relr.Elf.bytes image) start ((g.base a q).file - start)) = true

/-- **Stage 87 from what the writer does.** It changes only the input sections and what no header loads, fills each
section as the loop of bald-output-apply-x86-64-section does, and pads the startup code. -/
theorem applied (sited : Sited t) (scanned : Scanned t) (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {old new : ByteArray} (room_ : a.finish ≤ new.size)
    (touches : Touches (fun i => inputZone s a i ∨ tail a i) old new) (filled : Fillings m a t g new) (padded : Padded a t g new) :
    Applied m s a t g old new := by
  refine ⟨touches,fields_of_fillings sited scanned arranged merged placed room_ filled,?_⟩
  intro image keeps p mp q mq some_ some' start called next
  obtain ⟨⟨o,here,bits,alloc⟩,reads⟩ := padded p mp q mq some_ some' start called next
  obtain ⟨o₁,r⟩ := room arranged merged placed (List.mem_append_left _ mp)
  obtain ⟨o₂,r'⟩ := room arranged merged placed (List.mem_append_left _ mq)
  have here₁ := r.here
  have here₂ := r'.here
  rw [here] at here₁
  rw [← next.1.1,here] at here₂
  obtain rfl := Option.some.inj here₁
  obtain rfl := Option.some.inj here₂
  have after := next.1.2
  have inside := r'.inside
  have at_ : (g.base a p).file = o.offset.val + (g.place p.block.id).2 := by
    rw [r.base]
    simp only [coordinate]
    rw [ite_eq_right (by omega)]
  have at' : (g.base a q).file = o.offset.val + (g.place q.block.id).2 := by
    rw [r'.base]
    simp only [coordinate]
    rw [ite_eq_right (by omega)]
  obtain ⟨frames,metadata,note⟩ := arranged.generated p (List.mem_append_left _ mp) some_
  obtain ⟨_,_,note'⟩ := arranged.generated q (List.mem_append_left _ mq) some'
  have distinct := merged.distinct
  unfold Plan.parts at distinct
  rw [List.map_append,List.append_assoc] at distinct
  -- two parts cannot both be the build ID
  have plain : s.note ≠ some (g.place p.block.id).1 := by
    intro eq
    obtain ⟨n,note,id⟩ := note eq
    obtain ⟨n',note',id'⟩ := note' (eq.trans (congrArg some next.1.1))
    obtain rfl : n = n' := Option.some.inj (note.symm.trans note')
    have same : p = q := by
      have pair : (g.cut t).parts.Pairwise fun p q => p.block.id ≠ q.block.id := List.pairwise_map.mp (List.nodup_append.mp distinct).1
      rcases Entities.pair_cases pair mp mq with eq | ne | ne
      · exact eq
      · exact absurd (id.trans id'.symm) ne
      · exact absurd (id'.trans id.symm) ne
    subst same
    omega
  have zone {i : Nat} (lo : (g.base a p).file ≤ i) (hi : i < (g.base a q).file + q.size) : Zone a (g.place p.block.id).1 i :=
    ⟨o,here,bits,alloc,by omega,by omega⟩
  have reach := (placed.files _ _ (zone (i := (g.base a q).file) (by omega) (by omega))).2.1
  refine ⟨by rw [keeps.1]; omega,?_⟩
  rw [← reads]
  congr 1
  apply List.ext_getElem (by simp)
  intro i lt _
  rw [Relr.Store.read_length] at lt
  rw [Relr.Store.read_at,Relr.Store.read_at,Apply.byte_at,Apply.byte_at,
    keeps.2 _ ⟨_,frames,plain,metadata,zone (by omega) (by omega)⟩]

#print axioms places_apart
#print axioms fields_of_fillings
#print axioms applied

end BaldStage
