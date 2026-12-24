import BaldJoinLayout
import BaldStageEntries
import HeaderStage
import LinkReferenceTargets
import LinkReferenceBytes
import LinkFinishRead

/-! The reference links an object with the note for a build ID. Its bytes
are the ones that Bald writes in the section of the note. -/
open Aeneas Aeneas.Std Result
namespace HeaderNote
open BaldStage hiding Sound Table
open LinkObjects LinkPlan LinkReference
open bald_output_apply_types (Foreign)
open HeaderStage (Note Work)
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-! ## The bytes of the note -/

theorem head_list (n : Nat) : (NoteBytes.idHead n).map (·.val.toUInt8) = [4,0,0,0,n.toUInt8,(n/256).toUInt8,(n/256/256).toUInt8,
    (n/256/256/256).toUInt8,3,0,0,0,71,78,85,0] := by
  have at_ (k : Nat) : ((⟨BitVec.ofNat 8 k⟩ : Std.U8).val).toUInt8 = k.toUInt8 := by
    apply UInt8.toNat_inj.mp
    change (BitVec.ofNat 8 k).toNat.toUInt8.toNat = _
    simp [Nat.toUInt8]
  have four (k : Nat) : (FileParts.little 4 k).map (·.val.toUInt8) = [k.toUInt8,(k/256).toUInt8,(k/256/256).toUInt8,(k/256/256/256).toUInt8] := by
    simp only [FileParts.little,List.range_succ,List.range_zero,List.nil_append,List.cons_append,List.map_cons,List.map_nil,at_,
      Nat.div_div_eq_div_mul]
    simp
  simp only [NoteBytes.idHead,List.map_append,four]
  rfl

theorem idNote_size (n : Nat) : (LinkFinish.idNote n).size = 16 + n := by
  change (LinkFinish.idNote n).data.size = _
  rw [← Array.length_toList,LinkFinish.note_list]
  simp; omega

theorem idNote_byte (n i : Nat) (lt : i < (LinkFinish.idNote n).size) :
    (LinkFinish.idNote n).data[i]? = some (((NoteBytes.idHead n)[i]?.map fun x => x.val.toUInt8).getD 0) := by
  rw [idNote_size] at lt
  rw [← Array.getElem?_toList,LinkFinish.note_list,← List.getElem?_map,head_list]
  by_cases head_ : i < 16
  · rw [List.getElem?_append_left (by simpa using head_),List.getElem?_eq_getElem (by simpa using head_)]
    rfl
  · rw [List.getElem?_append_right (by simp; omega),List.getElem?_replicate,ite_eq_left (by simp; omega),
      List.getElem?_eq_none (by simp; omega)]
    rfl

/-! ## The parts of the program -/

theorem static (d : Demand) : Targets.Static d.reading := by
  unfold Equivalence.Demand.reading
  cases d.mode
  · exact .inl rfl
  · exact .inr rfl

/-- The blocks of a selected program are those of its parts. -/
theorem blocks {d : Demand} {t : Target} (plain : d.request.options.script = none) (h : Selects d t) :
    t.job.source.blocks = t.job.parts.map Part.block := by
  cases h with
  | ordinary _ _ => rfl
  | runtime _ found =>
    unfold Frames.Audit.prepare at found
    obtain ⟨⟨j,files⟩,input,found⟩ := bind_read found
    simp only [plain,Option.isSome_none,Bool.false_eq_true,ite_false] at found
    obtain ⟨_,_,found⟩ := bind_read found
    obtain ⟨_,_,found⟩ := bind_read found
    cases found
    rfl

/-- The number of the section with the note. -/
abbrev noteId (n : Nat) : Nat := 1 + LinkIndex.stride * n

/-- The part with the note for an ID of `k` bytes. -/
structure Holder (n k : Nat) (q : Part) : Prop where
  filled : q.zeroFill = false
  single : Sharing.eligible q = false
  size : q.size = (LinkFinish.idNote k).size
  sites : ∀ x ∈ q.block.sites, ∃ i < q.size, x = ⟨noteId n,i,.literal,none,(Relr.Elf.bytes (LinkFinish.idNote k) i : Nat),false⟩

/-- What the reference knows about the parts of the program and the note. -/
structure Facts (x : Settings) (t : Target) (n k : Nat) : Prop where
  id : ∃ id, x.finish.buildId = some id ∧ id.size = k
  owners : ∀ q ∈ t.job.parts ++ t.tls, ∀ x ∈ q.block.sites, x.owner = q.block.id
  holder : ∀ q ∈ t.job.parts ++ t.tls, q.block.id = noteId n → Holder n k q
  unnamed : ∀ key_ c, oracle t.job.source.input key_ = some c → c.sectionId ≠ noteId n

theorem facts {x : Settings} {d raw us m} {b : Binding σ} {live t} (h : Knows x d raw us m b live t) {n} (some_ : m.note = some n) :
    ∃ k, Facts x t n k := by
  obtain ⟨opt,i,ps,_,⟨ms,ys,members,dec⟩,input,same,_,_,start,_,_,parts⟩ := h.world
  obtain ⟨b,id,file,build,reads⟩ := same.identity _ ⟨ms,members,rfl⟩ n some_
  have here (q) (mem : q ∈ t.job.parts ++ t.tls) : q ∈ ps :=
    (List.mem_filter.mp (List.mem_filter.mp (parts q mem).1).1).1
  have made := Targets.read (static d) dec
  refine ⟨id.size,⟨id,build,rfl⟩,fun q mem x site => ((made.parts q (here q mem)).2 x site).2.owner,?_,?_⟩
  · intro q mem eq
    obtain ⟨a,b_,c,e⟩ := Targets.note_sites (static d) dec (here q mem) file reads eq
    exact ⟨a,b_,c,fun x site => eq ▸ e x site⟩
  · intro key_ c win
    rw [input] at win
    exact Targets.note_unnamed (static d) dec file reads win

variable {t : Target} {g : Plan} {n k : Nat} {x : Settings}

theorem stored_note (f : Facts x t n k) {ids} {q : Part} (mem : q ∈ t.job.parts) (eq : q.block.id = noteId n) : Named.stored ids q = q :=
  stored_plain ids (f.holder q (List.mem_append_left _ mem) eq).filled

/-- The blocks of the stored program belong to its parts. -/
theorem store_blocks (same : t.job.source.blocks = t.job.parts.map Part.block) (ids : List Nat) :
    ∀ B ∈ (Named.store t.job ids).source.blocks, ∃ q ∈ t.job.parts, B = (Named.stored ids q).block := by
  intro B mem
  unfold Named.store at mem
  split at mem
  · next none_ =>
    rw [same] at mem
    obtain ⟨q,here,rfl⟩ := List.mem_map.mp mem
    refine ⟨q,here,?_⟩
    rw [List.isEmpty_iff.mp none_]
    simp [Named.stored]
  · dsimp only at mem
    rw [same] at mem
    obtain ⟨c,from_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨q,here,rfl⟩ := List.mem_map.mp from_
    cases found : ((t.job.parts.map (Named.stored ids)).map Part.block).find? (·.id == q.block.id) with
    | none =>
      have := List.find?_eq_none.mp found _ (List.mem_map_of_mem (List.mem_map_of_mem here))
      simp [stored_id] at this
    | some c =>
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
      obtain ⟨q',here',rfl⟩ := List.mem_map.mp mp
      exact ⟨q',here',rfl⟩

theorem stored_owner (f : Facts x t n k) (ids : List Nat) {q : Part} (mem : q ∈ t.job.parts) :
    ∀ y ∈ (Named.stored ids q).block.sites, y.owner = q.block.id := by
  intro y site
  unfold Named.stored at site
  split at site
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp site
    rfl
  · exact f.owners q (List.mem_append_left _ mem) y site

/-- A site of this block that belongs to the note is one of the note's own. -/
def Pure (t : Target) (n : Nat) (B : Block) : Prop :=
  ∀ y ∈ B.sites, y.owner = noteId n → ∃ q ∈ t.job.parts, q.block.id = noteId n ∧ B.sites = q.block.sites

/-- Dividing sections leaves the note alone. -/
theorem entries_apart (f : Facts x t n k) {ids} {es : List Entities.Entry} (divides : Entities.Divides (Named.store t.job ids) es)
    (fresh : ∀ e ∈ es, e.serial ≠ noteId n) : ∀ e ∈ es, e.owner ≠ noteId n ∧ e.id ≠ noteId n := by
  intro e me
  have own : e.owner ≠ noteId n := by
    obtain ⟨p,mp,eq,able,_⟩ := (divides.2.1 e me).2
    rw [store_parts] at mp
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mp
    rw [eq,stored_id]
    intro same
    rw [stored_note f mq same,(f.holder q (List.mem_append_left _ mq) same).single] at able
    cases able
  refine ⟨own,?_⟩
  unfold Entities.Entry.id
  split
  · exact own
  · exact fresh e me

theorem moved (r : Resolve) (es : List Entities.Entry) (y : Site) :
    ((∃ e ∈ es, e.owner = y.owner ∧ (Entities.move r es y).owner = e.id) ∨ (Entities.move r es y).owner = y.owner) ∧
      ((∀ e ∈ es, e.owner ≠ y.owner) → y.key = none → Entities.move r es y = y) := by
  unfold Entities.move
  cases found : Entities.find es y.owner y.offset with
  | some e =>
    have mem := List.mem_of_find?_eq_some found
    have good := List.find?_some found
    simp only [Bool.and_eq_true,beq_iff_eq] at good
    exact ⟨.inl ⟨e,mem,good.1,rfl⟩,fun no => absurd good.1 (no e mem)⟩
  | none =>
    cases use : y.key.bind r with
    | none => exact ⟨.inr rfl,fun _ _ => rfl⟩
    | some c =>
      refine ⟨?_,fun _ none_ => by rw [none_] at use; cases use⟩
      cases reached : Entities.destination es y c <;> simp only [reached] <;> exact .inr rfl

/-- The program after its sections were divided. -/
structure Cut (t : Target) (n : Nat) (j : LinkObjects.Job) : Prop where
  blocks : ∀ B ∈ j.source.blocks, Pure t n B
  parts : ∀ p ∈ j.parts, Pure t n p.block
  here : ∀ q ∈ t.job.parts, q.block.id = noteId n → ∃ p ∈ j.parts, p.block.id = noteId n ∧ p.size = q.size

theorem cut (f : Facts x t n k) (same : t.job.source.blocks = t.job.parts.map Part.block)
    (divides : g.entries = [] ∨ Entities.Divides (Named.store t.job g.stored) g.entries)
    (fresh : ∀ e ∈ g.entries, e.serial ≠ noteId n) : Cut t n (g.cut t) := by
  have plain : ∀ q ∈ t.job.parts, Pure t n (Named.stored g.stored q).block := by
    intro q mem y site owner
    rw [stored_owner f _ mem y site] at owner
    exact ⟨q,mem,owner,by rw [stored_note f mem owner]⟩
  unfold Plan.cut Frames.Audit.cut
  split
  · refine ⟨fun B mem => ?_,fun p mem => ?_,fun q mem eq => ?_⟩
    · obtain ⟨q,here,rfl⟩ := store_blocks same _ B mem
      exact plain q here
    · rw [store_parts] at mem
      obtain ⟨q,here,rfl⟩ := List.mem_map.mp mem
      exact plain q here
    · refine ⟨q,?_,eq,rfl⟩
      rw [store_parts]
      exact List.mem_map.mpr ⟨q,mem,stored_note f mem eq⟩
  next some_ =>
  have divides := divides.resolve_left fun h => some_ (by rw [h]; rfl)
  have off := entries_apart f divides fresh
  have each : ∀ p ∈ (Entities.lower (Named.store t.job g.stored) g.entries).parts, Pure t n p.block := by
    intro p mem
    obtain ⟨q',from_,mp⟩ := List.mem_flatMap.mp mem
    rw [store_parts] at from_
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp from_
    -- A site keeps its owner or goes to an entry.
    have keep_ : ∀ y ∈ (Named.stored g.stored q).block.sites, ∀ r, (Entities.move r g.entries y).owner = noteId n → q.block.id = noteId n := by
      intro y site r owner
      rcases (moved r g.entries y).1 with ⟨e,me,_,eq⟩ | eq
      · exact absurd (eq.symm.trans owner) (off e me).2
      · exact (stored_owner f _ mq y site).symm.trans (eq.symm.trans owner)
    unfold Entities.parts at mp
    dsimp only at mp
    split at mp
    · obtain rfl := List.mem_singleton.mp mp
      intro y site owner
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp site
      have eq := keep_ a ma _ owner
      refine ⟨q,mq,eq,?_⟩
      have hold := f.holder q (List.mem_append_left _ mq) eq
      dsimp only
      rw [stored_note f mq eq]
      refine (List.map_congr_left fun a ma => ?_).trans (List.map_id _)
      refine (moved _ _ a).2 (fun e me => ?_) ?_
      · rw [f.owners q (List.mem_append_left _ mq) a ma,eq]
        exact (off e me).1
      · obtain ⟨_,_,rfl⟩ := hold.sites a ma
        rfl
    · obtain ⟨e,me,rfl⟩ := List.mem_map.mp mp
      intro y site owner
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take site))
      have eq := keep_ a ma _ owner
      obtain ⟨me,own⟩ := List.mem_filter.mp me
      rw [beq_iff_eq,stored_id,eq] at own
      exact absurd own (off e me).1
  refine ⟨fun B mem => ?_,each,fun q mem eq => ?_⟩
  · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
    exact each p mp
  · have single (r) : ∃ u ∈ Entities.parts r g.entries q, u.block.id = noteId n ∧ u.size = q.size := by
      unfold Entities.parts
      dsimp only
      rw [ite_eq_left]
      · exact ⟨_,List.mem_singleton_self _,eq,rfl⟩
      · rw [List.isEmpty_iff,List.filter_eq_nil_iff]
        intro e me
        rw [beq_iff_eq,eq]
        exact (off e me).1
    obtain ⟨u,mu,facts_⟩ := single (oracle (Named.store t.job g.stored).source.input)
    refine ⟨u,List.mem_flatMap.mpr ⟨q,?_,mu⟩,facts_⟩
    rw [store_parts]
    exact List.mem_map.mpr ⟨q,mem,stored_note f mem eq⟩

/-- The final fields of the note are its bytes. -/
theorem fields (f : Facts x t n k) (c : Cut t n (g.cut t)) (block : Tls.Audit.Template) (r : Resolve) :
    ∀ y ∈ sites (g.code t block).source r, y.owner = noteId n → ∃ q ∈ t.job.parts, q.block.id = noteId n ∧ y ∈ q.block.sites := by
  intro y mem owner
  obtain ⟨B,mb,site⟩ := List.mem_flatMap.mp mem
  have mb := (List.mem_filter.mp (List.mem_filter.mp mb).1).1
  have pure_ {B : Block} {y : Site} (h : Pure t n B) (site : y ∈ B.sites) (owner : y.owner = noteId n) :
      ∃ q ∈ t.job.parts, q.block.id = noteId n ∧ y ∈ q.block.sites := by
    obtain ⟨q,mq,eq,same⟩ := h y site owner
    exact ⟨q,mq,eq,same ▸ site⟩
  unfold Plan.code at mb
  split at mb
  · exact pure_ (c.blocks B mb) site owner
  · obtain ⟨p',mp,rfl⟩ := List.mem_map.mp mb
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mp
    dsimp only at site
    obtain ⟨h,same,keeps⟩ := (relowers_tls _ _).sites p.block
    rw [same] at site
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp site
    obtain ⟨q,mq,eq,mz⟩ := pure_ (y := z) (c.parts p inside) mz ((keeps z).1.symm.trans owner)
    refine ⟨q,mq,eq,?_⟩
    rw [(keeps z).2.2.2.2.2]
    · exact mz
    · obtain ⟨_,_,rfl⟩ := (f.holder q (List.mem_append_left _ mq) eq).sites z mz
      rfl

/-- One byte of the note is in the file. -/
theorem holds_byte {l : Layout} {r : Resolve} {b : ByteArray} {id i v start : Nat} (at_ : (atId l id).file = start)
    (byte : Relr.Elf.bytes b (start + i) = v) (small : v < 256) :
    LinkLayout.Holds (Relr.Elf.bytes b) (place l r ⟨id,i,.literal,none,(v : Nat),false⟩) := by
  have left : (place l r ⟨id,i,.literal,none,(v : Nat),false⟩).write.bytes = [v] := by
    simp [place,LinkLayout.Field.write,LinkLayout.Field.expression,LinkLayout.Field.base,LinkLayout.Field.width,
      LinkLayout.Kind.form,LinkLayout.Form.width,LinkLayout.Form.bits,Relr.FileHistory.word,Relr.order,Relr.octets]
    omega
  unfold LinkLayout.Holds
  rw [left]
  simp [place,at_,LinkLayout.Field.width,LinkLayout.Kind.form,LinkLayout.Form.width,Relr.Store.read,byte]

theorem note_byte {l : Layout} {r : Resolve} {b note : ByteArray} {id i start : Nat} (at_ : (atId l id).file = start)
    (byte : b.data[start + i]? = note.data[i]?) (lt : i < note.size) :
    LinkLayout.Holds (Relr.Elf.bytes b) (place l r ⟨id,i,.literal,none,(Relr.Elf.bytes note i : Nat),false⟩) := by
  obtain ⟨big,is⟩ := Array.getElem?_eq_some_iff.mp (byte.trans (Array.getElem?_eq_getElem lt))
  have value : Relr.Elf.bytes note i = (note.data[i]).toNat := by
    unfold Relr.Elf.bytes
    rw [dite_eq_left lt]
    rfl
  rw [value]
  refine holds_byte at_ ?_ (UInt8.toNat_lt _)
  unfold Relr.Elf.bytes
  rw [dite_eq_left (show start + i < b.size from big)]
  exact congrArg UInt8.toNat is

/-- What the note needs from Bald's own tables. -/
structure Known (x : Settings) (s : BaldStage.Sections) (w : Work) : Prop where
  /-- A section of an input has a 32-bit number. -/
  small : ∀ file sec p, s.placements file sec = some p → sec < 2 ^ 32
  /-- The note has room for an ID of the size that the options ask for. -/
  asked : ∀ id, x.finish.buildId = some id → ∃ v, w.notes.build_id = some v ∧ v.value.val = id.size ∧
    s.note = some (NoteBytes.number v.section)

/-- The bytes that Bald writes are the note that the reference links. -/
theorem noted {s : Stages σ} {files args d xs raw m p sizes o a t g} (h : Placed s files args d xs raw m p sizes o a t g) {w : Work}
    (known : Known p.settings o w) (b : ByteArray) (there : Note w a b) (block) : Noted m (g.code t block) (g.layout a t) b := by
  intro n some_ y mem owner
  obtain ⟨k,f⟩ := facts h.planned.knows some_
  have same := blocks (script h.understood.asks) h.planned.knows.selects
  have merged := h.planned.merged
  have fresh : ∀ e ∈ g.entries, e.serial ≠ noteId n := fun e me => merged.fresh e me n some_
  have c := cut f same merged.divides fresh
  obtain ⟨q,mq,eq,site⟩ := fields f c block _ y mem owner
  have hold := f.holder q (List.mem_append_left _ mq) eq
  obtain ⟨i,lt,rfl⟩ := hold.sites y site
  obtain ⟨u,mu,uid,size⟩ := c.here q mq eq
  have mu : u ∈ g.parts t := List.mem_append_left _ mu
  obtain ⟨⟨id,build,rfl⟩,_⟩ := f.id, trivial
  obtain ⟨v,v_,vs,sec_⟩ := known.asked id build
  have undivided : ¬g.divided u.block.id := by
    rintro ⟨e,me,own⟩
    rcases merged.divides with none_ | divides
    · rw [none_] at me; cases me
    · exact (entries_apart f divides fresh e me).2 (own.trans uid)
  -- The note lies at the start of its section.
  have place_ : g.place (noteId n) = (NoteBytes.number v.section,0) := by
    have spot := h.planned.arranged.spots u mu undivided
    rw [uid] at spot
    generalize named : noteId n = N at spot
    generalize g.place N = at_ at spot
    cases spot with
    | @whole file sec _ _ small pl _ =>
      have := known.small _ _ _ pl
      exfalso
      obtain ⟨_,_,_,_,_,_,same_,_⟩ := h.planned.knows.world
      have := same_.small file sec this
      have in_ : n ∈ m.slots := by
        unfold noteId Match.section LinkIndex.stride at named
        have : m.slots.getD file 0 = n := by omega
        rw [← this,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem small]
        exact List.getElem_mem _
      have := (List.nodup_append.mp same_.distinct).2.2 n in_ n (by simp [some_])
      exact this rfl
    | entry me => exact absurd ⟨_,me,named.symm.trans uid.symm⟩ undivided
    | common _ _ _ win => exact absurd named.symm (f.unnamed _ _ win)
    | note some' sec' =>
      rw [sec_] at sec'
      cases sec'
      rfl
  obtain ⟨r,room_⟩ := room h.planned.arranged merged h.addressed mu
  have at_ := (at_part (a := a) merged mu).trans room_.base
  have out := room_.here
  have inside := room_.inside
  rw [uid,place_] at at_ out inside
  have small : i < r.size.val := by simp only at inside; omega
  have byte := there v v_ r out i small
  have lt : i < (LinkFinish.idNote id.size).size := hold.size ▸ lt
  rw [vs,← idNote_byte _ _ lt] at byte
  have pos : u.size ≠ 0 := by omega
  have at_ : (atId (g.layout a t) (noteId n)).file = r.offset.val := by
    rw [at_]
    simp only [coordinate,ite_eq_right pos,Nat.add_zero]
  exact note_byte at_ byte lt

#print axioms noted
end HeaderNote
