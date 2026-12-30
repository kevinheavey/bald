import MachoPointerPairs
import MachoPointerAddend
import WideInts
import MachoLinkBaldSites

/-! That Bald's relocations stand for the claim's pointers (`Same`), from what reading, cutting and layout say. See clanker-docs/macho-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_macho_link_util
open bald_macho_read.pairs (PairedRelocation)
open MachoPointerFound MachoPointerSpots MachoPointerRows MachoPointerStage MachoPointerPairs
open MachoPointerNeeds (record rowOf nameOf Named)
open MachoRelocPairs (Says row second)
open MachoLink (Fixup)
open MachoLink.Meaning (Link Seen Image)
open MachoLink.Bald (Selected shares Stands Site InCut Cuts InImage Held Parts order Shaped debug)
namespace MachoPointerSame
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Object `o` of Bald stands for file `f` of the link: what reading and cutting say of it. -/
structure Stood (input : PointerInputs) (x : Selected) (l : Link) (o : Std.Usize) (obj : bald_macho_input.MachoObject) (file : Nat) (h : Held) (allowed : Nat → Nat → Prop) (c : Parts)
    (f : MachoLink.ObjectFile) : Prop where
  object : input.objects.val[o.val]? = some obj
  chosen : x.object file = some o.val
  cuts : Cuts l file h allowed c f
  arch : c.held.arch = l.job.arch
  cpu : obj.cputype = MachoRelocPairs.cputype l.job.arch
  /-- Bald has a section for each piece, with these relocations and bytes. -/
  records : ∀ n : Nat, c.held.records[n]? = (obj.sections.val[n]?).map fun s => s.relocs.val.map row
  shaped : ∀ (n : Nat) s sec, c.held.sections[n]? = some s → obj.sections.val[n]? = some sec → ∀ r ∈ sec.relocs.val, Shaped l.job.arch s.size (row r) ∧ 0 ≤ r.r_address.val
  bytes : ∀ (n : Nat) s sec, c.held.sections[n]? = some s → obj.sections.val[n]? = some sec → MachoLink.Read.zeroFilled s.flags = false →
    ∃ d, bald_macho_input.MachoObject.section_bytes obj sec = ok d ∧ LinkBytes.bytes d.val = s.data
  flags : ∀ (n : Nat) s sec, c.held.sections[n]? = some s → obj.sections.val[n]? = some sec → sec.flags.val = s.flags
  /-- A row of the symbol table is what the tables of names say of it. -/
  named : ∀ (n : Std.U32) r, c.held.rows[n.val]? = some r → r.stab = false → ∃ y s, r = rowOf s y ∧ Named input x (shares l) l.job.resolved.follow o n obj y s

/-- The numbers of symbols and sections in the relocations of an object. -/
def numbers (c : Parts) : MachoLink.Reloc.Numbering := ⟨fun k => ((MachoLink.Read.numbering c.held.rows 0).toArray)[k]?.join,c.held.sections.length⟩

variable {input : PointerInputs} {x : Selected} {l : Link} {s : Seen} {im : Image} {places : Nat → MachoLink.Piece × Nat × Fixup → Prop} {o : Std.Usize} {obj : bald_macho_input.MachoObject} {file : Nat}
  {h : Held} {allowed : Nat → Nat → Prop} {c : Parts} {f : MachoLink.ObjectFile}

/-- **A section of Bald and its fixups**, if it is in the image. -/
theorem source_of (stood : Stood input x l o obj file h allowed c f) {n : Std.Usize} {rs fs} (recs : c.held.records[n.val]? = some rs)
    (join : MachoLink.Bald.joined c.held.arch c.held.target none (rs.map MachoLink.Bald.raw) = .ok fs) {start st} (there : pointer_section input o n = ok (some (start,st)))
    (owned : owns_fixups input.out_sections input.placements o n = ok true) :
    ∃ sec sz, obj.sections.val[n.val]? = some sec ∧ rs = sec.relocs.val.map row ∧ Source input l.job.arch (numbers c) sz o n obj sec start fs := by
  have at_ := stood.records n.val
  rw [recs] at at_
  obtain ⟨sec,part,rfl⟩ := Option.map_eq_some_iff.mp at_.symm
  have many : n.val < c.held.sections.length := by rw [← stood.cuts.cut.records]; exact (List.getElem?_eq_some_iff.mp recs).1
  have s_ : c.held.sections[n.val]? = some _ := List.getElem?_eq_getElem many
  refine ⟨sec,(c.held.sections[n.val]'many).size,part,rfl,⟨stood.object,part,stood.cpu,?_,⟨st,there⟩,owned⟩⟩
  rw [stood.arch] at join
  unfold Held.target at join
  have := MachoLink.Bald.fold_records (size := (c.held.sections[n.val]'many).size) .nothing (fun r m => by
    obtain ⟨r',m',rfl⟩ := List.mem_map.mp m
    exact (stood.shaped n.val _ sec s_ part r' m').1) join
  unfold numbers
  simpa using this


theorem offset_is {n : MachoLink.Reloc.Numbering} {relocs} {p : PairedRelocation} {w : Fixup} (told : Says n relocs p w) : w.offset = p.reloc.r_address.val.toNat := by
  obtain ⟨_,t,_,is⟩ := told
  split at is
  · rw [is]; rfl
  · obtain ⟨_,_,is⟩ := is; rw [is]; rfl
  · cases is

/-- What a whole fixup says of its relocation. -/
theorem told_whole {n : MachoLink.Reloc.Numbering} {relocs} {p : PairedRelocation} {w : Fixup} (told : Says n relocs p w) (whole : Whole w) :
    n.target (row p.reloc) = .ok w.target ∧ w.addend = MachoRelocPairs.addend p ∧ (record p.reloc).length = 3 := by
  obtain ⟨_,t,named,is⟩ := told
  obtain ⟨_,width,minus⟩ := whole
  split at is
  · rw [is] at width ⊢
    exact ⟨named,rfl,Nat.pow_right_injective (Nat.le_refl 2) (width : 2^_ = 2^3)⟩
  · obtain ⟨_,_,is⟩ := is; rw [is] at minus; cases minus
  · cases is

theorem whole_of {i k s0 t a b n fs v w q} (cut : InCut l i file q c f k s0 t a b n fs v w) (code : q.kind.code = 0) (width : q.kind.width = 8) (minus : q.kind.minus = none) :
    Whole w ∧ w.kind.code = 0 := by
  have same := cut.same
  rw [cut.from_] at code width minus
  refine ⟨⟨.inl (same.code.trans code),same.width.trans width,?_⟩,same.code.trans code⟩
  have := same.minus
  rw [show v.kind.minus = none from minus] at this
  cases e : w.kind.minus with
  | none => rfl
  | some t => rw [e] at this; exact this.elim

/-- **The relocation for a pointer of the claim.** -/
theorem found_in (stood : Stood input x l o obj file h allowed c f) (made : MachoLink.Pieces.make l.job.resolved = .ok l.pieces) (plain : l.job.arch ≠ .arm64e)
    (wide : ∀ f ∈ l.job.resolved.files.toList, ∀ s ∈ f.sections.toList, ∀ y ∈ s.fixups.toList, 0 < y.kind.width)
    {z q y stored} (site : Site l s im places z file q y stored)
    (lies : ∀ i k sec t a b n fs v w, InCut l i file q c f k sec t a b n fs v w → ∃ (n' : Std.Usize) (start : Std.U64) (st : _), n'.val = n ∧ pointer_section input o n' = ok (some (start,st)) ∧
        owns_fixups input.out_sections input.placements o n' = ok true ∧ z = start.val+w.offset) :
    ∃ i k sec0 t a b n fs v w sec start j p, InCut l i file q c f k sec0 t a b n.val fs v w ∧ Place input o n j obj sec start p ∧ second p = false ∧ spotOf start p = z ∧
      Says (numbers c) (alloc.vec.Vec.deref sec.relocs) p w := by
  obtain ⟨i,p0,here_,own,mem,_,_⟩ := MachoLink.Bald.site_piece site
  obtain ⟨k,sec0,t,a,b,n,fs,v,w,cut⟩ := MachoLink.Bald.piece_cut stood.cuts made wide here_ own mem
  obtain ⟨n,start,st,rfl,there,owned,at_⟩ := lies _ _ _ _ _ _ _ _ _ _ cut
  obtain ⟨rs,recs,join⟩ := cut.records
  obtain ⟨sec,sz,part,_,src⟩ := source_of stood recs join there owned
  obtain ⟨_,_,_,run,_⟩ := site.run
  obtain ⟨_,code,width,minus,_⟩ := MachoLink.Bald.pointer_is plain run
  have whole := (whole_of cut code width minus).1
  obtain ⟨j,p,place,first,told⟩ := finds src cut.mem whole
  refine ⟨i,k,sec0,t,a,b,n,fs,v,w,sec,start,j,p,cut,place,first,?_,told⟩
  rw [at_,offset_is told]

/-- What a row says of the claim's target: a section has none, and a symbol has its own. -/
def Points (x : Selected) (l : Link) (file : Nat) (target : Option MachoLink.Read.Row) : MachoLink.Target → Prop
  | .section_ _ => target = none
  | .symbol i => ∃ r, target = some r ∧ Stands x l file i r

/-- **The target**: Bald's relocation names the symbol that the claim's fixup does. -/
theorem target_in (stood : Stood input x l o obj file h allowed c f) (local_ : ∀ r ∈ c.held.rows, r.stab = false → r.external = false → r.kind = 2 ∨ r.kind = 0xe)
    (global : ∀ (i : Nat) s, f.symbols[i]? = some s → s.external = true → l.job.resolved.referent file i = .global (l.job.resolved.follow s.name))
    {pieces : List (List MachoLink.Bald.Piece)} {wanted : Int → Prop} {r : Info} {t u : MachoLink.Target}
    (kept : ∀ (i : Nat) s, u = .symbol i → f.symbols[i]? = some s → s.external = true → ¬ x.dropped s.name) (named : (numbers c).target (row r) = .ok t) (same : MachoLink.Bald.Same f pieces wanted t u) :
    ∃ target, Target input x (shares l) l.job.resolved.follow o obj r target ∧ Points x l file target u := by
  unfold MachoLink.Reloc.Numbering.target at named
  cases e : (row r).external with
  | false =>
    rw [e] at named
    simp only [Bool.false_eq_true,ite_false] at named
    split at named
    · cases named
      cases u with
      | symbol i => exact same.elim
      | section_ n => exact ⟨none,e,rfl⟩
    · cases named
  | true =>
    rw [e,ite_eq_left rfl] at named
    split at named
    swap; · cases named
    rename_i i number
    cases named
    cases u with
    | section_ n => exact same.elim
    | symbol j =>
      obtain rfl : i = j := same
      unfold numbers at number
      simp only [stood.cuts.cut.rows] at number
      obtain ⟨r0,s0,row_,plain,sym,read⟩ := MachoLink.Bald.row_symbol stood.cuts.means number
      obtain ⟨name_,_,ext,_⟩ := MachoLink.Read.readSymbol_is read
      obtain ⟨num,is,num_⟩ := MachoPointerNeeds.number_is r
      have row' : c.held.rows[num.val]? = some r0 := by rw [stood.cuts.cut.rows,num_]; exact row_
      obtain ⟨y,label,rfl,known⟩ := stood.named num r0 row' plain
      refine ⟨some (rowOf label y),⟨e,num,y,label,is,known,rfl⟩,rowOf label y,rfl,⟨f,s0,stood.cuts.file,sym,read⟩,
        local_ _ (List.mem_of_getElem? row') plain,⟨_,stood.chosen⟩,fun x => ?_,fun x => ?_⟩
      · rw [← name_]; exact global i s0 sym (ext.trans x)
      · rw [← name_]; exact kept i s0 rfl sym (ext.trans x)

/-- An address in this image isn't signed, unless its type says so. -/
theorem unsigned {sec : bald_macho_input.MachoSection} {r : Info} (code : (record r).code = 0) : auth_and_addend obj sec r = ok (.Ok none) := by
  obtain ⟨t,type,vt⟩ := type_is r
  have no : (t != bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER) = true := by
    have eleven : bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER.val = 11 := by simp [bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER]
    rw [bne_iff_ne]; intro e
    rw [e,eleven,code] at vt; cases vt
  unfold auth_and_addend
  simp only [type,bind_ok,no,ite_true]

/-- **The addend** is what the field held, and what a relocation before it says. -/
theorem addend_in (stood : Stood input x l o obj file h allowed c f) {q : Fixup} {i k s0 t a b fs v w} {n : Std.Usize} (cut : InCut l i file q c f k s0 t a b n.val fs v w)
    {sec : bald_macho_input.MachoSection} (part : obj.sections.val[n.val]? = some sec) {p : PairedRelocation} (mem : p.reloc ∈ sec.relocs.val) (code : (record p.reloc).code = 0)
    (length : (record p.reloc).length = 3) (offset : w.offset = p.reloc.r_address.val.toNat) (adds : w.addend = MachoRelocPairs.addend p)
    {p0 : MachoLink.Piece} (here_ : l.pieces.all[i]? = some p0) {stored : Nat} (got : CoreLink.field p0.data q.offset 8 = .ok stored)
    (small : -2^63 ≤ (BitVec.ofNat 64 stored).toInt+q.addend ∧ (BitVec.ofNat 64 stored).toInt+q.addend < 2^63) {signing e}
    (auth : auth_and_addend obj sec p.reloc = ok (.Ok signing)) (run : bind_addend obj sec p signing = ok (.Ok e)) : e.val = (BitVec.ofNat 64 stored).toInt+q.addend := by
  cases ParFold.same ((unsigned code).symm.trans auth)
  have many : n.val < c.held.sections.length := by
    rw [← stood.cuts.cut.records]
    have := stood.records n.val
    rw [part] at this
    exact (List.getElem?_eq_some_iff.mp this).1
  have held : c.held.sections[n.val]? = some _ := List.getElem?_eq_getElem many
  obtain ⟨shape,positive⟩ := stood.shaped _ _ _ held part _ mem
  have fits : w.offset+8 ≤ (c.held.sections[n.val]'many).size := by
    unfold Shaped at shape
    rw [ite_eq_right (by rw [show (row p.reloc).code = 0 from code]; simp [MachoLink.Reloc.ADDEND])] at shape
    unfold MachoLink.Reloc.check at shape
    split at shape
    · obtain ⟨_,_,shape⟩ := CoreLink.bind_ok.mp shape
      obtain ⟨_,_,shape⟩ := CoreLink.bind_ok.mp shape
      obtain ⟨_,_,shape⟩ := CoreLink.bind_ok.mp shape
      have := CoreLink.require_ok.mp shape
      rw [show (row p.reloc).length = 3 from length] at this
      rw [offset]
      exact (by simpa using this : (row p.reloc).offset+8 ≤ _)
    · cases shape
  obtain ⟨some_,field⟩ := MachoLink.Bald.stored_cut stood.cuts cut held fits here_ got
  obtain ⟨d,whole,data⟩ := stood.bytes _ _ _ held part some_
  obtain ⟨wide,width,vw⟩ := width_is p.reloc
  obtain rfl : wide = 8#usize := UScalar.eq_of_val_eq (by rw [vw,length]; rfl)
  unfold bind_addend at run
  obtain ⟨r1,number,run⟩ := PartialLoop.bound run
  obtain ⟨v,rfl,run⟩ := tried run (fun _ h => by obtain ⟨_,_,h⟩ := PartialLoop.bound h; cases ParFold.same h)
  have value := MachoPointerAddend.stored_is whole width positive (by rw [data,← offset]; exact field) number
  obtain ⟨more,plus,more_⟩ : ∃ m, bald_macho_link_util.bald_macho_read.pairs.PairedRelocation.addend p = ok m ∧ m.val = MachoRelocPairs.addend p := by
    unfold bald_macho_link_util.bald_macho_read.pairs.PairedRelocation.addend MachoRelocPairs.addend
    cases p.explicit_addend with
    | none => exact ⟨_,rfl,rfl⟩
    | some e => exact ⟨_,rfl,rfl⟩
  obtain ⟨_,b,run⟩ := PartialLoop.bound run
  cases ParFold.same b
  dsimp only at run
  rw [plus,bind_ok] at run
  obtain ⟨_,b,run⟩ := PartialLoop.bound run
  cases ParFold.same b
  cases ParFold.same run
  have q_ : q.addend = MachoRelocPairs.addend p := by rw [cut.from_,← adds]; exact cut.same.addend.symm
  obtain ⟨z,_,wraps,vz⟩ := WideInts.plus64 v more rfl rfl (by rw [value,more_,← q_]; exact small)
  rw [q_,← value,← more_]
  exact (congrArg IScalar.val wraps).trans vz

/-- What selection and the claim say of the pointers of a link. -/
structure Sound (x : Selected) (l : Link) (s : Seen) (im : Image) (places : Nat → MachoLink.Piece × Nat × Fixup → Prop) (file : Nat) (c : Parts) (f : MachoLink.ObjectFile) : Prop where
  /-- What only its own file sees is defined there. -/
  local_ : ∀ r ∈ c.held.rows, r.stab = false → r.external = false → r.kind = 2 ∨ r.kind = 0xe
  global : ∀ (i : Nat) y, f.symbols[i]? = some y → y.external = true → l.job.resolved.referent file i = .global (l.job.resolved.follow y.name)
  kept : ∀ (i : Nat) (p : MachoLink.Piece), l.pieces.all[i]? = some p → p.file = some file → InImage im places i file p → ∀ q ∈ p.fixups.toList, ∀ j s, q.target = .symbol j → f.symbols[j]? = some s →
    s.external = true → ¬ x.dropped s.name
  /-- The sum fits into the field. -/
  small : ∀ z q y stored, Site l s im places z file q y stored → -2^63 ≤ (BitVec.ofNat 64 stored).toInt+q.addend ∧ (BitVec.ofNat 64 stored).toInt+q.addend < 2^63
  /-- dyld only fills in the first word of a variable's descriptor, with a function of its own. -/
  threads : ∀ (i : Nat) (p : MachoLink.Piece), l.pieces.all[i]? = some p → p.file = some file → p.flags%256 = 0x13 → ∀ z q y stored, Site l s im places z file q y stored → q ∈ p.fixups.toList →
    ∃ j u, q.target = .symbol j ∧ l.job.resolved.home (l.job.resolved.referent file j) = .outside u

/-- **What Bald's relocation says is what the claim's pointer asks for.** -/
theorem read_in (stood : Stood input x l o obj file h allowed c f) (fits : x.Fits l) (plain : l.job.arch ≠ .arm64e)
    (sound : Sound x l s im places file c f) {z q y stored} (site : Site l s im places z file q y stored) {i : Nat} {p0 : MachoLink.Piece} (here_ : l.pieces.all[i]? = some p0)
    (own : p0.file = some file) (mem : q ∈ p0.fixups.toList) (got : CoreLink.field p0.data q.offset 8 = .ok stored) (used : InImage im places i file p0) {k s0 t a b fs v w} {n : Std.Usize} (cut : InCut l i file q c f k s0 t a b n.val fs v w)
    {sec start j} {p : PairedRelocation} (place : Place input o n j obj sec start p) (told : Says (numbers c) (alloc.vec.Vec.deref sec.relocs) p w)
    : Read input x l o obj sec start p file q stored := by
  obtain ⟨_,_,_,run,_⟩ := site.run
  obtain ⟨_,code,width,minus,_⟩ := MachoLink.Bald.pointer_is plain run
  have whole := whole_of cut code width minus
  obtain ⟨named,adds,length⟩ := told_whole told whole.1
  have q_ := cut.from_
  have leads : q.target = v.target := by rw [q_]; rfl
  obtain ⟨target,names,is⟩ := target_in stood sound.local_ sound.global (fun i s e => sound.kept _ _ here_ own used _ mem i s (leads.trans e)) named cut.same.target
  have kinds : (record p.reloc).code = 0 := by
    obtain ⟨_,_,_,is⟩ := told
    split at is
    · rw [is] at whole; exact whole.2
    · obtain ⟨_,_,is⟩ := is; rw [is] at whole; cases whole.1.2.2
    · cases is
  rw [← leads] at is
  refine ⟨⟨target,names,by cases e : q.target <;> rw [e] at is <;> exact is,fun desc => ?_⟩,by rw [stood.cpu]; exact not_arm _,fun signing e auth run => ?_⟩
  · have thread : p0.flags%256 = 0x13 := by
      cases here_.symm.trans cut.piece
      have many : n.val < c.held.sections.length := by rw [← stood.cuts.cut.records]; obtain ⟨_,recs,_⟩ := cut.records; exact (List.getElem?_eq_some_iff.mp recs).1
      have held : c.held.sections[n.val]? = some _ := List.getElem?_eq_getElem many
      show s0.flags%256 = 0x13
      rw [← MachoLink.Bald.flags_cut stood.cuts cut held,← stood.flags _ _ _ held place.part]
      have := of_decide_eq_true (ParFold.same ((show holds_descriptors sec = ok (decide ((sec.flags &&& bald_macho_types.SECTION_TYPE) = bald_macho_types.S_THREAD_LOCAL_VARIABLES)) from
        (Straight.pass rfl _).trans rfl).symm.trans desc))
      have := congrArg UScalar.val this
      rw [UScalar.val_and] at this
      simp only [bald_macho_types.SECTION_TYPE,bald_macho_types.S_THREAD_LOCAL_VARIABLES] at this
      rw [show (255#u32 : Std.U32).val = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at this
      exact this
    obtain ⟨j,u,sym,out⟩ := sound.threads _ _ here_ own thread _ _ _ _ site mem
    rw [sym] at is
    obtain ⟨r,rfl,stands⟩ := is
    obtain ⟨pf,s1,file_,at_,read⟩ := stands.symbol
    cases stood.cuts.file.symm.trans file_
    obtain ⟨name_,_,ext,_,_,abs_,ins,_⟩ := MachoLink.Read.readSymbol_is read
    have external : r.external = true := by
      cases e : r.external with
      | true => rfl
      | false =>
        exfalso
        have at_' : ((l.job.resolved.files[file]?).bind (·.symbols[j]?)) = some s1 := by
          rw [show l.job.resolved.files[file]? = some f from stood.cuts.file]; exact at_
        have mine : l.job.resolved.referent file j = .own file j := by
          unfold MachoLink.Resolved.referent
          rw [at_']
          dsimp only
          rcases stands.local_ e with kind | kind
          · rw [abs_.mp kind]
            dsimp only
            rw [show s1.external = false from ext.trans e]; rfl
          · obtain ⟨m,loc⟩ := ins.mp kind
            rw [loc]
            dsimp only
            rw [show s1.external = false from ext.trans e]; rfl
        rw [mine] at out
        unfold MachoLink.Resolved.home at out
        dsimp only at out
        rw [at_'] at out
        dsimp only at out
        unfold MachoLink.Resolved.symbolHome at out
        split at out <;> cases out
    have := fits.names file o.val f j s1 stood.chosen stood.cuts.file at_ (ext.trans external) (by rw [out]; nofun)
    rcases this with gone | ⟨sense,at_name,is⟩
    · exact absurd gone (sound.kept _ _ here_ own used _ mem j s1 sym at_ (ext.trans external))
    · rw [out] at is
      cases sense with
      | import_ g => exact ⟨r,g,rfl,external,by rw [← name_]; exact at_name⟩
      | place _ _ => obtain ⟨_,_,_,e⟩ := is; cases e
      | number _ => cases is
      | common _ => cases is
      | header => cases is
      | selector _ => obtain ⟨_,_,_,_,e,_⟩ := is; cases e
  · have rel : p.reloc ∈ sec.relocs.val := by
      have := List.mem_of_getElem? told.1
      simpa [alloc.vec.Vec.deref] using this
    have := addend_in stood cut place.part rel kinds length (offset_is told) adds here_ got (sound.small _ _ _ _ site) auth run
    rw [this]
    simp [MachoLink.Reloc.implicit]

/-- Section `n` of object `o` is in the image from `start` on. -/
def There (input : PointerInputs) (o n : Std.Usize) (start : Std.U64) : Prop :=
  (∃ st, pointer_section input o n = ok (some (start,st))) ∧ owns_fixups input.out_sections input.placements o n = ok true

/-- What Bald has of an object: its file in the link, and the cut sections. -/
structure Known where
  file : Nat
  cut : Parts
  read : MachoLink.ObjectFile

/-- **What layout says of the sections**, for objects that are read as `known` says. -/
structure Lies (input : PointerInputs) (x : Selected) (l : Link) (s : Seen) (im : Image) (places : Nat → MachoLink.Piece × Nat × Fixup → Prop) (known : Std.Usize → Known) : Prop where
  objects : ∀ (o : Std.Usize) obj, input.objects.val[o.val]? = some obj → ∃ h allowed, Stood input x l o obj (known o).file h allowed (known o).cut (known o).read ∧
    Sound x l s im places (known o).file (known o).cut (known o).read
  /-- Where a pointer of the claim is, Bald has the section with it. Of equal constants in several objects the image has one, and the others ask for the same there. -/
  found : ∀ z file q y stored, Site l s im places z file q y stored → (x.object file).isSome = true → ∃ (o : Std.Usize) (obj : _) (q' : Fixup) (y' : _) (stored' : Nat), input.objects.val[o.val]? = some obj ∧
    Site l s im places z (known o).file q' y' stored' ∧ order l (known o).file stored' q' = order l file stored q ∧ Inside input.data_segments.val z ∧
      ∀ i k sec t a b n fs v w, InCut l i (known o).file q' (known o).cut (known o).read k sec t a b n fs v w →
        ∃ (n' : Std.Usize) (start : Std.U64), n'.val = n ∧ There input o n' start ∧ z = start.val+w.offset
  /-- And where Bald has a section, the pieces of the claim are. -/
  back : ∀ (o : Std.Usize) obj, input.objects.val[o.val]? = some obj → ∀ n start, There input o n start → ∃ (k : Nat) (sec : MachoLink.Section) (ps : List MachoLink.Bald.Piece) (a b m : Nat),
    (known o).read.sections[k]? = some sec ∧ ¬debug sec ∧ (known o).cut.pieces[k]? = some ps ∧ (a,b,n.val) ∈ ps ∧ ((l.pieces.first[(known o).file]?).bind (·[k]?)).join = some m ∧
      ∀ (i : Nat) (t : MachoLink.Atom) (y : Fixup), l.pieces.all[i]? = some (.ofAtom (known o).file k sec t) → y ∈ sec.fixups.toList → t.start ≤ y.offset → y.offset < t.start+t.size → a ≤ y.offset → y.offset < b →
        (∃ z, im.at i = some z ∧ z+(y.offset-t.start) = start.val+(y.offset-a)) ∨
          ∃ y' stored, Site l s im places (start.val+(y.offset-a)) (known o).file (MachoLink.Bald.from_ t.start y) y' stored
  /-- No two sections share an address, and no two relocations a field. -/
  apart : ∀ o k j obj sec start p o' k' j' obj' sec' start' p', Place input o k j obj sec start p → Place input o' k' j' obj' sec' start' p' → spotOf start p = spotOf start' p' → (o,k,j) = (o',k',j')
  sized : ∀ o k j obj sec start p, Place input o k j obj sec start p → spotOf start p < 2^64
  /-- Pieces are apart, unless they are equal constants. A pointer that touches one is in it. -/
  whole : ∀ z file q y stored, Site l s im places z file q y stored → ∀ i a, im.at i = some a → a < z+8 → z < a+l.pieces.all[i]!.size → ∃ file q y stored, MachoLink.Bald.Field l s im i z file q y stored

/-- **Each pointer of the claim has its relocation.** -/
theorem finds_all {known : Std.Usize → Known} (lies : Lies input x l s im places known) (fits : x.Fits l) (made : MachoLink.Pieces.make l.job.resolved = .ok l.pieces) (plain : l.job.arch ≠ .arm64e)
    (wide : ∀ f ∈ l.job.resolved.files.toList, ∀ s ∈ f.sections.toList, ∀ y ∈ s.fixups.toList, 0 < y.kind.width) {z q y stored} (site : Site l s im places z file q y stored)
    (some_ : (x.object file).isSome = true) : ∃ file' q' y' stored', Site l s im places z file' q' y' stored' ∧ order l file' stored' q' = order l file stored q ∧
      ∃ o k j obj sec start p, Place input o k j obj sec start p ∧ spotOf start p = z ∧ Inside input.data_segments.val z ∧ Read input x l o obj sec start p file' q' stored' := by
  obtain ⟨o,obj,q',y',stored',object,site',same,inside,at_cut⟩ := lies.found _ _ _ _ _ site some_
  obtain ⟨h,allowed,stood,sound⟩ := lies.objects o obj object
  refine ⟨_,q',y',stored',site',same,?_⟩
  obtain ⟨i,p0,here_,own,mem,got,used⟩ := MachoLink.Bald.site_piece site'
  obtain ⟨k,sec0,t,a,b,n,fs,v,w,cut⟩ := MachoLink.Bald.piece_cut stood.cuts made wide here_ own mem
  obtain ⟨n,start,rfl,⟨⟨st,there⟩,owned⟩,at_⟩ := at_cut _ _ _ _ _ _ _ _ _ _ cut
  obtain ⟨rs,recs,join⟩ := cut.records
  obtain ⟨sec,sz,part,_,src⟩ := source_of stood recs join there owned
  obtain ⟨_,_,_,run,_⟩ := site'.run
  obtain ⟨_,code,width,minus,_⟩ := MachoLink.Bald.pointer_is plain run
  obtain ⟨j,p,place,first,told⟩ := finds src cut.mem (whole_of cut code width minus).1
  exact ⟨o,n,j,obj,sec,start,p,place,by rw [at_,offset_is told],inside,read_in stood fits plain sound site' here_ own mem got used cut place told⟩

/-- What Bald needs for a pointer that it makes a row for: not for a number, and in a descriptor only for another image's name. -/
theorem kinds_in (stood : Stood input x l o obj file h allowed c f) (sound : Sound x l s im places file c f) (fits : x.Fits l) {i : Nat} {p0 : MachoLink.Piece} (here_ : l.pieces.all[i]? = some p0)
    (own : p0.file = some file) (used : InImage im places i file p0) {q : Fixup} (mem : q ∈ p0.fixups.toList) {k : Std.Usize} {sec start} {p : PairedRelocation} {target r}
    (names : Target input x (shares l) l.job.resolved.follow o obj p.reloc target) (points : Points x l file target q.target)
    (present : ∀ i, q.target = .symbol i → l.job.resolved.home (l.job.resolved.referent file i) ≠ .missing) (makes : Makes input o obj sec start p (some r))
    (part : obj.sections.val[k.val]? = some sec) {kk s0 t a b fs v w} (cut : InCut l i file q c f kk s0 t a b k.val fs v w) :
    (∀ i v, q.target = .symbol i → l.job.resolved.home (l.job.resolved.referent file i) ≠ .absolute v) ∧
      (s0.flags%256 = 0x13 → ∃ i u, q.target = .symbol i ∧ l.job.resolved.home (l.job.resolved.referent file i) = .outside u) := by
  obtain ⟨asks,still,needs,stay,rest⟩ := makes
  cases still with
  | true => cases rest
  | false =>
  have asked := asked_is names 0 needs
  -- What a name that others see means.
  have sense : ∀ i r0, target = some r0 → q.target = .symbol i → r0.external = true → ∃ m, x.names r0.name = some m ∧ m.Is x l (l.job.resolved.home (l.job.resolved.referent file i)) := by
    intro i r0 some_ to_ external
    rw [to_] at points
    obtain ⟨_,e,stands⟩ := points
    cases some_.symm.trans e
    obtain ⟨pf,s1,file_,at_,read⟩ := stands.symbol
    cases stood.cuts.file.symm.trans file_
    obtain ⟨name_,_,ext,_⟩ := MachoLink.Read.readSymbol_is read
    rcases fits.names file o.val f i s1 stood.chosen stood.cuts.file at_ (ext.trans external) (present i to_) with gone | h
    · exact absurd gone (sound.kept _ _ here_ own used _ mem i s1 to_ at_ (ext.trans external))
    · rw [← name_]; exact h
  -- Bald makes no row for a number.
  have never : MachoLink.Bald.orderBy x (shares l) l.job.resolved.follow target 0 ≠ none := by
    intro none_
    cases asks with
    | Constant =>
      obtain ⟨_,_,_,spot,_,_,_,_,rest⟩ := rest
      cases spot <;> cases rest
    | Import => obtain ⟨_,_,_,e,_⟩ := asked; rw [none_] at e; cases e
    | Shared => obtain ⟨⟨_,_,_,_,_,_,e⟩,_⟩ := asked; rw [none_] at e; cases e
    | Own => obtain ⟨e,_⟩ := asked; rw [none_] at e; cases e
  constructor
  · intro i v to_ home
    have points' := points
    rw [to_] at points'
    obtain ⟨r0,rfl,stands⟩ := points'
    cases external : r0.external with
    | true =>
      obtain ⟨m,at_name,is⟩ := sense i r0 rfl to_ external
      rw [home] at is
      cases m with
      | number _ => exact never (by simp [MachoLink.Bald.orderBy,external,at_name])
      | place _ _ => obtain ⟨_,_,_,e⟩ := is; cases e
      | import_ _ => obtain ⟨_,e,_⟩ := is; cases e
      | common _ => cases is
      | header => cases is
      | selector _ => obtain ⟨_,_,_,_,e,_⟩ := is; cases e
    | false =>
      obtain ⟨own_,kind⟩ := MachoLink.Bald.stands_own stands external
      rw [own_] at home
      exact never (by simp [MachoLink.Bald.orderBy,external,kind v home])
  · intro thread
    have many : k.val < c.held.sections.length := by rw [← stood.cuts.cut.records]; obtain ⟨_,recs,_⟩ := cut.records; exact (List.getElem?_eq_some_iff.mp recs).1
    have held : c.held.sections[k.val]? = some _ := List.getElem?_eq_getElem many
    have desc : holds_descriptors sec = ok true := by
      refine (Straight.pass rfl _).trans (congrArg ok (decide_eq_true ?_))
      refine UScalar.eq_of_val_eq ?_
      rw [UScalar.val_and]
      simp only [bald_macho_types.SECTION_TYPE,bald_macho_types.S_THREAD_LOCAL_VARIABLES]
      rw [show (255#u32 : Std.U32).val = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,stood.flags _ _ _ held part,MachoLink.Bald.flags_cut stood.cuts cut held]
      exact thread
    unfold stays at stay
    cases asks with
    | Constant => cases ParFold.same stay
    | Shared => rw [desc] at stay; cases ParFold.same stay
    | Own =>
      dsimp only at stay
      split at stay
      · cases ParFold.same stay
      · rw [desc] at stay; cases ParFold.same stay
    | Import n' g =>
      obtain ⟨row0,_,rfl,e,_⟩ := asked
      cases to_ : q.target with
      | section_ m => rw [to_] at points; cases points
      | symbol i =>
        refine ⟨i,?_⟩
        have external : row0.external = true := by
          cases h : row0.external with
          | true => rfl
          | false =>
            unfold MachoLink.Bald.orderBy at e
            simp only [h,Bool.false_eq_true,ite_false] at e
            split at e <;> cases e
        obtain ⟨m,at_name,is⟩ := sense i row0 rfl to_ external
        unfold MachoLink.Bald.orderBy at e
        simp only [external,ite_true,at_name] at e
        cases m with
        | import_ _ => obtain ⟨u,h,_⟩ := is; exact ⟨u,rfl,h⟩
        | number _ => cases e
        | _ => simp only at e; split at e <;> cases e

/-- **And each relocation that Bald takes for a pointer is one of the claim.** -/
theorem comes_from {known : Std.Usize → Known} (lies : Lies input x l s im places known) (fits : x.Fits l) (made : MachoLink.Pieces.make l.job.resolved = .ok l.pieces) (plain : l.job.arch ≠ .arm64e)
    (wide : ∀ f ∈ l.job.resolved.files.toList, ∀ s ∈ f.sections.toList, ∀ y ∈ s.fixups.toList, 0 < y.kind.width) (fields : l.Fields s im) (laid : Laid input)
    {k : Std.Usize} {j sec start} {p : PairedRelocation} {r} (place : Place input o k j obj sec start p) (makes : Makes input o obj sec start p (some r)) :
    ∃ file q y stored, Site l s im places (spotOf start p) file q y stored ∧ (x.object file).isSome = true := by
  obtain ⟨h,allowed,stood,sound⟩ := lies.objects o obj place.object
  generalize kn : known o = K at *
  obtain ⟨file,c,f⟩ := K
  obtain ⟨st,items,there,_,_⟩ := place.there
  obtain ⟨kk,s0,ps,a,b,m,at_s,used,hps,mp,first,lands⟩ := lies.back o obj place.object k start ⟨⟨st,there⟩,place.pointer.2⟩
  rw [kn] at at_s hps first lands
  dsimp only at at_s hps first lands stood sound
  obtain ⟨rs,fs,recs,join,_⟩ := MachoLink.Bald.piece_fixups stood.cuts.cut stood.cuts.means stood.cuts.well at_s used hps mp
  obtain ⟨sec',sz,part,_,src⟩ := source_of stood recs join there place.pointer.2
  cases place.part.symm.trans part
  have narrow : is_narrow obj sec p.reloc = ok false := by
    obtain ⟨asks,still,_,_,rest⟩ := makes
    cases still with
    | true => cases rest
    | false =>
      obtain ⟨_,_,_,_,_,_,narrow,spotted,_⟩ := rest
      obtain ⟨rfl,_⟩ := spot_is laid spotted
      exact narrow
  obtain ⟨_,w,mw,whole,told⟩ := others src place narrow
  obtain ⟨v,mv,lo,hi,same⟩ := MachoLink.Bald.fixup_cut stood.cuts.cut stood.cuts.means stood.cuts.well at_s used hps mp recs join mw
  obtain ⟨i',t,here_,lo',hi',mq⟩ := MachoLink.Bald.fixup_piece made wide stood.cuts.file stood.cuts.well at_s first mv
  have spot : spotOf start p = start.val+(v.offset-a) := by
    have := same.offset
    show start.val+p.reloc.r_address.val.toNat = _
    rw [← offset_is told]; omega
  rcases lands i' t v here_ mv lo' hi' lo hi with ⟨z,at_,is⟩ | ⟨y,stored,site⟩
  swap; · exact ⟨file,_,y,stored,spot ▸ site,by rw [stood.chosen]; rfl⟩
  have cut : InCut l i' file (MachoLink.Bald.from_ t.start v) c f kk s0 t a b k.val fs v w := ⟨at_s,used,here_,⟨ps,hps,mp⟩,⟨rs,recs,join⟩,mw,mv,⟨lo',hi'⟩,⟨lo,hi⟩,same,rfl⟩
  have mem : p.reloc ∈ sec.relocs.val := by
    have := List.mem_of_getElem? told.1
    simpa [alloc.vec.Vec.deref] using this
  obtain ⟨named,_,length⟩ := told_whole told whole
  obtain ⟨kind,width,minus⟩ := whole
  have code : w.kind.code = 0 := by
    rcases kind with e | e
    · exact e
    · exfalso
      have many : k.val < c.held.sections.length := by rw [← stood.cuts.cut.records]; exact (List.getElem?_eq_some_iff.mp recs).1
      have shape := (stood.shaped _ _ _ (List.getElem?_eq_getElem many) place.part _ mem).1
      have eleven : (row p.reloc).code = 11 := by
        obtain ⟨_,_,_,is⟩ := told
        split at is
        · rw [is] at e; exact e
        · obtain ⟨_,_,is⟩ := is; rw [is] at minus; cases minus
        · cases is
      unfold Shaped at shape
      rw [ite_eq_right (by rw [eleven]; simp [MachoLink.Reloc.ADDEND])] at shape
      unfold MachoLink.Reloc.check at shape
      rw [eleven] at shape
      cases arch : l.job.arch with
      | arm64e => exact plain arch
      | arm64 => rw [arch] at shape; cases shape
      | x64 => rw [arch] at shape; cases shape
  have own : (MachoLink.Piece.ofAtom file kk s0 t).file = some file := rfl
  have used_ : InImage im places i' file (.ofAtom file kk s0 t) := .inl (by rw [at_]; rfl)
  obtain ⟨target,names,points⟩ := target_in stood sound.local_ sound.global (fun j s e => sound.kept _ _ here_ own used_ _ mq j s e) named same.target
  have plain_ : v.kind.minus = none := by
    have := same.minus
    rw [minus] at this
    cases e : v.kind.minus with
    | none => rfl
    | some u => rw [e] at this; exact this.elim
  have present : ∀ i, v.target = .symbol i → l.job.resolved.home (l.job.resolved.referent file i) ≠ .missing := by
    intro i target
    have is_ : l.pieces.all[i']! = .ofAtom file kk s0 t := by simp [getElem!_def,here_]
    obtain ⟨outs,ran⟩ := fields i' z at_
    obtain ⟨m,at_m⟩ := List.mem_iff_getElem?.mp mq
    obtain ⟨_,_,one⟩ := MachoLink.Bald.outputs_at (by rw [is_]; exact own) ran (by rw [is_]; exact at_m)
    exact MachoLink.Bald.field_present one plain_ target
  obtain ⟨numbers_,threads_⟩ := kinds_in stood sound fits here_ own used_ mq names points present makes place.part cut
  obtain ⟨y,stored,field⟩ := MachoLink.Bald.field_made fields at_ here_ own (q := MachoLink.Bald.from_ t.start v) mq (same.code.symm.trans code) (same.width.symm.trans width) plain_ numbers_ threads_
  refine ⟨file,MachoLink.Bald.from_ t.start v,y,stored,?_,by rw [stood.chosen]; rfl⟩
  have e : spotOf start p = z+(MachoLink.Bald.from_ t.start v).offset := by rw [spot,← is]; rfl
  rw [e]; exact .field field

/-- **Bald's relocations stand for the pointers of the claim.** -/
theorem same_of {known : Std.Usize → Known} (lies : Lies input x l s im places known) (fits : x.Fits l) (laid : Laid input) (pie : input.no_pie = false) (made : MachoLink.Pieces.make l.job.resolved = .ok l.pieces)
    (plain : l.job.arch ≠ .arm64e) (wide : ∀ f ∈ l.job.resolved.files.toList, ∀ s ∈ f.sections.toList, ∀ y ∈ s.fixups.toList, 0 < y.kind.width) (fields : l.Fields s im) :
    Same input x l s im places where
  fits
  laid
  pie
  sized o k j obj sec start p place := by
    refine ⟨lies.sized _ _ _ _ _ _ _ place,?_⟩
    obtain ⟨h,allowed,stood,_⟩ := lies.objects o obj place.object
    have recs := stood.records k.val
    rw [place.part] at recs
    have many : k.val < (known o).cut.held.sections.length := by rw [← stood.cuts.cut.records]; exact (List.getElem?_eq_some_iff.mp recs).1
    obtain ⟨st,items,there,reads,at_⟩ := place.there
    obtain ⟨kk,s0,ps,a,b,m,at_s,used,hps,mp,_⟩ := lies.back o obj place.object k start ⟨⟨st,there⟩,place.pointer.2⟩
    obtain ⟨rs,fs,recs',join,_⟩ := MachoLink.Bald.piece_fixups stood.cuts.cut stood.cuts.means stood.cuts.well at_s used hps mp
    obtain ⟨sec',sz,part,_,src⟩ := source_of stood recs' join there place.pointer.2
    cases place.part.symm.trans part
    have first : second p = false := by
      cases e : second p with
      | false => rfl
      | true =>
        have := place.pointer.1
        unfold is_pointer at this
        rw [second_is,bind_ok,e] at this
        cases ParFold.same this
    obtain ⟨_,_,there',reads',all⟩ := listed src
    cases ParFold.same (there.symm.trans there')
    obtain rfl := reads.unique reads'
    obtain ⟨_,_,told⟩ := Pick.right all (List.mem_filter.mpr ⟨List.mem_of_getElem? at_,by simp [first]⟩)
    have mem : p.reloc ∈ sec.relocs.val := by
      have := List.mem_of_getElem? told.1
      simpa [alloc.vec.Vec.deref] using this
    exact (stood.shaped _ _ _ (List.getElem?_eq_getElem many) place.part _ mem).2
  found z file q y stored site some_ := finds_all lies fits made plain wide site some_
  else_ o k j obj sec start p r place makes i a at_ lo hi := by
    obtain ⟨file,q,y,stored,site,_⟩ := comes_from lies fits made plain wide fields laid place makes
    exact lies.whole _ _ _ _ _ site i a at_ lo hi
  back o k j obj sec start p r place makes := comes_from lies fits made plain wide fields laid place makes
  apart o k j obj sec start p r o' k' j' obj' sec' start' p' r' place _ place' _ eq := lies.apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ place place' eq
#print axioms same_of

end MachoPointerSame
