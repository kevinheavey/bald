import MachoCommandWhole
import MachoLinkBaldHeader

/-! The header and the load commands that Bald's `write_commands` leaves do what the claim about Mach-O links asks for: `Asked`
of `MachoLinkStages`. `Stands` says what the writer's input has to stand for, and `Stamped` that only the UUID changes afterwards. -/
open Aeneas Aeneas.Std Result
open MachoLink.Loads (fields Load Commands Wanted Small Clean titled)
open MachoOctets (octets)
open MachoSegmentWords (wide)
open MachoCommandPuts MachoCommandSegments MachoCommandWriter MachoCommandHeader MachoCommandWhole
open bald_macho_commands
namespace MachoHeaderStage
set_option linter.unusedSimpArgs false

/-- A segment has only sections that say its name, with alignments that an address can have. -/
def Grouped (title : List UInt8) (rows : List bald_macho_core.OutSec) : Prop :=
  ∀ s ∈ rows, text s.segname = title ∧ s.align_pow2.val < 64

/-- **What the writer's input stands for** in the words of the claim. -/
structure Stands (c : CommandInputs) (sections : List bald_macho_core.OutSec) (text_out : List Std.U32) (l : MachoLink.Meaning.Link) : Prop where
  ready : Ready c sections
  grouped : Grouped (text "__TEXT") (listed sections text_out) ∧ ∀ t ∈ c.segments.data_segs.val, Grouped (text t.name) (listed sections t.members.val)
  named : (isDylib c.header.mode = true → Clean (octets c.header.install_name.val)) ∧ (∀ s ∈ c.header.dylib_names.val, Clean (text s)) ∧
    ∀ r ∈ c.header.rpaths.val, Clean (octets r.val)
  arch : MachoLink.Image.imageArch (cpuOf c.header) (subtypeOf c.header) = some l.job.arch
  kind : kindOf c.header.mode = l.job.options.kind.code
  platform : (⟨c.header.platform_version.1.val,c.header.platform_version.2.1.val,c.header.platform_version.2.2.val⟩ : MachoLink.Platform) = l.job.platform
  intel : (c.header.arch matches .Arm64) = false → l.job.arch = .x64
  install : l.job.options.kind = .library → octets c.header.install_name.val = text (l.job.options.install.getD l.job.options.output) ∧
    (c.header.current_version.getD 0#u32).val = l.job.options.current ∧ (c.header.compatibility_version.getD 0#u32).val = l.job.options.compatibility
  runpaths : (c.header.rpaths.val.map fun r => octets r.val) = l.job.options.runpaths.map text
  strippable : (isDylib c.header.mode && c.header.options.dead_strippable_dylib) = l.job.options.strippable
  signed : (!c.header.options.no_code_signature) = l.job.signed

/-! ## The numbers fit -/

theorem cons_small {n v : Nat} {l : List (Nat × Nat)} (h : v < 256^n) (rest : Small l) : Small ((n,v) :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact rest x hx

theorem nil_small : Small [] := by intro x hx; cases hx

theorem u32 (x : Std.U32) : x.val < 256^4 := by scalar_tac
theorem u64 (x : Std.U64) : x.val < 256^8 := by scalar_tac
theorem i32 (x : Std.I32) : x.bv.toNat < 256^4 := by have := x.bv.isLt; simpa using this
theorem placed (a b : Std.U32) : place a b < 256^4 := by unfold place; split; decide; exact u32 a

theorem whole_label {title : List UInt8} (clean : ∀ c ∈ title, c ≠ 0) : titled (label title) = MachoLink.Image.letters title := by
  unfold titled label
  rw [List.takeWhile_append_of_pos (by intro c hc; simpa using clean c hc)]
  cases 16-title.length <;> simp [List.replicate_succ]

/-- A segment fits if its command does. -/
theorem segment_good {title : List UInt8} (short : title.length ≤ 16) {rows : List bald_macho_core.OutSec} (g : ∀ s ∈ rows, Good s) (grouped : Grouped title rows)
    {address size offset stored : Std.U64} {maximum initial : Std.I32} {flags : Std.U32}
    (few : (Load.segment (segmentOf title address size offset stored maximum initial flags) (rows.map rowOf)).bytes.length < 2^32) :
    (Load.segment (segmentOf title address size offset stored maximum initial flags) (rows.map rowOf)).Ready default := by
  have long : (Load.segment (segmentOf title address size offset stored maximum initial flags) (rows.map rowOf)).bytes.length = 72+80*rows.length := by
    have rowlen : ∀ r ∈ rows.map rowOf, r.bytes.length = 80 := by
      intro r hr
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      simp only [MachoLink.Loads.Row.bytes,rowOf,List.length_append,label_length (g s hs).names.1,label_length (g s hs).names.2,MachoLink.Loads.fields_length]
      rfl
    simp only [Load.bytes,List.length_append,MachoLink.Loads.fields_length,segmentOf,label_length short,MachoLink.Loads.parts_length rowlen,List.length_map]
    simp only [MachoLink.Loads.widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  rw [long] at few
  refine ⟨label_length short,?_,?_⟩
  · refine cons_small (u64 _) (cons_small (u64 _) (cons_small (u64 _) (cons_small (u64 _) (cons_small (i32 _) (cons_small (i32 _) (cons_small ?_ (cons_small (u32 _) nil_small)))))))
    simpa using few
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    refine ⟨label_length (g s hs).names.1,label_length (g s hs).names.2,?_,(grouped s hs).2,?_⟩
    · show titled (label (text s.segname)) = titled (label title)
      rw [(grouped s hs).1]
    · refine cons_small (u64 _) (cons_small (show _ - _ < _ from Nat.lt_of_le_of_lt (Nat.sub_le _ _) (u64 _)) (cons_small ?_ (cons_small (u32 _) (cons_small (u32 _) (cons_small (u32 _) nil_small)))))
      show (if s.zerofill then 0 else s.offset.val) < _
      split; decide; exact u32 _

theorem device_fits {i m d : Nat} {arm : Bool} (h : oldDevice i m arm = some d) : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
  unfold oldDevice at h
  split at h
  · rename_i e first look
    split at h
    · cases h
      obtain ⟨a,b,here,_⟩ := List.lookup_eq_some_iff.mp look
      have : (i,d,first) ∈ [(1,(1,0xa0e00)),(2,(2,0xc0000)),(3,(3,0xc0000)),(4,(4,0x50000)),(7,(2,0xd0000)),(8,(3,0xd0000)),(9,(4,0x60000))] := by
        rw [here]; simp
      simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at this
      omega
    · cases h
  · cases h

theorem version_good (h : CommandHeader) : (versionOf h).Ready default ∧ (versionOf h matches .platform .. | .old ..) = true := by
  unfold versionOf
  generalize (match h.arch with | .Arm64 => true | _ => false) = arm
  split
  · rename_i device eq
    exact ⟨⟨device_fits eq,cons_small (u32 _) (cons_small (u32 _) nil_small),fun p hp => by cases hp⟩,rfl⟩
  · exact ⟨⟨cons_small (u32 _) (cons_small (u32 _) (cons_small (u32 _) nil_small)),fun p hp => by cases hp⟩,rfl⟩

/-- The platform is the command's, or for an old simulator the device's. -/
theorem target_is {c : Commands} {h : CommandHeader} {j : MachoLink.Job} (v : c.platform = versionOf h) (intel : (h.arch matches .Arm64) = false → j.arch = .x64)
    (asked : (⟨h.platform_version.1.val,h.platform_version.2.1.val,h.platform_version.2.2.val⟩ : MachoLink.Platform) = j.platform) : c.target ∈ j.platforms := by
  obtain ⟨arm,arm_,is⟩ : ∃ arm, arm = (h.arch matches .Arm64) ∧ versionOf h = match oldDevice h.platform_version.1.val h.platform_version.2.1.val arm with
      | some device => .old device h.platform_version.2.1.val h.platform_version.2.2.val
      | none => .platform h.platform_version.1.val h.platform_version.2.1.val h.platform_version.2.2.val := ⟨_,rfl,rfl⟩
  rw [← arm_] at intel
  unfold Commands.target
  rw [v,is]
  unfold MachoLink.Job.platforms
  rw [← asked]
  generalize h.platform_version.1.val = id
  generalize h.platform_version.2.1.val = minimum
  generalize h.platform_version.2.2.val = sdk
  cases eq : oldDevice id minimum arm with
  | none => exact List.mem_cons_self
  | some d =>
    show (⟨d,minimum,sdk⟩ : MachoLink.Platform) ∈ _
    by_cases own : d = id
    · rw [own]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      unfold oldDevice at eq
      split at eq
      · rename_i device first look
        split at eq
        · rename_i old
          cases eq
          obtain ⟨a,b,here,_⟩ := List.lookup_eq_some_iff.mp look
          have : (id,d,first) ∈ [(1,(1,0xa0e00)),(2,(2,0xc0000)),(3,(3,0xc0000)),(4,(4,0x50000)),(7,(2,0xd0000)),(8,(3,0xd0000)),(9,(4,0x60000))] := by
            rw [here]; simp
          simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at this
          have plain : arm = false := by
            cases arm with
            | false => rfl
            | true => have := old.2 rfl; omega
          rw [intel plain]
          have less := old.1
          rcases this with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
            first | exact absurd rfl own | (simp only [List.lookup]; simp [less])
        · cases eq
      · cases eq

theorem segment_bytes {c : Commands} {s} (h : s ∈ c.segments) : (Load.segment s.1 s.2).bytes.length ≤ (MachoLink.Loads.bytes c.loads).length := by
  obtain ⟨a,b,e⟩ := List.append_of_mem h
  unfold Commands.loads MachoLink.Loads.bytes
  rw [e]
  simp only [List.map_append,List.map_cons,List.append_assoc,List.flatMap_append,List.flatMap_cons,List.length_append]
  omega

/-- **The writer's numbers fit**, whatever UUID the image gets. -/
theorem good {c : CommandInputs} {sections : List bald_macho_core.OutSec} {text_out : List Std.U32} {l : MachoLink.Meaning.Link} (m : Stands c sections text_out l)
    {flags : Nat} (flags_ : flags < 2^32) {u : List UInt8} (u_ : u.length = 16)
    (count : (commandsOf c sections text_out flags).loads.length < 2^32) (size : (MachoLink.Loads.bytes (commandsOf c sections text_out flags).loads).length < 2^32) :
    ({commandsOf c sections text_out flags with uuid := u} : Commands).Good := by
  have r := m.ready
  have members : ∀ k, ∀ s ∈ listed sections k, Good s := by
    intro k s hs
    obtain ⟨_,_,h⟩ := List.mem_filterMap.mp hs
    exact r.sections s (List.mem_of_getElem? h)
  have segments : ∀ s ∈ segmentsOf c.header c.segments sections text_out, (Load.segment s.1 s.2).Ready default := by
    intro s hs
    have few := Nat.lt_of_le_of_lt (segment_bytes (c := commandsOf c sections text_out flags) hs) size
    unfold segmentsOf pageZero at hs
    simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with ((hs | rfl) | ⟨t,ht,rfl⟩) | rfl
    · split at hs
      · obtain rfl := List.mem_singleton.mp hs
        exact segment_good (rows := []) (by decide) (by simp) (by simp [Grouped]) few
      · cases hs
    · exact segment_good (by decide) (members _) m.grouped.1 few
    · exact segment_good (r.segments t ht) (members _) (m.grouped.2 t ht) few
    · exact segment_good (rows := []) (by decide) (by simp) (by simp [Grouped]) few
  have small (a b : Std.U32) : Small [(4,place a b),(4,b.val)] := cons_small (placed _ _) (cons_small (u32 _) nil_small)
  exact {
    machine := ⟨cons_small (u32 _) (cons_small (u32 _) (cons_small flags_ nil_small)),by
      show kindOf c.header.mode ∈ _
      unfold kindOf; split; simp; split <;> simp⟩
    long := by
      constructor
      · simpa [Commands.loads,Commands.fixupLoads,Commands.libraryLoads] using count
      · have : (MachoLink.Loads.bytes ({commandsOf c sections text_out flags with uuid := u} : Commands).loads).length =
            (MachoLink.Loads.bytes (commandsOf c sections text_out flags).loads).length := by
          have same : (Load.uuid u).bytes.length = (Load.uuid (List.replicate 16 0)).bytes.length := by simp [Load.bytes,u_]
          unfold Commands.loads MachoLink.Loads.bytes
          simp only [List.flatMap_append,List.flatMap_cons,List.length_append]
          rw [same]
          rfl
        rw [this]; exact size
    segments
    fixups := by
      dsimp only [commandsOf,fixupsOf]
      cases c.header.chained with
      | true => exact cons_small (placed _ _) (cons_small (u32 _) (small _ _))
      | false =>
        refine ⟨rfl,fun x hx => ?_⟩
        simp only [Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨placed _ _,u32 _⟩ | decide
    symbols := ⟨cons_small (u32 _) (cons_small (u32 _) (cons_small (u32 _) (cons_small (u32 _) nil_small))),rfl⟩
    kinds := ⟨cons_small (show 0 < _ by decide) (cons_small (u32 _) (cons_small (u32 _) (cons_small (u32 _) (cons_small (show c.linkedit.nlocal.val+c.linkedit.ndef.val < _ from r.locals)
      (cons_small (u32 _) (small _ _)))))),rfl⟩
    install := by
      intro x hx
      change x ∈ installOf c.header at hx
      unfold installOf at hx
      split at hx
      · rename_i d
        obtain rfl := Option.some.inj hx
        exact ⟨m.named.1 d,cons_small (u32 _) (cons_small (u32 _) nil_small)⟩
      · cases hx
    libraries := by
      intro y hy
      obtain ⟨⟨s,k⟩,hs,rfl⟩ := List.mem_map.mp (show y ∈ librariesOf c.header from hy)
      exact ⟨m.named.2.1 s (List.fst_mem_of_mem_zipIdx hs),cons_small (u32 _) (cons_small (u32 _) nil_small)⟩
    runpaths := by
      intro y hy
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
      exact m.named.2.2 s hs
    starts := small _ _
    data := cons_small (u32 _) (cons_small (u32 _) nil_small)
    uuid := u_
    platform := version_good c.header
    main := by
      intro x hx
      change x ∈ mainOf c.header c.segments at hx
      unfold mainOf at hx
      split at hx
      · obtain rfl := Option.some.inj hx
        exact cons_small (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (u64 _)) (cons_small (u64 _) nil_small)
      · cases hx
    signature := by
      intro x hx
      change x ∈ (if _ then _ else _ : Option (Nat × Nat)) at hx
      split at hx
      · cases hx
      · obtain rfl := Option.some.inj hx
        exact cons_small (u32 _) (cons_small (u32 _) nil_small) }

/-! ## The UUID -/

/-- **Another UUID.** Its 16 bytes at that place are all that changes. -/
theorem stamp (c : Commands) {u : List UInt8} (u_ : u.length = 16) (old : c.uuid.length = 16) :
    ({c with uuid := u} : Commands).bytes = c.bytes.take (uuidAt c) ++ u ++ c.bytes.drop (uuidAt c+16) ∧ uuidAt c+16 ≤ c.bytes.length := by
  have cut (v : List UInt8) (v_ : v.length = 16) : ∃ a b, a.length = uuidAt c ∧ ({c with uuid := v} : Commands).bytes = a ++ v ++ b ∧
      ∀ w : List UInt8, w.length = 16 → ({c with uuid := w} : Commands).bytes = a ++ w ++ b := by
    let front := c.segments.map (fun s => Load.segment s.1 s.2) ++ c.fixupLoads ++
      [.symbols c.symbols.1 c.symbols.2.1 c.symbols.2.2.1 c.symbols.2.2.2,.kinds c.kinds.1 c.kinds.2.1 c.kinds.2.2.1 c.kinds.2.2.2] ++
      c.install.toList.map (fun x => .install x.1 x.2.1 x.2.2) ++ (if c.main.isNone then c.libraryLoads else []) ++
      [.table 0x26 c.starts.1 c.starts.2,.table 0x29 c.data.1 c.data.2]
    let back := [c.platform,.source c.source] ++
      c.main.toList.flatMap (fun m => [.loader "/usr/lib/dyld".toUTF8.data.toList,.main m.1 m.2] ++ c.libraryLoads) ++
      c.signature.toList.map (fun s => .table 0x1d s.1 s.2)
    have loads (w : List UInt8) : ({c with uuid := w} : Commands).loads = front ++ ([Load.uuid w] ++ back) := by
      simp only [Commands.loads,front,back,List.append_assoc,List.cons_append,List.nil_append]; rfl
    have size (w : List UInt8) (w_ : w.length = 16) : (MachoLink.Loads.bytes (front ++ ([Load.uuid w] ++ back))).length =
        (MachoLink.Loads.bytes front).length+24+(MachoLink.Loads.bytes back).length := by
      simp [MachoLink.Loads.bytes,Load.bytes,w_,MachoLink.Loads.fields_length,MachoLink.Loads.widths]; omega
    let head := fields [(4,0xfeedfacf),(4,c.cpu),(4,c.subtype),(4,c.kind),(4,(front ++ ([Load.uuid v] ++ back)).length),
      (4,(MachoLink.Loads.bytes front).length+24+(MachoLink.Loads.bytes back).length),(4,c.flags),(4,0)]
    have all (w : List UInt8) (w_ : w.length = 16) : ({c with uuid := w} : Commands).bytes =
        head ++ MachoLink.Loads.bytes front ++ fields [(4,0x1b),(4,24)] ++ w ++ MachoLink.Loads.bytes back := by
      have count : (front ++ ([Load.uuid w] ++ back)).length = (front ++ ([Load.uuid v] ++ back)).length := by simp
      unfold Commands.bytes MachoLink.Loads.file
      rw [loads w,size w w_,count]
      simp only [head,MachoLink.Loads.bytes,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Load.bytes,List.append_assoc]
    refine ⟨_,_,?_,all v v_,all⟩
    simp only [List.length_append,head,MachoLink.Loads.fields_length,MachoLink.Loads.widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,uuidAt,front]
    omega
  obtain ⟨a,b,la,here,other⟩ := cut c.uuid old
  have here : c.bytes = a ++ c.uuid ++ b := here
  refine ⟨?_,by rw [here]; simp only [List.length_append]; omega⟩
  rw [other u u_,here,← la]
  congr 1
  · congr 1
    rw [List.append_assoc,List.take_left' rfl]
  · rw [List.drop_append_of_le_length (by simp [old]),List.drop_eq_nil_of_le (by simp [old])]; rfl

/-- The file `b` is what the writer left in `out`, in front of `rest`, but for another UUID. -/
structure Stamped (at_ : Nat) (u out rest : List UInt8) (b : ByteArray) : Prop where
  long : u.length = 16
  file : b.data.toList = out.take at_ ++ u ++ out.drop (at_+16) ++ rest

/-- **Bald's `put_uuid`** changes nothing else. -/
theorem uuid_put {out out' : Slice Std.U8} {at_ : Std.Usize} {u : Array Std.U8 16#usize} (run : put_uuid out at_ u = ok out') (rest : List UInt8) :
    Stamped at_.val (octets u.val) (octets out.val) rest (MachoLink.Tables.file (octets out'.val ++ rest)) := by
  unfold put_uuid at run
  simp only [lift,bind_ok] at run
  obtain ⟨⟨o,f⟩,wrote,run⟩ := LoopInverse.step run
  obtain rfl : o = out' := by simpa using run
  have long : (octets u.val).length = 16 := by simp
  have room : at_.val+16 ≤ out.val.length := by simpa [Array.to_slice] using put_room wrote
  have size : ((octets out.val).take at_.val).length = at_.val := by simp; omega
  have h := put_did (z := octets out.val) (d := (octets out.val).take at_.val) ⟨by rw [size,List.take_append_drop],size.symm,by simp⟩ wrote
  have h : octets o.val = _ := h.bytes
  refine ⟨long,?_⟩
  show octets o.val ++ rest = _
  rw [h,List.length_append,size]
  simp [Array.to_slice]

/-! ## The stage -/

theorem kinds {m : bald_macho_core.OutputMode} (loaded : Loaded m) {k : MachoLink.Kind} (h : kindOf m = k.code) :
    isProgram m = (k == .program) ∧ isDylib m = (k == .library) := by
  cases m <;> cases k <;> first | exact absurd rfl loaded | exact ⟨rfl,rfl⟩ | (exact absurd h (by decide))

/-- **What the file starts with**, whatever UUID and signature it gets: the commands of `commandsOf`, whose numbers fit. -/
theorem written_holds {out out' : Slice Std.U8} {c : CommandInputs} {sections : Slice bald_macho_core.OutSec} {text_out : Slice Std.U32}
    {l : MachoLink.Meaning.Link} {at_} (m : Stands c sections.val text_out.val l)
    (run : write_commands out c sections text_out = ok (.Ok at_,out')) : ∃ flags p, at_ = some p ∧
      (∀ k ∈ [2,7,15,16,20,21,22,23], MachoLink.Image.bit flags k = flagged c.header sections.val k) ∧
      let all := commandsOf c sections.val text_out.val flags
      ∀ {u rest : List UInt8} {b : ByteArray}, Stamped p.val u (octets out'.val) rest b →
        ({all with uuid := u} : Commands).Good ∧ MachoLink.Tables.Holds b 0 ({all with uuid := u} : Commands).bytes := by
  obtain ⟨flags,wrote,size,bits,small,count,_,p,said,place⟩ := commands_written m.ready run
  refine ⟨flags,p,said,bits,?_⟩
  intro all u rest b stamped
  have few : (MachoLink.Loads.bytes all.loads).length < 2^32 := by
    have : all.bytes.length = 32+(MachoLink.Loads.bytes all.loads).length := by
      simp [Commands.bytes,MachoLink.Loads.file,MachoLink.Loads.fields_length,MachoLink.Loads.widths]
    have := size; have := c.segments.sizeofcmds.hBounds
    scalar_tac
  have g := good m small stamped.long count few
  refine ⟨g,?_⟩
  have place : p.val = uuidAt all := place
  rw [place] at stamped
  obtain ⟨marked,at_⟩ := stamp all stamped.long (by rfl)
  have at_ : uuidAt all+16 ≤ (commandsOf c sections.val text_out.val flags).bytes.length := at_
  have whole : b.data.toList = ({all with uuid := u} : Commands).bytes ++ ((octets out.val).drop all.bytes.length ++ rest) := by
    rw [stamped.file,wrote,List.take_append_of_le_length (by omega),List.drop_append_of_le_length at_,marked]
    simp only [List.append_assoc]; rfl
  have : b = MachoLink.Tables.file b.data.toList := by simp [MachoLink.Tables.file]
  rw [this,whole]
  exact (MachoLink.Tables.holds_append.mp (MachoLink.Tables.holds_file _)).1

/-- **Bald's header does what the claim asks for.** Whatever UUID and signature the file gets, `x` is what the system finds in it. -/
theorem header_asked {out out' : Slice Std.U8} {c : CommandInputs} {sections : Slice bald_macho_core.OutSec} {text_out : Slice Std.U32}
    {l : MachoLink.Meaning.Link} {at_} (m : Stands c sections.val text_out.val l) (run : write_commands out c sections text_out = ok (.Ok at_,out')) : ∃ p, at_ = some p ∧
      ∀ {u rest : List UInt8} {b : ByteArray} {x : MachoLink.Meaning.Seen}, Stamped p.val u (octets out'.val) rest b → MachoLink.Meaning.Readable x b →
        l.Asked x ∧ x.view.dependencies.toList = (librariesOf c.header).map fun y => ⟨MachoLink.Image.letters y.name,y.loading,y.current,y.compatibility⟩ := by
  obtain ⟨flags,p,said,bits,all'⟩ := written_holds m run
  refine ⟨p,said,?_⟩
  intro u rest b x stamped readable
  let all := commandsOf c sections.val text_out.val flags
  obtain ⟨g,holds⟩ := all' stamped
  have p := m.ready.plain
  obtain ⟨program,dylib⟩ := kinds p.loaded m.kind
  have flag (k) (h : k ∈ [2,7,15,16,20,21,22,23]) := bits k h
  have fits : ({all with uuid := u} : Commands).Fits l := {
    arch := m.arch
    kind := m.kind
    program := (main_some c.header c.segments).trans program
    platform := target_is (h := c.header) rfl m.intel m.platform
    install := by
      show (installOf c.header).map _ = _
      unfold installOf
      by_cases k : l.job.options.kind = .library
      · obtain ⟨a,b,d⟩ := m.install k
        rw [dylib,k,a,b,d]
        rfl
      · rw [dylib,ite_eq_right k,ite_eq_right (by simpa using k)]; rfl
    runpaths := by
      show (c.header.rpaths.val.map fun r => octets r.val).map _ = _
      rw [m.runpaths,List.map_map]
      rfl
    flags := by
      show (_ → MachoLink.Image.bit flags 21 = true) ∧ MachoLink.Image.bit flags 7 = true ∧ MachoLink.Image.bit flags 22 = _
      rw [flag 21 (by simp),flag 7 (by simp),flag 22 (by simp)]
      exact ⟨fun k => by simp [flagged,program,k],rfl,m.strippable⟩
    signed := by
      show (if _ then _ else _ : Option (Nat × Nat)).isSome = _
      rw [← m.signed]
      cases c.header.options.no_code_signature <;> rfl }
  refine ⟨Commands.asked _ g fits holds readable,?_⟩
  obtain ⟨v,r,read,_,_,rfl⟩ := readable
  have is := Commands.image _ g fits.arch holds read
  show v.dependencies.toList = _
  rw [is]
  exact (List.toList_toArray ..)

#print axioms good
#print axioms target_is
#print axioms stamp
#print axioms uuid_put
#print axioms header_asked

end MachoHeaderStage
