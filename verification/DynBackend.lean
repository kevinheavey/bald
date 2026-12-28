import DynOrderInput
import DynBackendMir

/-! Input relocation routing, including the RELR split and the four file lanes.
Symbol resolution, successful lookups and section placement precede this pass. -/
namespace Relr.Dynamic.Backend
open Wire Order
open Mir (Route Action)

structure Options where
  lld : Bool := false
  pie : Bool := true
  pack : Bool := false
  iplt : Bool := false
  loadBiasSym : Nat := 0
  tlsBase : Nat := 0

structure Ref where
  isGlobal : Bool := false
  undef : Bool := false
  absolute : Bool := false
  weak : Bool := false
  dynamic : Bool := false
  preemptible : Bool := false
  interpose : Bool := false
  ifunc : Bool := false
  moving : Bool := false
  relax : Bool := false
  canonical : Bool := false
  extraResolver : Bool := false
  noText : Bool := false
  assigned : Bool := false
  v2 : Bool := false
  index : Nat := 0
  value : Nat := 0
  resolver : Option Nat := none

structure Site where
  address : Nat
  offset : Nat
  kind : Nat
  addend : Int
  sym : Ref
  writable : Bool := true
  align : Nat := 1
  subalign : Option Nat := none
  tagged : Bool := false
  gotTp : Nat := 0
  mergeValue : Option Nat := none
  relaxed : Option Int := none
  eh : Bool := false
  ehLive : Bool := true

def power (a : Arch) := (layout a).machine == 21

def base (a : Arch) (s : Site) :=
  let f := s.sym
  let zero := s.addend == 0
  let resolver := zero && Mir.resolverArch a
  let rejectG := Mir.rejectGlobal a (f.ifunc && f.moving) f.canonical (!f.interpose)
    f.relax resolver zero f.extraResolver
  let movable := Mir.baseGlobal f.moving (!f.interpose) f.dynamic false f.assigned
    (Mir.loader_type_site a s.kind)
  let rejectL := Mir.rejectLocal f.ifunc resolver zero f.extraResolver f.canonical
  Mir.useBase true (Mir.tp_word a s.kind) f.isGlobal rejectG movable rejectL
    f.undef f.absolute (Mir.got_address_site a s.kind)

def symbolic (a : Arch) (o : Options) (s : Site) :=
  let f := s.sym
  Mir.symbolicWord (!f.isGlobal) false f.dynamic f.preemptible (f.ifunc && f.interpose)
    f.relax (power a) f.v2 (o.pie || Mir.nopie_weak_words a o.lld)
    f.weak f.interpose s.writable f.noText

def ifunc (a : Arch) (f : Ref) :=
  if f.isGlobal then
    Mir.ifuncGlobal f.ifunc f.moving (!f.interpose) (power a) f.v2 f.relax f.canonical
  else Mir.ifuncLocal f.ifunc f.undef f.canonical

def action (a : Arch) (o : Options) (s : Site) :=
  if o.pie then
    Mir.piePath (base a s) (Mir.module_tls_word a s.kind) (symbolic a o s)
      (Mir.tp_word a s.kind) (Mir.eligible a) (ifunc a s.sym)
  else
    Mir.fixedPath (a == .Ppc64V1 && o.iplt) (a == .X86_64 && o.iplt)
      (s.kind == 1) (s.addend == 0) (ifunc a s.sym) (symbolic a o s) (base a s)

def route (a : Arch) (o : Options) (s : Site) :=
  Mir.route (Mir.typed_relative_site a o.lld s.kind)
    (Mir.unaligned_dynamic_word a o.lld s.address)
    (o.pack && !s.tagged) (Mir.relr_word_site a s.kind)
    (Mir.relr_packable (s.subalign.getD s.align) (s.offset ||| s.address) (layout a).t.width)

def movingValue (a : Arch) (s : Site) : Int :=
  if Mir.got_address_site a s.kind then s.gotTp + s.addend
  else match s.mergeValue with
    | some x => Int.ofNat x
    | none => s.sym.value + s.relaxed.getD s.addend

structure Request where
  lane : Lane
  site : Nat
  index : Nat
  kind : Nat
  addend : Int
  deriving Repr, DecidableEq

inductive Decision where
  | skip
  | packed (address : Nat) (value : Int)
  | write (r : Request)
  deriving Repr, DecidableEq

def Request.record (r : Request) : Record :=
  ⟨r.site, r.index <<< 32 ||| r.kind, signed r.addend⟩

def Decision.row : Decision → Option (Lane × Record)
  | .write r => some (r.lane,r.record)
  | _ => none

def emit (a : Arch) (o : Options) (s : Site) : Decision :=
  let p := s.address
  let t := (layout a).t
  let codes := (layout a).codes
  let x := s.sym
  let tls := x.value + s.addend - o.tlsBase
  let symbolicRow := fun i k v =>
    Decision.write ⟨.symbolic,p,i,Mir.unaligned_type a o.lld p k,v⟩
  if o.pie && s.eh then
    if !s.ehLive then .skip
    else if symbolic a o s then symbolicRow x.index t.absolute s.addend
    else symbolicRow 0 t.relative (x.value + s.relaxed.getD s.addend)
  else match action a o s with
  | .skip => .skip
  | .localTLS => symbolicRow 0 s.kind tls
  | .tp => .write ⟨.tp,p,0,codes.tpoff,tls⟩
  | .symbolic => symbolicRow x.index (Mir.symbolic_type a s.kind) s.addend
  | .irel => .write ⟨if o.pie then .irelative else .symbolic,p,0,
      if a == .Ppc64V1 then 248 else codes.irel, x.resolver.getD x.value + s.addend⟩
  | .base =>
    let value := movingValue a s
    match route a o s with
    | .typed => symbolicRow o.loadBiasSym s.kind value
    | .unaligned => symbolicRow o.loadBiasSym (Mir.unaligned_type a false 1 t.absolute) value
    | .ordinary => .write ⟨.relative,p,0,t.relative,value⟩
    | .packed => .packed p (signed value)

def runs (a : Arch) (o : Options) (files : List (List Site)) : Runs :=
  files.map (fun xs => xs.filterMap (fun x => (emit a o x).row))

theorem weak_policy (a : Arch) (lld : Bool) :
    Mir.nopie_weak_words a lld =
      (!lld && [.Sh4,.Sh4Be,.M68k,.Ppc32,.Ppc64,.Ppc64Be,.Ppc64V1,.Aarch64Be].contains a) := by
  cases a <;> cases lld <;> rfl

theorem symbolic_policy (a : Arch) (o : Options) (s : Site) :
    let f := s.sym
    symbolic a o s = (f.isGlobal && (f.dynamic || f.preemptible ||
      (f.ifunc && f.interpose && !(f.relax && power a && f.v2)) ||
      ((o.pie || Mir.nopie_weak_words a o.lld) && f.weak && f.interpose && (s.writable || f.noText)))) := by
  simp only [symbolic,Mir.symbolicWord,Bool.false_eq_true,ite_false]
  cases s.sym.isGlobal <;> cases s.sym.dynamic <;> cases s.sym.preemptible <;>
    simp <;> cases s.sym.ifunc <;> cases s.sym.interpose <;> simp <;>
    cases s.sym.relax <;> cases power a <;> cases s.sym.v2 <;> simp [Bool.and_assoc]

theorem global_base (moving hidden dyn empty assigned typed : Bool) :
    Mir.baseGlobal moving hidden dyn empty assigned typed =
      (moving && (hidden || dyn) && (empty || !assigned) && (!dyn || !typed)) := by
  cases moving <;> cases hidden <;> cases dyn <;> cases empty <;> cases assigned <;> rfl

theorem local_base (a : Arch) (s : Site) (localSym : s.sym.isGlobal = false)
    (ordinary : s.sym.ifunc = false) (defined : s.sym.undef = false)
    (addr : s.sym.absolute = false) :
    base a s = !Mir.tp_word a s.kind := by
  simp [base,localSym,ordinary,defined,addr,Mir.useBase,Mir.rejectLocal]

theorem tls_exclusion (a : Arch) (s : Site) (tls : Mir.tp_word a s.kind) :
    base a s = false := by simp [base,Mir.useBase,tls]

theorem pie_policy (b m sym tp e i : Bool) :
    Mir.piePath b m sym tp e i =
      if b then .base else if m then .localTLS else if sym then .symbolic else if tp then .tp
      else if e && i then .irel else .skip := by rfl

theorem fixed_policy (v x k z r s b : Bool) :
    Mir.fixedPath v x k z r s b =
      if (v || (x && k)) && z && r then .irel else if s && !b then .symbolic else .skip := by
  cases v <;> cases x <;> cases k <;>
    cases z <;> first | rfl | cases r <;> first | rfl | cases s <;> cases b <;> rfl

theorem unaligned_word (a : Arch) (lld : Bool) (p : Nat) :
    Mir.unaligned_dynamic_word a lld p =
      ((a == .Sparc64 && p % 8 != 0) ||
        (!lld && [.Ppc64,.Ppc64V1,.Ppc64Be].contains a && p % 8 != 0) ||
        (!lld && a == .Ppc32 && p % 4 != 0)) := by
  cases a <;> cases lld <;> try rfl
  all_goals apply Bool.eq_iff_iff.mpr; simp [Mir.unaligned_dynamic_word,layout]

theorem unaligned (a : Arch) (lld : Bool) (p : Nat)
    (h : Mir.unaligned_dynamic_word a lld p) :
    Mir.unaligned_type a lld p (layout a).t.absolute =
      (if a == .Sparc64 then 54 else if a == .Ppc32 then 24 else 43) := by
  cases lld
  · simp [Mir.unaligned_dynamic_word] at h
    have m := h.2
    rcases h.1 with rfl | rfl | rfl | rfl | rfl <;>
      simp [Mir.unaligned_type,Mir.is_ppc64,layout] at m ⊢ <;> simp [m]
  · simp [Mir.unaligned_dynamic_word] at h
    obtain ⟨rfl,_,h⟩ := h
    simp [layout] at h
    simp [Mir.unaligned_type,layout,h]

theorem packed_iff (a : Arch) (o : Options) (s : Site) :
    route a o s = .packed ↔
      !Mir.typed_relative_site a o.lld s.kind ∧ !Mir.unaligned_dynamic_word a o.lld s.address ∧
      o.pack ∧ !s.tagged ∧ Mir.relr_word_site a s.kind ∧
      2 ≤ s.subalign.getD s.align ∧ s.offset % 2 = 0 ∧ s.address % 2 = 0 := by
  have parity : ((s.offset ||| s.address) &&& 1) = 0 ↔
      s.offset % 2 = 0 ∧ s.address % 2 = 0 := by
    rw [Nat.and_one_is_mod]
    have p := @Nat.or_mod_two_eq_one s.offset s.address
    omega
  simp only [route,Mir.route,Mir.relr_packable, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq,beq_iff_eq,parity]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem packed (a : Arch) (o : Options) (s : Site) (p : Nat) (v : Int) :
    emit a o s = .packed p v ↔
      (o.pie && s.eh) = false ∧ action a o s = .base ∧ route a o s = .packed ∧
      p = s.address ∧ v = signed (movingValue a s) := by
  unfold emit
  split
  · rename_i h
    cases s.ehLive <;> cases symbolic a o s <;> simp [h]
  · rename_i h
    have h := Bool.eq_false_iff.mpr h
    cases action a o s <;> simp [h]
    cases route a o s <;> simp
    exact and_congr eq_comm eq_comm

theorem ordinary (a : Arch) (o : Options) (s : Site) (r : Request) :
    emit a o s = .write r ∧ r.lane = .relative ↔
      (o.pie && s.eh) = false ∧ action a o s = .base ∧ route a o s = .ordinary ∧
      r = ⟨.relative,s.address,0,(layout a).t.relative,movingValue a s⟩ := by
  unfold emit
  split
  · rename_i h
    cases s.ehLive <;> cases symbolic a o s <;> simp [h] <;> rintro rfl <;> simp
  · rename_i h
    have h := Bool.eq_false_iff.mpr h
    cases action a o s <;> simp [h]
    · cases route a o s <;> simp
      · rintro rfl; simp
      · rintro rfl; simp
      · constructor
        · rintro ⟨rfl,_⟩; rfl
        · rintro rfl; exact ⟨rfl,rfl⟩
    all_goals rintro rfl; simp; try split <;> simp

theorem lld_symbolic (a : Arch) (o : Options) (s : Site)
    (plain : s.eh = false) (lld : o.lld) (chosen : action a o s = .symbolic) :
    let k := if Mir.loader_type_site a s.kind then s.kind else (layout a).t.absolute
    emit a o s = .write ⟨.symbolic,s.address,s.sym.index,
      if a == .Sparc64 && s.address % 8 != 0 && k == 32 then 54 else k,s.addend⟩ := by
  have adjust (p k : Nat) : Mir.unaligned_type a true p k =
      (if a == .Sparc64 && p % 8 != 0 && k == 32 then 54 else k) := by
    cases a <;> first | rfl | simp [Mir.unaligned_type,layout]
    split <;> simp_all
  simp only [emit,plain,Bool.and_false,Bool.false_eq_true,ite_false,chosen,lld,adjust]
  rfl

theorem signed64 (z : Int) : -(2^63) ≤ signed z ∧ signed z < 2^63 ∧
    signed z % 2^64 = z % 2^64 := by unfold signed; omega

theorem fields (r : Request) (op : r.kind < 2^32) :
    r.record.info / 2^32 = r.index ∧ r.record.info % 2^32 = r.kind ∧
    r.record.site = r.site ∧ r.record.addend % 2^64 = r.addend % 2^64 := by
  simp only [Request.record,Nat.shiftLeft_eq,Nat.mul_comm r.index,← Nat.two_pow_add_eq_or_of_lt op]
  exact ⟨by omega,by omega,trivial,(signed64 _).2.2⟩

theorem narrow (a : Arch) (r : Request) (op : r.kind < 2^32)
    (site : r.site < 2^64) (idx : r.index < 2^32) :
    Typed r.record ∧ (Wire.Mir.issue (layout a).t r.record = none ↔
      ((layout a).t.width = 4 → r.site < 2^32 ∧ r.index < 2^24 ∧ r.kind < 2^8 ∧
        ((layout a).t.rel = false → -(2^31) ≤ signed r.addend ∧ signed r.addend < 2^32))) := by
  obtain ⟨sym,kind,_,_⟩ := fields r op
  refine ⟨⟨site,by omega,(signed64 _).1,(signed64 _).2.1⟩,?_⟩
  rw [acceptance,Fits,sym,kind]
  rfl

theorem selected (a : Arch) (o : Options) (fs : List (List Site)) (k : Lane) (r : Record) :
    r ∈ inLane k (runs a o fs) ↔
      ∃ file ∈ fs, ∃ s ∈ file, ∃ req, emit a o s = .write req ∧ req.lane = k ∧ req.record = r := by
  unfold inLane runs
  constructor
  · intro h
    obtain ⟨_,hm,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
    obtain ⟨_,hw,hr⟩ := List.mem_map.mp hh
    obtain ⟨hu,hk⟩ := List.mem_filter.mp hw
    obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp hu
    cases eq : emit a o s with
    | write req =>
      rw [eq] at e
      cases e
      exact ⟨f,hf,s,hs,req,eq,eq_of_beq hk,hr⟩
    | _ => simp [eq,Decision.row] at e
  · rintro ⟨f,hf,s,hs,req,e,hk,hr⟩
    refine List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨f,hf,rfl⟩,?_⟩
    refine List.mem_map.mpr ⟨(req.lane,req.record),List.mem_filter.mpr ⟨?_,by simp [hk]⟩,hr⟩
    exact List.mem_filterMap.mpr ⟨s,hs,by rw [e]; rfl⟩

open Store Portable in
theorem published (a : Arch) (o : Options) (fs : List (List Site)) (k : Lane)
    (img : Image) (tab : Span) (rs : List Record)
    (members : ∀ r ∈ rs, r ∈ inLane k (runs a o fs))
    (fit : ∀ r ∈ rs, Typed r ∧ Fits (layout a).t r)
    (arch : img.hdr.arch = (layout a).t)
    (file : read (Elf.bytes img.src.bytes) tab.base (data a rs).length = data a rs)
    (i : Nat) (r : Record) (hi : rs[i]? = some r) :
    ∃ xs ∈ fs, ∃ s ∈ xs, ∃ req, emit a o s = .write req ∧ req.lane = k ∧ req.record = r ∧
      Decoded (layout a).t req.record (Parity.decode img false tab i) := by
  obtain ⟨xs,hxs,s,hs,req,hreq,hk,hr⟩ := (selected a o fs k r).mp
    (members r (List.mem_iff_getElem?.mpr ⟨i,hi⟩))
  exact ⟨xs,hxs,s,hs,req,hreq,hk,hr,hr.symm ▸ publication a img tab false rs fit arch file i r hi⟩


/-- Generic TLS slot path. Transparent addended entries carry the explicit addend. -/
inductive Got where
  | tp (negated : Bool)
  | dtp | index | ld | descriptor (auth : Bool) | address
  deriving DecidableEq, Repr

structure Context where
  shared : Bool
  loader : Bool
  lazy : Bool

def tls (a : Arch) (o : Options) (c : Context) (s : Site) (plt : Bool) (got : Got) :
    List Record :=
  let f := s.sym
  let own := Mir.own_module_dynamic a o.lld c.shared o.pie
  let dyn := f.isGlobal && f.interpose
  let cod := (layout a).codes
  let p := s.address
  let mk := fun (addr index kind : Nat) (x : Int) =>
    Request.record ⟨.symbolic,addr,index,kind,x⟩
  let localOffset := Int.ofNat f.value - Int.ofNat o.tlsBase
  if plt && got != .descriptor false then [] else
  match got with
  | .tp negated =>
      let k := if negated then 37 else cod.tpoff
      if Mir.tpSlot dyn c.shared then
        if dyn then [mk p f.index k (if negated then 0 else s.addend)]
        else [mk p 0 k (if negated then -localOffset else localOffset+s.addend)]
      else []
  | .dtp => if Mir.dtpSlot dyn then [mk p f.index cod.dtpoff s.addend] else []
  | .index =>
      match Mir.indexSlots dyn c.loader own with
      | 2 => [mk p f.index cod.moduleId 0,mk (p+(layout a).t.width) f.index cod.dtpoff 0]
      | 1 => [mk p 0 cod.moduleId 0]
      | _ => []
  | .ld => if Mir.ldSlot c.loader own then [mk p 0 cod.moduleId 0] else []
  | .descriptor auth =>
      if Mir.descSlot plt (!auth) c.lazy then
        [mk p (if dyn then f.index else 0) (if auth then 1043 else cod.descriptor)
          (if dyn then 0 else localOffset)]
      else []
  | .address => []

theorem tls_pair (a : Arch) (o : Options) (c : Context) (s : Site)
    (d : s.sym.isGlobal && s.sym.interpose) :
    let cod := (layout a).codes
    let sym := s.sym.index
    tls a o c s false .index =
      [⟨s.address,sym*2^32+cod.moduleId,0⟩,⟨s.address+(layout a).t.width,sym*2^32+cod.dtpoff,0⟩] := by
  have u : (layout a).codes.moduleId < 2^32 := by cases a <;> decide
  have v : (layout a).codes.dtpoff < 2^32 := by cases a <;> decide
  simp only [tls,Bool.false_and,Bool.false_eq_true,ite_false,d,Mir.indexSlots,ite_true]
  simp only [Request.record,Nat.shiftLeft_eq,Nat.mul_comm s.sym.index,
    ← Nat.two_pow_add_eq_or_of_lt u,← Nat.two_pow_add_eq_or_of_lt v]
  rfl

theorem tls_local (a : Arch) (o : Options) (c : Context) (s : Site)
    (d : (s.sym.isGlobal && s.sym.interpose) = false) :
    tls a o c s false .index = tls a o c s false .ld ∧
    (tls a o c s false .ld).length =
      (if c.loader && Mir.own_module_dynamic a o.lld c.shared o.pie then 1 else 0) := by
  simp only [tls,Bool.false_and,Bool.false_eq_true,ite_false,d,Mir.indexSlots,Mir.ldSlot]
  cases c.loader <;> cases Mir.own_module_dynamic a o.lld c.shared o.pie <;> exact ⟨rfl,rfl⟩

theorem tls_descriptor (a : Arch) (o : Options) (c : Context) (s : Site) :
    let g := Got.descriptor false
    (tls a o c s false g ++ (if c.lazy then tls a o c s true g else [])).length = 1 ∧
      (tls a o c s false (.descriptor true)).length = 1 ∧
      tls a o c s true (.descriptor true) = [] := by
  cases c with
  | mk shared loader lazy => cases lazy <;> exact ⟨rfl,rfl,rfl⟩

theorem tls_local_tp (a : Arch) (o : Options) (c : Context) (s : Site) (neg : Bool)
    (d : (s.sym.isGlobal && s.sym.interpose) = false) :
    tls a o c s false (.tp neg) =
      if c.shared then
        [⟨s.address,if neg then 37 else (layout a).codes.tpoff,
          signed (if neg then (Int.ofNat o.tlsBase - Int.ofNat s.sym.value)
                  else Int.ofNat s.sym.value + s.addend - Int.ofNat o.tlsBase)⟩]
      else [] := by
  simp only [tls,Bool.false_and,Bool.false_eq_true,ite_false,d,Mir.tpSlot,Bool.false_or,
    Request.record,Nat.zero_shiftLeft,Nat.zero_or]
  cases c.shared <;> cases neg <;> simp <;> congr 1 <;> omega

/-- ABI classes that preserve the incoming type for symbolic sites.
SPARC's secondary relocation data occupies the upper 24 bits. -/
def preserves (a : Arch) (k : Nat) : Bool :=
  let pp := (decide (3 ≤ k ∧ k ≤ 6))
  match a with
  | .X86_64 => [32,33,10,2,24].contains k
  | .X86 => [38,2].contains k
  | .S390x => [5,23,19].contains k
  | .Sh4 | .Sh4Be => k == 2
  | .Ppc32 => pp || [25,78,73,26].contains k
  | .Ppc64 | .Ppc64V1 | .Ppc64Be =>
    [78,73,1,110,111,56,57,26,44].contains k || pp || decide (39 ≤ k ∧ k ≤ 42)
  | .M68k => [3,2,4].contains k
  | .LoongArch32 | .LoongArch64 => [8,9].contains k
  | .Sparc64 => [1,2,3,55,23,44,45,43,30,31,11,10,33,12,9,49,48,34,35,36,85,50,51,52,53].contains (k%256)
  | _ => false

theorem opcode (a : Arch) (k : Nat) :
    Mir.symbolic_type a k = if preserves a k then k else (layout a).t.absolute := by
  have mask : k &&& 255 = k%256 := Nat.and_two_pow_sub_one_eq_mod k 8
  unfold Mir.symbolic_type
  suffices Mir.loader_type_site a k = preserves a k by rw [this]
  cases a <;> try rfl
  all_goals apply Bool.eq_iff_iff.mpr
  all_goals simp [Mir.loader_type_site,Mir.loader_type_word,Mir.size_site,
    Mir.is_ppc64,Mir.is_loongarch,Mir.r_type,mask,preserves,or_assoc]

  all_goals by_cases h : 3 ≤ k <;> simp [h]

theorem typed_relative (a : Arch) (lld : Bool) (k : Nat) :
    Mir.typed_relative_site a lld k =
      ((a == .Sparc64 && [3,23].contains (k%256)) ||
        (!lld && [.Ppc64,.Ppc64Be,.Ppc64V1].contains a &&
          ([1,110,111,56,57].contains k || decide ((3 ≤ k ∧ k ≤ 6) ∨ (39 ≤ k ∧ k ≤ 42) ∨
             (128 ≤ k ∧ k ≤ 131) ∨ (136 ≤ k ∧ k ≤ 139))))) := by
  have mask : k &&& 255 = k%256 := Nat.and_two_pow_sub_one_eq_mod k 8
  -- All three PowerPC variants use the same absolute field test.
  have field : Mir.absolute_field k =
      ([1,110,111,56,57].contains k || decide ((3 ≤ k ∧ k ≤ 6) ∨ (39 ≤ k ∧ k ≤ 42) ∨
        (128 ≤ k ∧ k ≤ 131) ∨ (136 ≤ k ∧ k ≤ 139))) := by
    have gate (x y z : Bool) : (if x then y || z else z) = (x && y || z) := by cases x <;> rfl
    simp only [Mir.absolute_field,Mir.absolute34,gate,Bool.decide_or,Bool.decide_and]
    ac_rfl
  cases a <;> cases lld <;> try rfl
  all_goals simp [Mir.typed_relative_site,Mir.is_ppc64,Mir.r_type,mask,field]

theorem tp_types (a : Arch) (k : Nat) :
    Mir.tp_word a k = ((a == .Sparc64 && [72,73].contains k) ||
      ([.Ppc64,.Ppc64V1,.Ppc64Be,.Ppc32].contains a && k == 73)) := by
  by_cases h : k = 73
  · subst k; cases a <;> rfl
  · simp [Mir.tp_word,Mir.module_tls_word,h,Bool.and_left_comm]

theorem relative_width (a : Arch) (k : Nat) :
    Mir.relr_word_site a k =
      !((a == .X86_64 && k == 10) || (a == .Sparc64 && [3,23].contains (k%256))) := by
  rw [Mir.relr_word_site,typed_relative]
  apply Bool.eq_iff_iff.mpr
  by_cases h : k = 10 <;> simp [h] <;> cases a <;> simp

theorem excluded_ifunc (a : Arch) (s : Site) (own : s.sym.ifunc)
    (moving : s.sym.moving) (localBind : !s.sym.interpose)
    (noncanon : s.sym.canonical = false) (zero : s.addend = 0)
    (eligible : Mir.resolverArch a || s.sym.extraResolver) :
    base a s = false := by
  have h : s.sym.interpose = false := by simpa using localBind
  cases g : s.sym.isGlobal <;> cases m : Mir.resolverArch a <;>
    simp [base,Mir.rejectLocal,Mir.rejectGlobal,Mir.useBase,own,moving,noncanon,h,g,zero,m]
  all_goals simp [m] at eligible; simp [eligible]; try split <;> simp

theorem resolver (a : Arch) (o : Options) (s : Site)
    (p : o.pie) (plain : s.eh = false) (arch : Mir.eligible a)
    (res : ifunc a s.sym) (sym : symbolic a o s = false)
    (addr : base a s = false) (tp : Mir.tp_word a s.kind = false)
    (md : Mir.module_tls_word a s.kind = false) :
    emit a o s = .write ⟨.irelative,s.address,0,
      if a == .Ppc64V1 then 248 else (layout a).codes.irel,
      s.sym.resolver.getD s.sym.value + s.addend⟩ := by
  simp [emit,p,plain,action,Mir.piePath,addr,sym,tp,md,res,arch]

end Relr.Dynamic.Backend
