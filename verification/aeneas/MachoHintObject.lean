import MachoHintCode
import MachoHintRanges

/-! The optimization hints of a whole object, from its sections and their places to the bytes of the image. -/
open Aeneas Aeneas.Std Result bald_macho_loh
open MachoLink.Meaning (Area Loosened Separate isPages)
open MachoHintSpots (Spot Free)
open MachoHintFind MachoHintCode MachoHints
namespace MachoHintObject
set_option linter.unusedSimpArgs false

/-- What layout gives an object, and the bytes of the image before its hints are carried out. -/
structure Setting where
  inputs : HintInputs
  folds : bald_macho_folds.Folds
  object : bald_macho_ids.ObjectId
  sections : List bald_macho_input.MachoSection
  /-- Where layout has put each section. -/
  places : bald_macho_ids.InputSectionId → Option bald_macho_core.Placement
  start : List Std.U8

namespace Setting
variable (t : Setting)

/-- Section `i` has code at `f` in this part of the file, for the address `a`, and doesn't share it. -/
structure Has (i : Nat) (s : bald_macho_input.MachoSection) (f a : Nat) : Prop where
  at_ : t.sections[i]? = some s
  code : MachoHintRanges.code s = true
  goes : ∃ k f' a', k.val = i ∧ goes t.inputs.out_secs.val t.places k = some (f',a') ∧ f'.val = f ∧ a'.val = a ∧ t.folds ⟨t.object,k⟩ = false
  inside : t.inputs.within.start.val ≤ f ∧ f < t.inputs.within.end.val

/-- What holds of a real link. `cell` knows the cells of the image that hold an address of it. -/
structure Sound (cell : Nat → Option Int) : Prop where
  placed : ∀ k, bald_macho_core.MachoPlacements.get t.inputs.placements ⟨t.object,k⟩ = ok (t.places k)
  few : t.sections.length ≤ Std.U32.max
  /-- The sections of an object have addresses of their own, below 2^64. -/
  addresses : ∀ (i j : Nat) s u, i ≠ j → t.sections[i]? = some s → t.sections[j]? = some u → MachoHintRanges.code s = true →
    MachoHintRanges.code u = true → s.addr.val+s.size.val ≤ u.addr.val ∨ u.addr.val+u.size.val ≤ s.addr.val
  whole : ∀ s ∈ t.sections, s.addr.val+s.size.val < 2^64
  /-- Layout gives them places of their own. -/
  files : ∀ i j s u f a g b, i ≠ j → t.Has i s f a → t.Has j u g b → f+s.size.val ≤ g ∨ g+u.size.val ≤ f
  low : ∀ i s f a, t.Has i s f a → a+s.size.val < 2^62
  names : ∀ s ∈ t.inputs.out_secs.val, s.sectname.toByteArray.size ≤ Std.Usize.max
  /-- A slot that dyld only slides is outside of the code, and holds what it points to. -/
  got : ∀ slot ∈ t.inputs.rebased_slots.keys, ∀ s ∈ t.inputs.out_secs.val, s.zerofill = false → bald_macho_core.OutSec.is_section s .Got = ok true →
    s.addr.val ≤ slot.val → let k := s.offset.val+(slot.val-s.addr.val)
      slot.val < 2^62 ∧ (∀ i u f a, t.Has i u f a → k+8 ≤ f ∨ f+u.size.val ≤ k) ∧
        let n := Stub.unsigned ((t.start.drop k).take 8); (n ≠ 0 → cell slot.val = some (n : Int))

def world (v : alloc.vec.Vec Row) : World := ⟨t.inputs,t.folds,t.object,v,t.places,t.start⟩

end Setting

variable {t : Setting} {cell : Nat → Option Int}

private theorem narrow (k : Std.Usize) (h : k.val ≤ Std.U32.max) : (UScalar.cast .U32 k : Std.U32).val = k.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac

/-- A row for a section. -/
private theorem row_is {k : Std.Usize} {s : bald_macho_input.MachoSection} (fits : s.addr.val+s.size.val < 2^64) :
    ∃ e, MachoHintRanges.row (k,s) = some (s.addr,e,k) ∧ e.val = s.addr.val+s.size.val := by
  have sum := U64.checked_add_bv_spec s.addr s.size
  unfold MachoHintRanges.row
  cases e : U64.checked_add s.addr s.size with
  | none => rw [e] at sum; simp only at sum; scalar_tac
  | some z => rw [e] at sum; exact ⟨z,rfl,sum.2.1⟩

theorem spot_of (sound : t.Sound cell) {v : alloc.vec.Vec Row}
    (rows : ∀ r : Row, r ∈ v.val ↔ ∃ s, t.sections[r.2.2.val]? = some s ∧ MachoHintRanges.code s = true ∧ MachoHintRanges.row (r.2.2,s) = some r)
    {r : Row} (mem : r ∈ v.val) {p : Spot} (is : (t.world v).spot r = some p) :
    ∃ s f a, t.Has r.2.2.val s f a ∧ p = ⟨⟨s.addr.val,s.size.val,a⟩,f⟩ := by
  obtain ⟨s,at_,code,row⟩ := (rows r).mp mem
  have i_lt := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨e,row',e_is⟩ := row_is (k := r.2.2) (sound.whole s (List.mem_of_getElem? at_))
  rw [row] at row'
  obtain ⟨x,y,k⟩ := r
  obtain ⟨rfl,rfl⟩ : x = s.addr ∧ y = e := by simpa using row'
  have k_is := narrow k (by have := sound.few; dsimp only at i_lt; omega)
  unfold World.spot at is
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at is
  obtain ⟨⟨f,a⟩,go,is⟩ := is
  dsimp only at is
  split_ifs at is with h
  obtain rfl := Option.some.inj is
  refine ⟨s,f.val,a.val,⟨at_,code,⟨_,f,a,k_is,go,rfl,rfl,h.2.2⟩,h.1,h.2.1⟩,?_⟩
  simp only [e_is,Nat.add_sub_cancel_left]

/-- The pieces of the proof about `ObjectCode` are the sections. -/
theorem spot_iff (sound : t.Sound cell) {v : alloc.vec.Vec Row}
    (rows : ∀ r : Row, r ∈ v.val ↔ ∃ s, t.sections[r.2.2.val]? = some s ∧ MachoHintRanges.code s = true ∧ MachoHintRanges.row (r.2.2,s) = some r)
    (p : Spot) : p ∈ (t.world v).spots ↔ ∃ i s f a, t.Has i s f a ∧ p = ⟨⟨s.addr.val,s.size.val,a⟩,f⟩ := by
  have max : Std.U32.max ≤ Std.Usize.max := by scalar_tac
  rw [World.spots,List.mem_filterMap]
  constructor
  · rintro ⟨r,mem,is⟩
    obtain ⟨s,f,a,has,e⟩ := spot_of sound rows mem is
    exact ⟨_,s,f,a,has,e⟩
  · rintro ⟨i,s,f,a,has,rfl⟩
    obtain ⟨k,f',a',k_is,go,rfl,rfl,own⟩ := has.goes
    have i_lt := (List.getElem?_eq_some_iff.mp has.at_).1
    have few := sound.few
    let n : Std.Usize := UScalar.ofNatCore i (by scalar_tac)
    have n_is : n.val = i := rfl
    obtain ⟨e,row,e_is⟩ := row_is (k := n) (sound.whole s (List.mem_of_getElem? has.at_))
    refine ⟨(s.addr,e,n),(rows _).mpr ⟨s,has.at_,has.code,row⟩,?_⟩
    have same : (UScalar.cast .U32 n : Std.U32) = k := UScalar.eq_of_val_eq (by rw [narrow n (by omega),n_is,k_is])
    unfold World.spot
    simp only [same,Setting.world,go,Option.bind_eq_bind,Option.bind_some,has.inside.1,has.inside.2,own,and_self,ite_true,e_is,
      Nat.add_sub_cancel_left]

theorem sound_world (sound : t.Sound cell) {v : alloc.vec.Vec Row} (sorted : v.val.Pairwise fun r s => r.1.val ≤ s.1.val)
    (own : v.val.Pairwise fun r s => r.2.2 ≠ s.2.2)
    (rows : ∀ r : Row, r ∈ v.val ↔ ∃ s, t.sections[r.2.2.val]? = some s ∧ MachoHintRanges.code s = true ∧ MachoHintRanges.row (r.2.2,s) = some r) :
    (t.world v).Sound cell := by
  have iff := spot_iff sound rows
  refine ⟨sound.placed,sorted,fun r hr => ?_,?_,sound.names,fun p hp => ?_,fun slot hs s mem filled got before => ?_⟩
  · obtain ⟨s,at_,_⟩ := (rows r).mp hr
    have := (List.getElem?_eq_some_iff.mp at_).1
    have := sound.few; omega
  · unfold MachoHintSpots.Apart World.spots
    rw [List.pairwise_filterMap]
    refine own.imp_of_mem fun {r r'} hr hr' ne p hp q hq => ?_
    obtain ⟨s,f,a,has,rfl⟩ := spot_of sound rows hr hp
    obtain ⟨u,g,b,has',rfl⟩ := spot_of sound rows hr' hq
    have ne : r.2.2.val ≠ r'.2.2.val := fun e => ne (UScalar.eq_of_val_eq e)
    exact ⟨sound.addresses _ _ _ _ ne has.at_ has'.at_ has.code has'.code,sound.files _ _ _ _ _ _ _ _ ne has has'⟩
  · obtain ⟨i,s,f,a,has,rfl⟩ := (iff p).mp hp
    exact sound.low i s f a has
  · obtain ⟨small,apart,holds⟩ := sound.got slot hs s mem filled got before
    refine ⟨small,fun p hp => ?_,holds⟩
    obtain ⟨i,u,f,a,has,rfl⟩ := (iff p).mp hp
    exact apart i u f a has

/-- The hints of an object as the claim has them, by the addresses of the object. -/
def hintsOf (o : bald_macho_input.MachoObject) : List (Nat × List Nat) := o.optimization_hints.val.map fun h => told h.kind h.args

/-- The bytes of the image when the hints of an object have been carried out. -/
def Leaves (o : bald_macho_input.MachoObject) (c : Option ObjectCode) (start after : List Std.U8) : Prop :=
  match c with
  | none => after = start
  | some c => ∃ n d, carry_out_all ObjectCode.Insts.Bald_macho_lohCode c (alloc.vec.Vec.deref o.optimization_hints) = ok (n,d) ∧
      d.out.bytes.ptr.val = after

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by rwa [bind_ok] at h⟩
  | vis e k => simp at h
  | div => simp at h

/-- `object_code` only puts its arguments together. -/
theorem code_is {out inputs id o folds c} (run : object_code out inputs id o folds = ok (some c)) :
    ∃ v, code_ranges o = ok v ∧ c = ⟨out,inputs,folds,id,v,none⟩ := by
  unfold object_code at run
  obtain ⟨b,_,run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  obtain ⟨b,_,run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
  obtain ⟨v,ranges,run⟩ := bound run
  exact ⟨v,ranges,by simpa using run.symm⟩

private theorem unsigned_inj : ∀ {l m : List Std.U8}, l.length = m.length → Stub.unsigned l = Stub.unsigned m → l = m
  | [], [], _, _ => rfl
  | a :: l, b :: m, len, e => by
    have : a.val < 256 := by scalar_tac
    have : b.val < 256 := by scalar_tac
    simp only [Stub.unsigned] at e
    rw [UScalar.eq_of_val_eq (show a.val = b.val by omega),unsigned_inj (by simpa using len) (show Stub.unsigned l = Stub.unsigned m by omega)]

/-- Equal words have equal bytes. -/
private theorem same_byte {l m : List Std.U8} {k b : Nat} (len : l.length = m.length) (e : LeFields.word l k = LeFields.word m k) (low : k ≤ b)
    (high : b < k+4) : l[b]? = m[b]? := by
  have := unsigned_inj (by simp [len]) e
  have := congrArg (·[b-k]?) this
  simpa [List.getElem?_take,show b-k < 4 by omega,List.getElem?_drop,show k+(b-k) = b by omega] using this

/-- **The hints of an object, carried out.** Each section that has code in this part of the file is afterwards as the claim about whole
links allows (`Loosened`), and no byte changes but those of instructions that hints name. `every` are the hints that the claim knows of the section. -/
theorem object_hints (sound : t.Sound cell) {out : bald_parallel_write.image.ImageMut} (bytes : out.bytes.ptr.val = t.start)
    {o : bald_macho_input.MachoObject} (sections : o.sections.val = t.sections)
    (few : 2*o.optimization_hints.val.length ≤ Std.Usize.max) {c} (run : object_code out t.inputs t.object o t.folds = ok c) :
    ∃ after, Leaves o c t.start after ∧ after.length = t.start.length ∧
      (∀ b, (∀ i s f a, t.Has i s f a → ∀ h ∈ hintsOf o, ∀ x ∈ h.2, s.addr.val ≤ x → x+4 ≤ s.addr.val+s.size.val →
        b < f+(x-s.addr.val) ∨ f+(x-s.addr.val)+4 ≤ b) → after[b]? = t.start[b]?) ∧
      ∀ i s f a, t.Has i s f a → let mine := (⟨s.addr.val,s.size.val,a⟩ : Area).mine (hintsOf o)
        Separate (mine.filter fun h => !isPages h) → ∀ every, (∀ h ∈ mine, h ∈ every) →
        (∀ h ∈ every, isPages h = false → h ∈ mine ∨ ∀ g ∈ mine, isPages g = false → ∀ x ∈ h.2, x ∉ g.2) →
        (∀ h ∈ every, ∀ x ∈ h.2, (s.addr.val+x)%4 = 0 ∧ x+4 ≤ s.size.val) →
          ∃ skipped, Loosened cell every a (fun x => LeFields.word t.start (f+x)) (fun x => LeFields.word after (f+x)) skipped := by
  cases c with
  | none =>
    refine ⟨t.start,rfl,rfl,fun _ _ => rfl,fun i s f a _ _ every _ _ _ => ⟨[],?_,?_,by simp⟩⟩
    · exact fun _ _ _ => .inl fun _ _ => rfl
    · exact fun _ _ _ _ _ => rfl
  | some c =>
  obtain ⟨v,ranges,rfl⟩ := code_is run
  obtain ⟨v',ranges',sorted,own,rows⟩ := MachoHintRanges.ranges_is o
  obtain rfl : v = v' := by rw [ranges] at ranges'; simpa using ranges'
  rw [sections] at rows
  have iff := spot_iff sound rows
  have good := sound_world sound sorted own rows
  have fine : (t.world v).Fine ⟨out,t.inputs,t.folds,t.object,v,none⟩ :=
    ⟨rfl,rfl,rfl,rfl,by rw [bytes]; rfl,fun i _ => by rw [bytes]; rfl,by simp⟩
  have deref : (alloc.vec.Vec.deref o.optimization_hints).val = o.optimization_hints.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨n,d,all,fine',others,loose⟩ := hints_loosened (code_lawful good) (by
    rintro _ _ ⟨p,mp,rfl⟩ ⟨q,mq,rfl⟩
    by_cases e : p = q
    · exact .inl (by rw [e])
    · refine .inr fun a ha hb => ?_
      have := (MachoHintSpots.pick good.apart mp mq e).1
      have := ha.1; have := ha.2; have := hb.1; have := hb.2
      omega) _ fine (alloc.vec.Vec.deref o.optimization_hints) (by rw [deref]; exact few)
  rw [deref] at others loose
  have len : d.out.bytes.ptr.val.length = t.start.length := fine'.length
  refine ⟨d.out.bytes.ptr.val,⟨n,d,all,rfl⟩,len,fun b clear => ?_,fun i s f a has alone every known rest lies => ?_⟩
  · by_cases free : Free (t.world v).spots b
    · exact fine'.others b free
    · simp only [MachoHintSpots.Free,not_forall,not_or,Nat.not_lt,Nat.not_le] at free
      obtain ⟨x,k,at_,low,high⟩ := free
      obtain ⟨_,p,mem,holds,k_is⟩ := MachoHintSpots.field_some at_
      obtain ⟨i,s,f,a,has,rfl⟩ := (iff p).mp mem
      have same := others x fun h hh hx => by
        have := clear i s f a has _ (List.mem_map_of_mem hh) x hx holds.1 holds.2
        dsimp only at k_is; omega
      refine same_byte len ?_ low high
      simpa only [World.words,MachoHintSpots.words,at_,Option.elim_some,bytes] using same
  · obtain ⟨skipped,h⟩ := loose _ ⟨_,(iff _).mpr ⟨i,s,f,a,has,rfl⟩,rfl⟩ alone every known rest
    refine ⟨skipped,h.congr fun g hg x hx => ?_⟩
    obtain ⟨whole,inside⟩ := lies g hg x hx
    have at_ := MachoHintSpots.field_at good.apart ((iff _).mpr ⟨i,s,f,a,has,rfl⟩) (a := s.addr.val+x) ⟨by dsimp only; omega,by dsimp only; omega⟩ whole
    simp only [Area.view,show x < s.size.val by omega,ite_true,World.words,MachoHintSpots.words,at_,Option.elim_some,Nat.add_sub_cancel_left,
      bytes,and_self]

#print axioms object_hints
end MachoHintObject
