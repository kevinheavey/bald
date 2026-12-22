import PeLinkImageProofs
import PeLinkRuntime

/-! Check a whole image, including the tables used at run time. Those
checks read their own form of the image's memory. Here it comes from a
checked view, and is proved to be the memory of `PeLinkImage`, before and after
the image moves. -/
namespace PeLink
open CoreLink Relr

/-- What the runtime checks read. The loader maps the headers too. -/
def View.memory (v : View) (b : ByteArray) : Memory :=
  { bytes := b, machine := v.machine, base := v.base, size := v.imageSize
    regions := #[⟨"",0,v.headerSize,0,v.headerSize,true,false,false⟩] ++ v.regions
    directories := v.directories, movable := !v.fixed
    rebased := Std.HashSet.ofList (v.relocations.toList.map (·.1)) }

private theorem covers_region {m : Mapped} {a n : Nat} (h : m.Covers a n) :
    ∃ r ∈ m.regions, m.region a n = some r ∧ r.address ≤ a ∧ a+n ≤ r.address+r.size := by
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  have ok := List.find?_some e
  simp only [decide_eq_true_eq] at ok
  exact ⟨r,List.mem_of_find?_eq_some e,e,ok⟩

/-- Both forms find the same section. -/
theorem region_agrees {b : ByteArray} {v : View} (h : Sound b v) {a n : Nat} (pos : 0 < n)
    (c : (v.mapped b).Covers a n) : (v.memory b).region? a n = (v.mapped b).region a n := by
  obtain ⟨r,hr,_,low,_⟩ := covers_region c
  have := ((sections_apart h).2 r hr).1
  have past : (decide (0 ≤ a) && decide (a+n ≤ 0+v.headerSize)) = false := by simp; omega
  simp only [Memory.region?,View.memory,← Array.find?_toList,Array.toList_append,List.cons_append,
    List.nil_append,List.find?_cons,past,Mapped.region,View.mapped]
  congr 1

private theorem byte_agrees {b : ByteArray} {v : View} (h : Sound b v) {a : Nat} (c : (v.mapped b).Covers a 1) :
    (v.memory b).byte a = some ((v.mapped b).byte a) := by
  obtain ⟨r,hr,e,low,high⟩ := covers_region c
  simp only [Memory.byte,region_agrees h Nat.one_pos c,e,Option.map_some,Mapped.byte,Option.bind_some,Region.position]
  congr 1
  by_cases s : a-r.address < r.stored
  · have inside : r.offset+(a-r.address) < b.size := by
      rcases h.placed.stored r hr with z | ⟨_,_,le,_⟩ <;> omega
    rw [ite_eq_left s,ite_eq_left (by omega)]
    simp [View.memory,View.mapped,Elf.bytes,inside,ByteArray.get!,ByteArray.get]
  · rw [ite_eq_right s,ite_eq_right (by omega)]

private theorem covers_part {m : Mapped} {a n c k : Nat} (h : m.Covers a n) (low : a ≤ c) (high : c+k ≤ a+n) :
    m.Covers c k := by
  obtain ⟨r,hr,_,_,_⟩ := covers_region h
  exact List.find?_isSome.mpr ⟨r,hr,by simp only [decide_eq_true_eq]; omega⟩

/-- Both forms hold the same numbers. -/
theorem number_agrees {b : ByteArray} {v : View} (h : Sound b v) : ∀ {n a : Nat}, (v.mapped b).Covers a n →
    (v.memory b).number? a n = some ((v.mapped b).number a n)
  | 0, _, _ => rfl
  | n+1, a, c => by
    have first := byte_agrees h (covers_part c (Nat.le_refl a) (by omega : a+1 ≤ a+(n+1)))
    have rest := number_agrees h (n := n) (covers_part c (by omega : a ≤ a+1) (by omega))
    have split : Store.read (v.mapped b).byte a (n+1) = (v.mapped b).byte a :: Store.read (v.mapped b).byte (a+1) n := by
      simp [Store.read,List.range_succ_eq_map,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]
    simp only [Memory.number?,first,rest,Mapped.number,split,value]
    rfl

private theorem width_agrees (b : ByteArray) (v : View) : (v.memory b).width = v.machine.width := by
  have each : ∀ m : Machine, (if m = .i386 then 4 else 8) = m.width := by
    intro m; cases m <;> rfl
  exact each v.machine

private theorem rebased_iff (b : ByteArray) (v : View) (a : Nat) :
    (v.memory b).rebased.contains a = true ↔ a ∈ v.relocations.toList.map (·.1) := by
  simp [View.memory,Std.HashSet.contains_ofList]

private theorem moved (x base low e : Nat) (h : low ≤ 2^e) :
    (((x : Int)+base-low)%2^e).toNat = (x+base+(2^e-low))%2^e := by
  have c : (2 : Int)^e = ((2^e : Nat) : Int) := by simp
  rw [c]
  generalize 2^e = k at h ⊢
  have s : (x : Int)+base-low = ((x+base+(k-low) : Nat) : Int)-k := by omega
  rw [s,Int.sub_emod_right,← Int.natCast_emod,Int.toNat_natCast]

/-- The runtime checks' idea of a pointer after loading is what the loader
leaves there, for each relocated field and each word it does not write.
So what they prove about pointers holds in the running program. -/
theorem loaded_agrees {b : ByteArray} {v : View} (h : Sound b v) (base : Nat)
    (found : String → ImportName → Nat) {a : Nat} (c : (v.mapped b).Covers a v.machine.width)
    (known : a ∈ v.relocations.toList.map (·.1) ∨
      ∀ s ∈ v.startupWrites, Apart (s,v.machine.width) (a,v.machine.width)) :
    (v.memory b).loaded base a = some (value (Store.read (v.loaded b base found) a v.machine.width)) := by
  have pos : 0 < v.machine.width := by cases v.machine <;> decide
  rw [Memory.loaded,width_agrees,number_agrees h c,Option.map_some]
  congr 1
  by_cases r : a ∈ v.relocations.toList.map (·.1)
  · rw [ite_eq_left ((rebased_iff b v a).mpr r)]
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp r
    have low : v.base ≤ 2^(8*v.machine.width) := Nat.le_trans (Nat.le_add_right ..) h.placed.base.2
    rw [rebase_value h base found hp,show (256 : Nat) = 2^8 from rfl,← Nat.pow_mul]
    exact moved _ base v.base _ low
  · rw [ite_eq_right fun e => r ((rebased_iff b v a).mp e)]
    have away := known.resolve_left r
    exact (untouched base found away).symm

/-- Read and check everything the system reads from a finished file. -/
def examine (b : ByteArray) : Result {x : View × Runtime // Sound b x.1 ∧ RuntimeFacts (x.1.memory b) x.2 ∧
    x.1.unwind = x.2.functions ∧ x.1.tls = x.2.tls} := do
  let ⟨v,h⟩ ← inspect b
  match e : (v.memory b).checkRuntime with
  | .error reason => .error reason
  | .ok r => return ⟨({ v with unwind := r.functions, tls := r.tls },r),
      ⟨⟨h.framed.dos,h.framed.aligned,h.framed.magic,h.framed.machine,h.framed.width,h.framed.room,h.framed.read,
          h.framed.complete,h.framed.fits,h.framed.reserved,h.framed.sum,h.framed.symbols⟩,
        ⟨h.placed.aligns,h.placed.header,h.placed.adjacent,h.placed.stored,h.placed.separate,h.placed.base,
          h.placed.commits,h.placed.entry⟩,
        ⟨h.directories.each,h.directories.debug⟩,h.imports,h.exports,
        ⟨h.relocations.blocks,h.relocations.pointers,h.relocations.fixed⟩,h.writes,h.slots,h.delayed⟩,
      Memory.checkRuntime_sound e,rfl,rfl⟩

end PeLink
