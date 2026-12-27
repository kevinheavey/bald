import DynWireMir

/-! Site and loader decisions checked against Aeneas in DynBackendRefines and control/BackendRoutes. WordKinds proves what `useBase`, `symbolicWord` and the two `ifunc` functions describe. -/
namespace Relr.Dynamic.Backend
open Wire

def signed (x : Int) := (x+2^63)%2^64-2^63

namespace Mir

def is_ppc64 (a : Arch) : Bool :=
  ([.Ppc64,.Ppc64V1,.Ppc64Be].contains a)

def is_sh4 (a : Arch) : Bool :=
  ([.Sh4,.Sh4Be].contains a)

def is_arm (a : Arch) : Bool :=
  ([.Arm,.ArmBe].contains a)

def is_aarch64 (a : Arch) : Bool :=
  ([.Aarch64,.Aarch64Be].contains a)

def is_loongarch (a : Arch) : Bool :=
  ([.LoongArch64,.LoongArch32].contains a)

def is_riscv (a : Arch) : Bool :=
  ([.Riscv64,.Riscv32,.Riscv64Be,.Riscv32Be].contains a)

def r_type (k : Nat) : Nat :=
  (k &&& 255)

def absolute34 (k : Nat) : Bool :=
  (if (decide (128 ≤ k)) then ((decide (k ≤ 131)) || ((decide (136 ≤ k)) && (decide (k ≤ 139)))) else ((decide (136 ≤ k)) && (decide (k ≤ 139))))

def absolute_field (k : Nat) : Bool :=
  ((absolute34 k) || (([1,110,111,56,57].contains k) || (if (decide (3 ≤ k)) then ((decide (k ≤ 6)) || ((decide (39 ≤ k)) && (decide (k ≤ 42)))) else ((decide (39 ≤ k)) && (decide (k ≤ 42))))))

def size_site (a : Arch) (k : Nat) : Bool :=
  (if (a == .X86_64) then ([32,33].contains k) else ((a == .X86) && (k == 38)))

def loader_type_word (a : Arch) (k : Nat) : Bool :=
  if [.Sh4,.Sh4Be].contains a then k == 2 else
  if a == .S390x then k == 19 else
  if a == .Sparc64 then
    [1,2,3,55,23,44,45,43,30,31,11,10,33,12,9,49,48,34,35,36,85,50,51,52,53].contains (r_type k)
  else if a == .M68k then [3,2,4].contains k else
  if a == .Ppc32 then [78,73,26].contains k else
  let loong := is_loongarch a && [8,9].contains k
  let high := if decide (39 ≤ k) then decide (k ≤ 42) || loong else loong
  if is_ppc64 a then
    [78,73,1,110,111,56,57,26,44].contains k ||
      (if decide (3 ≤ k) then decide (k ≤ 6) || high else high)
  else loong

def loader_type_site (a : Arch) (k : Nat) : Bool :=
  let word := loader_type_word a k
  let s390 := if a == .S390x then [5,23].contains k || word else word
  let i386 := if a == .X86 then k == 2 || s390 else s390
  let extra := k == 25 || i386
  let power := if a == .Ppc32 then
      (if decide (3 ≤ k) then decide (k ≤ 6) || extra else extra)
    else i386
  size_site a k || (if a == .X86_64 then [10,2,24].contains k || power else power)

def got_address_site (a : Arch) (k : Nat) : Bool :=
  (if (a == .X86) then ((k == 15) || ((a == .S390x) && ([47,48].contains k))) else ((a == .S390x) && ([47,48].contains k)))

def module_tls_word (a : Arch) (k : Nat) : Bool :=
  ((a == .Sparc64) && ([72,73].contains k))

def tp_word (a : Arch) (k : Nat) : Bool :=
  let sparc := a == .Sparc64 && [72,73].contains k
  let ppc32 := if k == 73 then a == .Ppc32 || sparc else sparc
  [72,73].contains k && (module_tls_word a k ||
    (if k == 73 then is_ppc64 a || ppc32 else ppc32))

def typed_relative_site (a : Arch) (lld : Bool) (k : Nat) : Bool :=
  (if (a == .Sparc64) then (([3,23].contains (r_type k)) || (if lld then false else ((is_ppc64 a) && (absolute_field k)))) else (if lld then false else ((is_ppc64 a) && (absolute_field k))))

def relr_word_site (a : Arch) (k : Nat) : Bool :=
  (if (k != 10) then ((a != .Sparc64) || (!(typed_relative_site a true k))) else ((a != .X86_64) && ((a != .Sparc64) || (!(typed_relative_site a true k)))))

def unaligned_dynamic_word (a : Arch) (lld : Bool) (p : Nat) : Bool :=
  (if lld then ((a == .Sparc64) && (([.Ppc64,.Ppc64V1,.Sparc64,.Ppc32,.Ppc64Be].contains a) && (!(p % ((layout a).t.width) == 0)))) else (([.Ppc64,.Ppc64V1,.Sparc64,.Ppc32,.Ppc64Be].contains a) && (!(p % ((layout a).t.width) == 0))))

def symbolic_type (a : Arch) (k : Nat) : Nat :=
  (if (loader_type_site a k) then k else ((layout a).t.absolute))

def unaligned_type (a : Arch) (lld : Bool) (p : Nat) (k : Nat) : Nat :=
  let wide := if [.Ppc64,.Ppc64V1,.Ppc64Be].contains a then 43
    else if a == .Sparc64 then 54 else if a == .Ppc32 then 24 else k
  let word := if p % (layout a).t.width == 0 then k
    else if k != (layout a).t.absolute then k else wide
  let normal := if lld then (if a != .Sparc64 then k else word) else word
  if a == .Sparc64 then
    if k == 2 then (if (p &&& 1) != 0 then 55 else normal)
    else if k == 3 then (if (p &&& 3) != 0 then 23 else normal)
    else normal
  else if lld then normal else if is_ppc64 a then
    let half := if k == 3 then (if (p &&& 1) != 0 then 25 else normal) else normal
    if k == 1 then (if (p &&& 3) != 0 then 24 else half) else half
  else normal

def nopie_weak_words (a : Arch) (lld : Bool) : Bool :=
  (if lld then false else (if (is_arm a) then false else (if ([.S390x,.Sparc64].contains a) then false else ((a != .Aarch64) && (if ([.X86_64,.Riscv64,.X86,.Riscv32,.Riscv64Be,.Riscv32Be].contains a) then false else (!(is_loongarch a)))))))

def own_module_dynamic (a : Arch) (lld : Bool) (shared : Bool) (pie : Bool) : Bool :=
  (shared || (if lld then (!true) else (if (is_riscv a) then (!true) else (if (is_arm a) then (!true) else (if (is_loongarch a) then (!true) else (if (is_sh4 a) then (!(!pie)) else (!false)))))))

def relr_packable (align : Nat) (p : Nat) (_word : Nat) : Bool :=
  ((decide (2 ≤ align)) && ((p &&& 1) == 0))

inductive Route where
  | typed | unaligned | ordinary | packed
  deriving DecidableEq, Repr

inductive Action where
  | base | localTLS | symbolic | tp | irel | skip
  deriving DecidableEq, Repr

def resolverArch (a : Arch) : Bool :=
  ((is_arm a) || ((is_aarch64 a) || ((is_riscv a) || ((is_ppc64 a) || ([.X86_64,.X86,.Ppc64V1].contains a)))))

def eligible (a : Arch) : Bool :=
  ((is_arm a) || ((is_aarch64 a) || ((is_riscv a) || ((is_ppc64 a) || ([.X86_64,.X86,.Ppc64V1,.Sparc64,.Ppc32].contains a)))))

def rejectGlobal (a : Arch) (both canonical noninterpose relax resolver zero extra : Bool) : Bool :=
  let reject := resolver || (zero && extra)
  let inter := if noninterpose then reject
    else [.Ppc64,.Ppc64Be].contains a && (relax && reject)
  both && (if a == .Ppc64V1 then (if canonical then false else inter) else inter)

def baseGlobal (moving noninterpose dynamic empty assigned preserve : Bool) : Bool :=
  let allowed := !dynamic || !preserve
  let movable := if empty then allowed else if assigned then false else allowed
  moving && (if noninterpose then movable else dynamic && movable)

def rejectLocal (ifunc resolver zero extra canonical : Bool) : Bool :=
  (ifunc && (if resolver then (!canonical) else (zero && (extra && (!canonical)))))

def useBase (valid tp isGlobal rejectG globalBase rejectL undef absolute got : Bool) : Bool :=
  (if (!valid) then false else (if tp then false else (if isGlobal then (if rejectG then false else globalBase || got) else (if rejectL then false else (!undef && !absolute) || got))))

def ifuncGlobal (ifunc moving noninterpose power v2 relax canonical : Bool) : Bool :=
  (ifunc && (moving && (if noninterpose then (!canonical) else (power && (v2 && (relax && (!canonical)))))))

def ifuncLocal (ifunc undef canonical : Bool) : Bool :=
  (ifunc && (if undef then false else (!canonical)))

def symbolicWord (localSym invalid dynamic preempt interFunc relax power v2 weakWords weak interpose writable noText : Bool) : Bool :=
  if localSym then false else if invalid then false else
  let weakCase := weakWords && (weak && (interpose && (writable || noText)))
  let resolver := if relax then (if power then (if v2 then weakCase else true) else true) else true
  dynamic || (preempt || if interFunc then resolver else weakCase)

def route (typed unaligned packing wide aligned : Bool) : Route :=
  (if typed then .typed else (if unaligned then .unaligned else (if packing then (if wide then (if aligned then .packed else .ordinary) else .ordinary) else .ordinary)))

def piePath (base localTLS symbolic tp eligible resolver : Bool) : Action :=
  (if base then .base else (if localTLS then .localTLS else (if symbolic then .symbolic else (if tp then .tp else (if eligible && resolver then .irel else .skip)))))

def fixedPath (v1 x64 abs64 zero resolver symbolic base : Bool) : Action :=
  let normal : Action := if symbolic then (if base then .skip else .symbolic) else .skip
  let resolverPath := if zero then (if resolver then .irel else normal) else normal
  if v1 then resolverPath else if x64 then (if abs64 then resolverPath else normal) else normal

def tpSlot (dynamic shared : Bool) : Bool :=
  (dynamic || shared)

def dtpSlot (dynamic : Bool) : Bool :=
  dynamic

def indexSlots (dynamic loader own : Bool) : Nat :=
  (if dynamic then 2 else (if loader then (if own then 1 else 0) else 0))

def ldSlot (loader own : Bool) : Bool :=
  (loader && own)

def descSlot (plt plain lazy : Bool) : Bool :=
  (plt || (if plain then (!lazy) else true))

end Mir
end Relr.Dynamic.Backend
