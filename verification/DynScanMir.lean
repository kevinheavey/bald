import DynWireMir

/-! Dispatch, GOT reservation and scan decisions checked against the extracted Rust. -/
namespace Relr.Dynamic.Scan.Mir
open Wire

def scanner : Arch → String
  | .X86_64 => "x86_64"
  | .Aarch64 => "aarch64"
  | .Riscv64 => "riscv64::<false>"
  | .X86 => "i386"
  | .Riscv32 => "riscv64::<true>"
  | .Sh4 => "sh4"
  | .Arm => "arm"
  | .S390x => "s390x"
  | .LoongArch64 => "loongarch64"
  | .LoongArch32 => "loongarch64"
  | .Ppc64 => "ppc64::<V2>"
  | .Ppc64V1 => "ppc64::<V1>"
  | .Sparc64 => "sparc64"
  | .M68k => "m68k"
  | .Aarch64Be => "aarch64"
  | .ArmBe => "arm"
  | .Riscv64Be => "riscv64::<false>"
  | .Riscv32Be => "riscv64::<true>"
  | .Sh4Be => "sh4"
  | .Ppc32 => "ppc32"
  | .Ppc64Be => "ppc64::<V2Be>"

def gotCode : Arch → Nat
  | .X86_64 => 27
  | .X86 => 3
  | .Aarch64 | .Aarch64Be => 315
  | .Arm | .ArmBe => 26
  | .Riscv32 | .Riscv32Be | .Riscv64 | .Riscv64Be => 41
  | .Sh4 | .Sh4Be => 160
  | .S390x => 24
  | .LoongArch32 | .LoongArch64 => 75
  | .Ppc64 | .Ppc64Be | .Ppc64V1 => 15
  | .Ppc32 => 15
  | .Sparc64 => 13
  | .M68k => 10

def reserved : Arch → Nat
  | .Ppc32 | .Sparc64 => 1
  | .Aarch64 | .Aarch64Be | .Ppc64 | .Ppc64Be | .Ppc64V1 | .Riscv64 | .Riscv32 | .Riscv64Be | .Riscv32Be => 1
  | .S390x => 3
  | _ => 0

def reserve (a : Arch) (lld : Bool) :=
  if !lld && [.Arm,.ArmBe].contains a then 3 else
  if !lld && [.LoongArch32,.LoongArch64].contains a then 1 else
  if lld && [.Aarch64,.Aarch64Be].contains a then 0 else
  -- `_DYNAMIC`, which uClibc-ng reads.
  if a == .M68k then 1 else
  reserved a

def sectionRoute (dropped merged eh debug alloc : Bool) :=
  (if dropped then 0 else (if merged then 0 else (if eh then 1 else (if debug then 2 else (if alloc then 2 else 0)))))

def bad (loose outside : Bool) :=
  (loose && outside)

def remember (debug alloc absolute : Bool) :=
  (if debug then (alloc && absolute) else absolute)

def collect (enabled hook direct ppc64 v2 strict absolute globalIfunc : Bool) :=
  (enabled && (hook && (if direct then (if absolute then (!globalIfunc) else true) else (if ppc64 then (if v2 then (if strict then (if absolute then (!globalIfunc) else true) else true) else true) else true))))

def push (anywhere alloc target lld pic absolute directWord : Bool) :=
  (if anywhere then (target && (if alloc then (lld || (if pic then (if absolute then (!directWord) else true) else true)) else true)) else (alloc && (target && (if alloc then (lld || (if pic then (if absolute then (!directWord) else true) else true)) else true))))

def direct (machine : Nat) (nonzero v2 preemptible wordZero : Bool) :=
  (if nonzero then false else (if ([3,40].contains machine) then wordZero else (if (machine == 20) then preemptible else (if (machine == 21) then v2 else ([62,243].contains machine)))))

def note (global dynamic : Bool) :=
  (global && dynamic)

def noteDeferred (global deferred : Bool) := global && deferred

def surviving (same consumed : Bool) := same && !consumed

def warnDeferred (empty : Bool) := !empty

def importRoute (slot addends auth : Bool) :=
  (if slot then 1 else (if addends then 0 else (if auth then 0 else 2)))

def special (addr valid global imported : Bool) :=
  (addr && (valid && (if (!global) then false else imported)))

def descriptors (empty allocated : Bool) :=
  (if empty then false else allocated)

def extra (v1 ppc32 empty : Bool) :=
  (v1 || (ppc32 && (!empty)))

def gotResolver (addr zero resolver global loader imported : Bool) :=
  (addr && (if (!zero) then false else (resolver && ((!global) || (!(loader && imported))))))

end Relr.Dynamic.Scan.Mir
