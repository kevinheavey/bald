import SystemLinkReloc

/-! The relocations of AArch64, with the numbers of the ELF for the Arm
64-bit Architecture document. -/
namespace SystemLink.AArch64
open Rule

/-- A 32-bit instruction with an immediate split into parts. -/
private def field (value : Value) (fit : Fit) (bits : Nat) (parts : List Part) (scale := 1) : Rule :=
  {value, width := 4, fit, bits, parts, scale}

/-- The 21-bit immediate of ADRP, in units of a page. -/
private def adrp (value : Value) (fit : Fit := .signed) : Rule := field value fit 33 [⟨12,2,29,0⟩,⟨14,19,5,0⟩]

/-- The byte offset of ADR. -/
private def adr (value : Value) : Rule := field value .signed 21 [⟨0,2,29,0⟩,⟨2,19,5,0⟩]

/-- A word offset of a branch or literal load. -/
private def words (value : Value) (count to : Nat) : Rule := field value .signed (count+2) [⟨2,count,to,0⟩] 4

/-- The 12-bit immediate of ADD, or of a load or store of `2^log` bytes. -/
private def low (value : Value) (log : Nat := 0) (fit : Fit := .wrap) : Rule :=
  field value fit 12 [⟨log,12-log,10,0⟩] (2^log)

/-- The second half of a 24-bit offset, for ADD with a shift. -/
private def high (value : Value) : Rule := field value .unsigned 24 [⟨12,12,10,0⟩]

/-- One halfword for MOVZ or MOVK. -/
private def move (value : Value) (group : Nat) (last : Bool) : Rule :=
  field value (if last then .unsigned else .wrap) (16*(group+1)) [⟨16*group,16,5,0⟩]

def rule : Nat → Option Rule
  | 257 => some (whole .address 8 .wrap)          -- ABS64
  | 258 => some (whole .address 4 .either)        -- ABS32
  | 259 => some (whole .address 2 .either)        -- ABS16
  | 260 => some (whole .relative 8 .wrap)         -- PREL64
  | 261 => some (whole .relative 4 .either)       -- PREL32
  | 262 => some (whole .relative 2 .either)       -- PREL16
  | 263 => some (move .address 0 true)            -- MOVW_UABS_G0
  | 264 => some (move .address 0 false)
  | 265 => some (move .address 1 true)
  | 266 => some (move .address 1 false)
  | 267 => some (move .address 2 true)
  | 268 => some (move .address 2 false)
  | 269 => some (move .address 3 true)
  | 273 => some (words .relative 19 5)            -- LD_PREL_LO19
  | 274 => some (adr .relative)                   -- ADR_PREL_LO21
  | 275 => some (adrp (.pageRelative 0))          -- ADR_PREL_PG_HI21
  | 276 => some (adrp (.pageRelative 0) .wrap)
  | 277 | 278 => some (low .pageOffset)           -- ADD_ABS_LO12_NC, LDST8
  | 284 => some (low .pageOffset 1)               -- LDST16
  | 285 => some (low .pageOffset 2)
  | 286 => some (low .pageOffset 3)
  | 299 => some (low .pageOffset 4)               -- LDST128
  | 279 => some (words .branch 14 5)              -- TSTBR14
  | 280 => some (words .branch 19 5)              -- CONDBR19
  | 282 | 283 => some (words .branch 26 0)        -- JUMP26, CALL26
  | 309 => some (words (.slotRelative .address) 19 5)          -- GOT_LD_PREL19
  | 311 => some (adrp (.slotPage .address 0))     -- ADR_GOT_PAGE
  | 312 => some (low (.slotLow .address) 3)       -- LD64_GOT_LO12_NC
  | 313 => some (field (.slotTable .address) .unsigned 15 [⟨3,12,10,0⟩] 8)   -- LD64_GOTPAGE_LO15
  | 314 => some (whole .branch 4 .signed)         -- PLT32
  | 315 => some (whole (.slotRelative .address) 4 .signed)     -- GOTPCREL32
  | 512 => some (adr (.slotRelative .general))    -- TLSGD_ADR_PREL21
  | 513 => some (adrp (.slotPage .general 0))     -- TLSGD_ADR_PAGE21
  | 514 => some (low (.slotLow .general))
  | 517 => some (adr (.slotRelative .module))     -- TLSLD_ADR_PREL21
  | 518 => some (adrp (.slotPage .module 0))
  | 519 => some (low (.slotLow .module))
  | 525 => some (move .templateOffset 1 false)    -- TLSLD_MOVW_DTPREL_G1_NC
  | 527 => some (move .templateOffset 0 false)
  | 528 => some (high .templateOffset)            -- TLSLD_ADD_DTPREL_HI12
  | 529 | 531 => some (low .templateOffset 0 .unsigned)
  | 530 | 532 => some (low .templateOffset)
  | 533 => some (low .templateOffset 1 .unsigned)
  | 534 => some (low .templateOffset 1)
  | 535 => some (low .templateOffset 2 .unsigned)
  | 536 => some (low .templateOffset 2)
  | 537 => some (low .templateOffset 3 .unsigned)
  | 538 => some (low .templateOffset 3)
  | 541 => some (adrp (.slotPage .threadOffset 0))             -- TLSIE_ADR_GOTTPREL_PAGE21
  | 542 => some (low (.slotLow .threadOffset) 3)
  | 543 => some (words (.slotRelative .threadOffset) 19 5)
  -- The program's own offsets are never negative.
  | 544 => some (move .threadOffset 2 true)       -- TLSLE_MOVW_TPREL_G2
  | 545 => some (move .threadOffset 1 true)
  | 546 => some (move .threadOffset 1 false)
  | 547 => some (move .threadOffset 0 true)
  | 548 => some (move .threadOffset 0 false)
  | 549 => some (high .threadOffset)              -- TLSLE_ADD_TPREL_HI12
  | 550 | 552 => some (low .threadOffset 0 .unsigned)
  | 551 | 553 => some (low .threadOffset)
  | 554 => some (low .threadOffset 1 .unsigned)
  | 555 => some (low .threadOffset 1)
  | 556 => some (low .threadOffset 2 .unsigned)
  | 557 => some (low .threadOffset 2)
  | 558 => some (low .threadOffset 3 .unsigned)
  | 559 => some (low .threadOffset 3)
  | 570 => some (low .threadOffset 4 .unsigned)
  | 571 => some (low .threadOffset 4)
  | 572 => some (low .templateOffset 4 .unsigned)
  | 573 => some (low .templateOffset 4)
  | 560 => some (words (.slotRelative .descriptor) 19 5)       -- TLSDESC_LD_PREL19
  | 561 => some (adr (.slotRelative .descriptor))
  | 562 => some (adrp (.slotPage .descriptor 0))
  | 563 => some (low (.slotLow .descriptor) 3)
  | 564 => some (low (.slotLow .descriptor))
  | _ => none

/-- NONE has a second number. The last two mark instructions of the code
for a TLS descriptor. -/
def marker (code : Nat) : Bool := [256,567,568,569].contains code

/-- Some Cortex-A53 processors compute a wrong address for this code, if
ADRP is one of the last two instructions of a page of 4 KiB: ADRP, then a
load or store, then as one of the next two a load or store of an unsigned
offset from the register that ADRP wrote. This is erratum 843419. The
processor needs a few more conditions, which are left out here. -/
def fragile (b : ByteArray) (p : Nat) : Bool :=
  let at_ := fun i => Relr.Elf.number b (p+4*i) 4
  let uses := fun i => at_ i &&& 0x3b000000 == 0x39000000 && at_ i / 32 % 32 == at_ 0 % 32
  at_ 0 &&& 0x9f000000 == 0x90000000 && at_ 1 &&& 0x0a000000 == 0x08000000 && (uses 2 || uses 3)

/-- No such code starts in the bytes from `p` to `stop`, the first of which
has this address. -/
def sturdy (b : ByteArray) (p stop addr : Nat) : Bool :=
  (List.range ((stop-p)/4096+2)).all fun i =>
    [0xff8,0xffc].all fun last =>
      let a := addr/4096*4096+4096*i+last
      a < addr || p+(a-addr)+12 > stop || !fragile b (p+(a-addr))

/-- Where all such code starts. -/
def fragiles (b : ByteArray) : List Nat :=
  ((List.range (b.size/4)).map (4*·)).filter (fragile b)

/-- The first address from `first` in steps of `align` that keeps code with
these positions away from the end of a page, if there is one. -/
def steer (at_ : List Nat) (align first : Nat) : Nat :=
  if at_.isEmpty then first else
    (((List.range (4096/align)).map fun i => first+align*i).find? fun a =>
      at_.all fun p => (a+p)%4096 < 0xff8).getD first

end SystemLink.AArch64
