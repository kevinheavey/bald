import MachoLinkClaim

/-! Change one bit at a time of a finished image, and see whether it still counts as right. The arguments are the number of
changes, the image, and those of the linker. The image must have no signature, which would give any change away. This
prints the section or table of each change that nobody notices. -/
open CoreLink MachoLink MachoLink.Meaning

def main : List String → IO Unit
  | count::path::args => do
    let some count := count.toNat? | throw (IO.userError "the first argument is not a number")
    let l ← get (Link.make (← readJob { lax := true } args))
    let b ← IO.FS.readBinFile path
    let audit := fun b => l.audit (fun x => .ok (l.find x)) b
    let _ ← get (audit b)
    let v ← get (MachoLink.check b)
    let c ← get (Runtime.check b (v.pointers.toList.filter (·.stage == .start)))
    -- What lies between pieces means nothing.
    let im := l.find (seen b v c.val)
    let spans := l.spans im
    let covered := fun (a : Nat) => spans.any fun s => s.start ≤ a && a < s.start+s.size
    let made := ["__stubs","__got","__unwind_info","__eh_frame","__la_symbol_ptr","__stub_helper","__init_offsets","__thread_ptrs","__objc_stubs"]
    let parts := [("header",0,v.headers,fun (_ : Nat) => "")] ++
      (v.sections.toList.filter (!·.zero)).map (fun s => (s.segment++","++s.name,s.offset,s.size,fun k =>
        if made.contains s.name || covered (s.address+k) then "" else " padding")) ++
      v.tables.toList.map fun t => (t.name,t.offset,t.size,fun _ => "")
    let places := (parts.flatMap fun (name,p,n,kind) => (List.range n).map fun k => (name++kind k,k,p+k)).toArray
    let count := min count places.size
    let tasks ← (List.range count).mapM fun i => IO.asTask do
      let (name,k,p) := places[(2*i+1)*places.size/(2*count)]!
      let damaged := b.set! p (b.get! p ^^^ (1 <<< UInt8.ofNat ((5*i+3)%8)))
      return if (audit damaged).isOk then some s!"{name} {k}" else none
    let mut passed := 0
    for t in tasks do
      if let some p ← IO.ofExcept t.get then
        IO.println p
        passed := passed+1
    IO.println s!"{count-passed} of {count} changes noticed"
  | _ => throw (IO.userError "missing arguments")
