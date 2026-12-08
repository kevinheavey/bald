; Induction at an arbitrary static ELF relocation field. Compare the value
; in the incremental image with a fresh link at the same legal addresses.
; Kinds: absolute 64 and signed PC32/PLT32. A missing field denotes a section
; outside the live image; any reserved bytes at its old address are irrelevant.
(set-logic ALL)
(define-sort Word () (_ BitVec 64))
(declare-datatypes () ((Kind Absolute Pc32 Plt32)))
(declare-datatypes () ((Field Absent (Full (wide Word)) (Relative (narrow (_ BitVec 32))))))
(declare-datatypes () ((Revision (revision
  (live Bool) (bound Bool) (pin Word) (site Word) (addend Word) (kind Kind)))))
(define-fun target ((r Revision)) Word (ite (bound r) (pin r) (_ bv0 64)))
(define-fun fresh ((r Revision)) Field
  (ite (not (live r)) Absent
    (let ((s+a (bvadd (target r) (addend r))))
      (ite (= (kind r) Absolute) (Full s+a)
        (Relative ((_ extract 31 0) (bvsub s+a (site r))))))))
; The actual relative writer admits only an in-range signed displacement.
; Compare stored bits only after admission. Overflow is handled by the relinker.
(declare-const old Revision)
(declare-const now Revision)
(declare-const disk Field)
(declare-const old-ledger Bool)
(declare-const edited Bool)
(declare-const adopted Bool)
; The member ledger describes whether this reference's unique external
; provider was selected, including the case where a weak reference bound to zero.
(define-fun rebind () Bool (xor old-ledger (bound now)))
; A new/live section needs fresh placement. Changed inputs and admitted users
; of a moved address are re-placed. Previously selected weak readers are also
; adopted on a binding transition. The checks below keep these causes distinct.
(define-fun rewrite () Bool (or edited adopted (not (live old)) rebind))
; Model the writer in field width, in contrast with the fresh specification's
; full-width arithmetic followed by truncation. Target resolution supplies S.
(define-fun written () Field
  (ite (= (kind now) Absolute) (Full (bvadd (addend now) (target now)))
    (Relative (bvadd ((_ extract 31 0) (addend now))
      (bvsub ((_ extract 31 0) (target now)) ((_ extract 31 0) (site now)))))))
(define-fun published () Field (ite (not (live now)) Absent (ite rewrite written disk)))
(define-fun next-ledger () Bool (ite rebind (not old-ledger) old-ledger))
; Adapter contracts. The quiet signature covers RELA records and the section
; mapping. An unadopted surviving owner retains its placement. A changed
; visible pin requires reader closure or refusal; a moved implementation with
; a retained entry satisfies this check at the original pin.
(assert (=> (not edited) (and (= (kind old) (kind now)) (= (addend old) (addend now)))))
(assert (=> (and (live old) (live now) (not edited) (not adopted))
            (= (site old) (site now))))
(assert (=> (and (bound old) (bound now) (distinct (pin old) (pin now)) (live now))
            (or edited adopted)))
; Induction hypothesis for the incoming checksummed state and field.
(assert (= old-ledger (bound old)))
(assert (= disk (fresh old)))
(push)
; A surviving, unvisited field has the same full numeric target, site and
; addend. This is stronger than equality of the low 32 bits.
(assert (and (live now) (not rewrite)))
(assert (or (distinct (target now) (target old)) (distinct (site now) (site old))
            (distinct (addend now) (addend old)) (distinct (kind now) (kind old))))
(check-sat)
(pop)
(push)
; One whole edit preserves the observations used as the next induction
; hypothesis. The initial fresh link supplies them at history length zero.
(assert (or (distinct published (fresh now)) (distinct next-ledger (bound now))))
(check-sat)
(pop)
; Non-vacuity controls. The hypotheses allow an actual, observable rebind,
; a moved pin requiring closure, and the disappearance of a live field.
(push)
(assert (and (live old) (live now) (not (bound old)) (bound now)
             (not edited) (not adopted) (distinct disk published)))
(check-sat)
(pop)
(push)
(assert (and (live old) (live now) (bound old) (bound now) (not edited)
             (distinct (pin old) (pin now)) (distinct disk published)))
(check-sat)
(pop)
(push)
(assert (and (live old) (not (live now)) (distinct disk published)))
(check-sat)
(pop)
