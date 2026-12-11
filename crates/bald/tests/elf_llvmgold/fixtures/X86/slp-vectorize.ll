; test that the vectorizer is run.
; CHECK: fadd <4 x float>

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @f(ptr nocapture %x) {
  %tmp = load float, ptr %x, align 4
  %add = fadd float %tmp, 1.000000e+00
  store float %add, ptr %x, align 4
  %arrayidx1 = getelementptr inbounds float, ptr %x, i64 1
  %tmp1 = load float, ptr %arrayidx1, align 4
  %add2 = fadd float %tmp1, 1.000000e+00
  store float %add2, ptr %arrayidx1, align 4
  %arrayidx3 = getelementptr inbounds float, ptr %x, i64 2
  %tmp2 = load float, ptr %arrayidx3, align 4
  %add4 = fadd float %tmp2, 1.000000e+00
  store float %add4, ptr %arrayidx3, align 4
  %arrayidx5 = getelementptr inbounds float, ptr %x, i64 3
  %tmp3 = load float, ptr %arrayidx5, align 4
  %add6 = fadd float %tmp3, 1.000000e+00
  store float %add6, ptr %arrayidx5, align 4
  ret void
}
