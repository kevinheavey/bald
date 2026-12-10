# CHECK-DAG:      [[#%x, ADDR:]]       4 OBJECT  GLOBAL DEFAULT    2 tin
# CHECK-DAG:      [[#%x, ADDR + 4]]    4 OBJECT  GLOBAL DEFAULT    2 dipsy
# CHECK-DAG:      [[#%x, ADDR + 8]]    4 OBJECT  GLOBAL DEFAULT    2 pat

.globl _start
_start:
  movl $pat, %ecx
  movl $dipsy, %ebx
  movl $tin, %eax
