#define _GNU_SOURCE
#include <cpuid.h>
#include <time.h>
#include <stdio.h>
#include <sched.h>
static double now(void) {
 struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t);
 return t.tv_sec + t.tv_nsec * 1e-9;
}
int main(void) {
 cpu_set_t allowed, pinned; sched_getaffinity(0,sizeof allowed,&allowed);
 CPU_ZERO(&pinned);
 for(int i=0;i<CPU_SETSIZE;i++)if(CPU_ISSET(i,&allowed)){CPU_SET(i,&pinned);break;}
 if(sched_setaffinity(0,sizeof pinned,&pinned))return 1;
 unsigned a,b,c,d, checksum=0;
 for(unsigned leaf=0;leaf<=4;leaf++) {
  if(leaf==2 || leaf==3)continue;
  for(int block=0;block<16;block++) {
   double start=now();
   for(int i=0;i<1000;i++){__cpuid_count(leaf,0,a,b,c,d);checksum^=a^b^c^d;}
   printf("%u,%d,%.3f\n",leaf,block,(now()-start)*1e6/1000);
  }
 }
 return checksum==0xdeadbeef;
}
