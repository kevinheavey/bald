// Decode-only benchmark. No LLVM compilation, file I/O or encoder in the timer.
#include "llvm/Support/JSON.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Error.h"
#include <chrono>
#include <map>
#include <vector>
using namespace llvm;
static Error fail(const Twine &s) { return createStringError(inconvertibleErrorCode(), s); }
#include "protocol.h"
int main(int argc, char **argv) {
  if (argc != 3) return 1;
  auto a = MemoryBuffer::getFile(argv[1]), b = MemoryBuffer::getFile(argv[2]);
  if (!a || !b) return 1;
  volatile size_t sink = 0;
  for (int trial = 0; trial < 32; ++trial) {
    double times[2];
    for (int order = 0; order < 2; ++order) {
      int kind = (trial + order) % 2;
      auto start = std::chrono::steady_clock::now();
      for (int repeat = 0; repeat < 10; ++repeat) {
        if (kind == 0) {
          auto q = json::parse((*a)->getBuffer());
          if (!q) { consumeError(q.takeError()); return 2; }
          sink += q->getAsObject()->getArray("modules")->size();
        } else {
          auto q = wire::parse((*b)->getBuffer());
          if (!q) { consumeError(q.takeError()); return 2; }
          sink += q->modules.size();
        }
      }
      times[kind] = std::chrono::duration<double,std::micro>(std::chrono::steady_clock::now()-start).count()/10;
    }
    if (trial) outs() << times[0] << "," << times[1] << "\n";
  }
  return sink == 0;
}
