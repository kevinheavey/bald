// Threads, thread-local storage and atomics, with zstd's own worker threads.
#include <atomic>
#include <condition_variable>
#include <cstdio>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
#include <zstd.h>

std::atomic<int> made, destroyed, total;
struct Counted {
  std::string text = "thread";
  Counted() { made++; }
  ~Counted() { destroyed++; }
};
thread_local Counted counted;
thread_local int plain = 7;
thread_local int zero[1000];
static std::once_flag once;
static std::mutex lock;
static std::condition_variable ready;
static int waiting;

static void work(int n) {
  std::call_once(once, [] { std::puts("once"); });
  counted.text += std::to_string(n);
  plain += n;
  zero[999] += plain;
  {
    std::unique_lock held(lock);
    if (++waiting == 4) ready.notify_all();
    ready.wait(held, [] { return waiting == 4; });
  }
  total += zero[999] * 100 + int(counted.text.size());
}

int main() {
  std::vector<std::thread> threads;
  for (int i = 0; i < 4; i++) threads.emplace_back(work, i);
  for (auto &t : threads) t.join();
  std::printf("threads %d %d %d %d\n", made.load(), destroyed.load(), total.load(), plain);
  std::string text, packed(1 << 21, 0), restored(3 << 20, 0);
  while (text.size() < restored.size()) text += std::to_string(text.size() * 7919 % 10007);
  text.resize(restored.size());
  ZSTD_CCtx *c = ZSTD_createCCtx();
  size_t set = ZSTD_CCtx_setParameter(c, ZSTD_c_nbWorkers, 3);
  size_t n = ZSTD_compress2(c, packed.data(), packed.size(), text.data(), text.size());
  size_t m = ZSTD_isError(n) ? n : ZSTD_decompress(restored.data(), restored.size(), packed.data(), n);
  std::printf("zstd %d %d\n", !ZSTD_isError(set), m == text.size() && restored == text);
}
