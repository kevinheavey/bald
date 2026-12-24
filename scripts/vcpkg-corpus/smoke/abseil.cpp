#include <absl/container/flat_hash_map.h>
#include <absl/strings/str_format.h>
#include <absl/synchronization/mutex.h>
#include <absl/time/time.h>
#include <iostream>
#include <thread>
int main() {
    absl::flat_hash_map<int, int> m;
    absl::Mutex mu;
    std::thread a([&] { for (int i = 0; i < 999; i++) { absl::MutexLock l(&mu); m[i] = i; } });
    a.join();
    std::cout << absl::StrFormat("%d %s", m.size(), absl::FormatDuration(absl::Seconds(90))) << '\n';
}
