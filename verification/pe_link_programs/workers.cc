// Needs the MinGW runtime that has C++ threads.
#include <atomic>
#include <future>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
thread_local std::string name = "unset";
static std::atomic<int> destroyed;
struct Last { ~Last() { destroyed++; } };
static thread_local Last last;
int main() {
    std::mutex m;
    int total = 0;
    std::vector<std::thread> threads;
    for (int i = 1; i <= 4; i++)
        threads.emplace_back([&, i] {
            (void)&last;
            name += std::to_string(i);
            std::lock_guard<std::mutex> hold(m);
            total += i * (name == "unset" + std::to_string(i));
        });
    for (auto &t : threads) t.join();
    std::cout << total << " " << name << " " << destroyed << std::endl;
    // libc++ detaches the thread of std::async. QEMU can crash if one is still ending when the program does.
    std::packaged_task<int()> task([]() -> int { throw std::runtime_error("moved"); });
    auto f = task.get_future();
    std::thread(std::move(task)).join();
    try { f.get(); } catch (const std::exception &e) { std::cout << e.what() << std::endl; }
    return 0;
}
