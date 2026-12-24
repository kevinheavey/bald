#include <boost/thread.hpp>
#include <boost/thread/tss.hpp>
#include <iostream>
static boost::thread_specific_ptr<int> own([](int *p) { std::cout << "freed " << *p << '\n'; delete p; });
static thread_local int value = 5;
int main() {
    boost::thread t([] { own.reset(new int(7)); value++; boost::this_thread::interruption_point(); });
    t.join();
    boost::packaged_task<int> task([]() -> int { throw 3; });
    auto result = task.get_future();
    boost::thread(std::move(task)).join();
    try {
        result.get();
    } catch (int n) {
        std::cout << "caught " << n << ' ' << value << '\n';
        return 0;
    }
    return 1;
}
